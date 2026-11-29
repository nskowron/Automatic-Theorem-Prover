module Search where

import Utils
import SearchUtils
import Node
import Proposition
import FOL

import Data.Kind ( Type )
import Data.Type.Nat ( Nat(..) )


data Rule = Proj | Intro | Elim
type Find = '[Proj, Elim]
type Search = '[Proj, Intro, Elim]

type family TryInfer (rule_order :: [Rule]) (goal :: Type) config (last_node :: Maybe Node) where

    TryInfer _ _ _ (Just node) = Just node
    TryInfer '[] _ _ Nothing = Nothing

    TryInfer (Proj ': rule_order) goal config Nothing =
        TryInfer rule_order goal config (TryProj Z goal (GetContext config))

    TryInfer (Intro ': rule_order) goal config Nothing =
        TryInfer rule_order goal config (TryIntro goal config '[])

    TryInfer (Elim ': rule_order) goal config Nothing =
        TryInfer rule_order goal config (TryElim (GetContext config) goal config Nothing)

type family TryProj (n :: Nat) (goal :: Type) (context :: [Type]) where

    TryProj _ _ '[] = Nothing
    TryProj n goal (goal ': _) = Just (Project n)
    TryProj n goal (premise ': context) = TryProj (S n) goal context

type family TryIntro (goal :: Type) config (subgoals :: [Maybe Node]) where

    TryIntro _ _ '[Nothing] = Nothing
    TryIntro _ _ '[Just _, Nothing] = Nothing

    -- Intro True --
    TryIntro True config '[] =
        Just IntroTrue

    -- Intro Impl --
    TryIntro (a -> b) config '[] =
        TryIntro (a -> b) config '[TryInfer Search b (Assume a config) Nothing]

    TryIntro (a -> b) config '[Just node] =
        Just (IntroImpl node)

    -- Intro And --
    TryIntro (a `And` b) config '[] =
        TryIntro (a `And` b) config '[TryInfer Search a config Nothing]
    
    TryIntro (a `And` b) config '[Just node_left] =
        TryIntro (a `And` b) config '[Just node_left, TryInfer Search b config Nothing]

    TryIntro (a `And` b) config '[Just node_left,  Just node_right] =
        Just (IntroAnd node_left node_right)

    -- Intro Or --
    TryIntro (a `Or` b) config '[] =
        TryIntroOr (a `Or` b) config '[]

    -- Intro Eq --
    TryIntro (x :=: x) config '[] =
        Just Reflexivity

    -- Intro Forall --
    TryIntro (Forall x a p) config '[] =
        TryIntro (Forall x a p) config '[TryInfer Search (Substitute p x (GetNextFV config)) (IncrementFV config) Nothing]

    TryIntro (Forall x a p) config '[Just node] =
        Just (IntroForall (IntroPredicate node))

    -- Fallback --
    TryIntro _ _ _ = Nothing

type family TryIntroOr (goal :: Type) config (subgoals :: [Maybe Node]) where

    TryIntroOr (a `Or` b) config '[] =
        TryIntroOr (a `Or` b) config '[TryInfer Search a config Nothing]

    TryIntroOr (a `Or` b) config '[Just node] =
        Just (IntroOrLeft node)

    TryIntroOr (a `Or` b) config '[Nothing] =
        TryIntroOr (a `Or` b) config '[Nothing, TryInfer Search b config Nothing]

    TryIntroOr (a `Or` b) config '[Nothing, Just node] =
        Just (IntroOrRight node)

    TryIntroOr _ _ '[Nothing, Nothing] = Nothing

type family TryElim (context :: [Type]) (goal :: Type) config (last_node :: Maybe Node) where

    TryElim _ _ _ (Just node) = Just node
    TryElim '[] _ _ Nothing = Nothing

    TryElim ((a -> b) ': context) goal config Nothing =
        TryElim (b ': context) goal config (TryElimPremise (If (Member (a -> b) (GetTabu config)) True (a -> b)) goal config '[])

    TryElim ((a `And` b) ': context) goal config Nothing =
        TryElim (a ': b ': context) goal config (TryElimPremise (If (Member (a `And` b) (GetTabu config)) True (a `And` b)) goal config '[])

    TryElim (p ': context) goal config Nothing =
        TryElim context goal config (TryElimPremise (If (Member p (GetTabu config)) True p) goal config '[])

type family TryElimPremise (full_premise :: Type) (goal :: Type) config (subgoals :: [Maybe Node]) where

    -- Subgoal Search Failed --
    TryElimPremise _ _ _ '[Nothing] = Nothing
    TryElimPremise _ _ _ '[Just _, Nothing] = Nothing
    TryElimPremise _ _ _ '[Just _, Just _, Nothing] = Nothing

    -- Elim False --
    TryElimPremise False goal config '[] =
        TryElimPremise False goal config '[TryInfer Find False config Nothing]

    TryElimPremise False goal config '[Just node] =
        Just (ElimFalse node)

    -- Elim Impl --
    TryElimPremise (a -> b) b config '[] =
        TryElimPremise (a -> b) b config '[TryInfer Find (a -> b) config Nothing]

    TryElimPremise (a -> b) b config '[Just node_impl] =
        TryElimPremise (a -> b) b config '[Just node_impl, TryInfer Search a config Nothing]

    TryElimPremise (a -> b) b config '[Just node_impl, Just node_arg] =
        Just (ElimImpl (a -> b) node_impl node_arg)

    -- Elim And Left --
    TryElimPremise (a `And` b) a config '[] =
        TryElimPremise (a `And` b) a config '[TryInfer Find (a `And` b) config Nothing]

    TryElimPremise (a `And` b) a config '[Just node] =
        Just (ElimAndLeft (a `And` b) node)

    -- Elim And Right --
    TryElimPremise (a `And` b) b config '[] =
        TryElimPremise (a `And` b) b config '[TryInfer Find (a `And` b) config Nothing]

    TryElimPremise (a `And` b) b config '[Just node] =
        Just (ElimAndRight (a `And` b) node)

    -- Elim Or --
    TryElimPremise (a `Or` b) goal config '[] =
        TryElimPremise (a `Or` b) goal (Unassume (a `Or` b) config) '[TryInfer Find (a `Or` b) config Nothing]

    TryElimPremise (a `Or` b) goal config '[Just node_or] =
        TryElimPremise (a `Or` b) goal config '[Just node_or, TryInfer Search goal (Assume a config) Nothing]

    TryElimPremise (a `Or` b) goal config '[Just node_or, Just node_left] =
        TryElimPremise (a `Or` b) goal config '[Just node_or,  Just node_left, TryInfer Search goal (Assume b config) Nothing]

    TryElimPremise (a `Or` b) goal config '[Just node_or, Just node_left, Just node_right] =
        Just (ElimOr (a `Or` b) node_or node_left node_right)

    -- Elim Eq --
    TryElimPremise (x :=: y) goal config '[] =
        TryElimEq (x :=: y) goal config '[]

    -- Elim Exists --
    TryElimPremise (Exists x a p) goal config '[] =
        TryElimPremise (Exists x a p) goal (Unassume (Exists x a p) config) '[TryInfer Find (Exists x a p) (Unassume (Exists x a p) config) Nothing]

    TryElimPremise (Exists x a p) goal config '[Just node_exists] =
        TryElimPremise (Exists x a p) goal config '[Just node_exists, TryInfer Search goal (Assume (Substitute p x (GetNextFV config)) (IncrementFV config)) Nothing]

    TryElimPremise (Exists x a p) goal config '[Just node_exists, Just node_c] =
        Just (ElimExists (Exists x a p) node_exists node_c)

    -- Fallback --
    TryElimPremise _ _ _ _ = Nothing

type family TryElimEq (premise :: Type) (goal :: Type) config (subgoals :: [Maybe Node]) where

    TryElimEq (x :=: y) goal config '[Nothing] = Nothing

    TryElimEq (x :=: y) goal config '[] =
        TryElimEq (x :=: y) goal (Unassume (x :=: y) config) '[TryInfer Find (x :=: y) (Unassume (x :=: y) config) Nothing]

    TryElimEq (x :=: y) goal config '[Just node_eq] =
        TryElimEq (x :=: y) goal config '[Just node_eq, TryInfer Search (Substitute goal x y) config Nothing]

    TryElimEq (x :=: y) goal config '[Just node_eq, Just node_pred] =
        Just (ElimPredicate (Predicate goal x x) (ElimEq (x :=: y) node_eq (IntroPredicate node_pred)))

    TryElimEq (x :=: y) goal config '[Just node_eq, Nothing] =
        TryElimEq (x :=: y) goal config '[Just node_eq, Nothing, TryInfer Search (Substitute goal y x) config Nothing]

    TryElimEq (x :=: y) goal config '[Just node_eq, Nothing, Just node_pred] =
        Just (ElimPredicate (Predicate goal y y) (ElimEq (y :=: x) (Symmetry node_eq) (IntroPredicate node_pred)))

    TryElimEq (x :=: y) goal config '[Just node_eq, Nothing, Nothing] = Nothing
