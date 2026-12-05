module Search where

import Utils
import SearchUtils
import Node
import Proposition
import FOL

import Data.Kind ( Type )
import Data.Type.Nat ( Nat(..) )


data Flag = Search | Find
data Rule = Proj | Intro | Elim

type family TryInfer (flag :: Flag) (goal :: Type) config where

    TryInfer Find goal config =
        TryInferOrder '[Proj, Elim] goal config Nothing

    TryInfer Search goal config =
        TryInferHeur (GetHeuristic config) goal config

type family TryInferHeur (heuristic :: Heuristic) (goal :: Type) config where

    TryInferHeur Default goal config =
        TryInferOrder '[Proj, Intro, Elim] goal config Nothing

    TryInferHeur Async True config =
        TryInferOrder '[Intro] True config Nothing

    TryInferHeur Async False config =
        TryInferOrder '[Proj, Elim] False config Nothing

    TryInferHeur Async (a -> b) config =
        TryInferOrder '[Intro] (a -> b) config Nothing

    TryInferHeur Async (a `And` b) config =
        TryInferOrder '[Intro] (a `And` b) config Nothing

    TryInferHeur Async (a `Or` b) config =
        TryInferOrder '[Proj, Elim, Intro] (a `Or` b) config Nothing

    TryInferHeur Async (x :=: y) config =
        TryInferOrder '[Intro, Proj, Elim] (x :=: y) config Nothing

    TryInferHeur Async (Forall x a p) config =
        TryInferOrder '[Intro] (Forall x a p) config Nothing

    TryInferHeur Async goal config =
        TryInferOrder '[Proj, Intro, Elim] goal config Nothing

type family TryInferOrder (rule_order :: [Rule]) (goal :: Type) config (last_node :: Maybe Node) where

    TryInferOrder _ _ _ (Just node) = Just node
    TryInferOrder '[] _ _ Nothing = Nothing

    TryInferOrder (Proj ': rule_order) goal config Nothing =
        TryInferOrder rule_order goal config (TryProj Z goal (GetContext config))

    TryInferOrder (Intro ': rule_order) goal config Nothing =
        TryInferOrder rule_order goal config (TryIntro goal config '[])

    TryInferOrder (Elim ': rule_order) goal config Nothing =
        TryInferOrder rule_order goal config (TryElim (GetContext config) goal config Nothing)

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
        TryIntro (a -> b) config '[TryInfer Search b (Assume a config)]

    TryIntro (a -> b) config '[Just node] =
        Just (IntroImpl node)

    -- Intro And --
    TryIntro (a `And` b) config '[] =
        TryIntro (a `And` b) config '[TryInfer Search a config]
    
    TryIntro (a `And` b) config '[Just node_left] =
        TryIntro (a `And` b) config '[Just node_left, TryInfer Search b config]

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
        TryIntro (Forall x a p) config '[TryInfer Search (Substitute p x (GetNextFV config)) (IncrementFV config)]

    TryIntro (Forall x a p) config '[Just node] =
        Just (IntroForall (IntroPredicate node))

    -- Fallback --
    TryIntro _ _ _ = Nothing

type family TryIntroOr (goal :: Type) config (subgoals :: [Maybe Node]) where

    TryIntroOr (a `Or` b) config '[] =
        TryIntroOr (a `Or` b) config '[TryInfer Search a config]

    TryIntroOr (a `Or` b) config '[Just node] =
        Just (IntroOrLeft node)

    TryIntroOr (a `Or` b) config '[Nothing] =
        TryIntroOr (a `Or` b) config '[Nothing, TryInfer Search b config]

    TryIntroOr (a `Or` b) config '[Nothing, Just node] =
        Just (IntroOrRight node)

    TryIntroOr _ _ '[Nothing, Nothing] = Nothing

type family TryElim (context :: [Type]) (goal :: Type) config (last_node :: Maybe Node) where

    TryElim _ _ _ (Just node) = Just node
    TryElim '[] _ _ Nothing = Nothing

    TryElim ((a -> b) ': context) goal config Nothing =
        TryElim (b ': context) goal config (TryElimPremise (If (Member (a -> b) (GetTabu config)) True (a -> b)) goal (Unassume (a -> b) config) '[])

    TryElim ((a `And` b) ': context) goal config Nothing =
        TryElim (a ': b ': context) goal config (TryElimPremise (If (Member (a `And` b) (GetTabu config)) True (a `And` b)) goal (Unassume (a `And` b) config) '[])

    TryElim (p ': context) goal config Nothing =
        TryElim context goal config (TryElimPremise (If (Member p (GetTabu config)) True p) goal (Unassume p config) '[])

type family TryElimPremise (full_premise :: Type) (goal :: Type) config (subgoals :: [Maybe Node]) where

    -- Subgoal Search Failed --
    TryElimPremise _ _ _ '[Nothing] = Nothing
    TryElimPremise _ _ _ '[Just _, Nothing] = Nothing
    TryElimPremise _ _ _ '[Just _, Just _, Nothing] = Nothing

    -- Elim False --
    TryElimPremise False goal config '[] =
        TryElimPremise False goal config '[TryInfer Find False config]

    TryElimPremise False goal config '[Just node] =
        Just (ElimFalse node)

    -- Elim Impl --
    TryElimPremise (a -> b) b config '[] =
        TryElimPremise (a -> b) b config '[TryInfer Find (a -> b) config]

    TryElimPremise (a -> b) b config '[Just node_impl] =
        TryElimPremise (a -> b) b config '[Just node_impl, TryInfer Search a config]

    TryElimPremise (a -> b) b config '[Just node_impl, Just node_arg] =
        Just (ElimImpl (a -> b) node_impl node_arg)

    -- Elim And Left --
    TryElimPremise (a `And` b) a config '[] =
        TryElimPremise (a `And` b) a config '[TryInfer Find (a `And` b) config]

    TryElimPremise (a `And` b) a config '[Just node] =
        Just (ElimAndLeft (a `And` b) node)

    -- Elim And Right --
    TryElimPremise (a `And` b) b config '[] =
        TryElimPremise (a `And` b) b config '[TryInfer Find (a `And` b) config]

    TryElimPremise (a `And` b) b config '[Just node] =
        Just (ElimAndRight (a `And` b) node)

    -- Elim Or --
    TryElimPremise (a `Or` b) goal config '[] =
        TryElimPremise (a `Or` b) goal (UnassumePerm (a `Or` b) config) '[TryInfer Find (a `Or` b) config]

    TryElimPremise (a `Or` b) goal config '[Just node_or] =
        TryElimPremise (a `Or` b) goal config '[Just node_or, TryInfer Search goal (Assume a config)]

    TryElimPremise (a `Or` b) goal config '[Just node_or, Just node_left] =
        TryElimPremise (a `Or` b) goal config '[Just node_or,  Just node_left, TryInfer Search goal (Assume b config)]

    TryElimPremise (a `Or` b) goal config '[Just node_or, Just node_left, Just node_right] =
        Just (ElimOr (a `Or` b) node_or node_left node_right)

    -- Elim Eq --
    TryElimPremise (x :=: y) goal config '[] =
        TryElimEq (x :=: y) goal config '[]

    -- Elim Exists --
    TryElimPremise (Exists x a p) goal config '[] =
        TryElimPremise (Exists x a p) goal (UnassumePerm (Exists x a p) config) '[TryInfer Find (Exists x a p) config]

    TryElimPremise (Exists x a p) goal config '[Just node_exists] =
        TryElimPremise (Exists x a p) goal config '[Just node_exists, TryInfer Search goal (Assume (Substitute p x (GetNextFV config)) (IncrementFV config))]

    TryElimPremise (Exists x a p) goal config '[Just node_exists, Just node_c] =
        Just (ElimExists (Exists x a p) node_exists node_c)

    -- Fallback --
    TryElimPremise _ _ _ _ = Nothing

type family TryElimEq (premise :: Type) (goal :: Type) config (subgoals :: [Maybe Node]) where

    TryElimEq (x :=: y) goal config '[Nothing] = Nothing

    TryElimEq (x :=: y) goal config '[] =
        TryElimEq (x :=: y) goal config '[TryInfer Find (x :=: y) config]

    TryElimEq (x :=: y) goal config '[Just node_eq] =
        TryElimEq (x :=: y) goal config '[Just node_eq, TryInfer Search (Substitute goal x y) config]

    TryElimEq (x :=: y) goal config '[Just node_eq, Just node_pred] =
        Just (ElimPredicate (Predicate goal x x) (ElimEq (x :=: y) node_eq (IntroPredicate node_pred)))

    TryElimEq (x :=: y) goal config '[Just node_eq, Nothing] =
        TryElimEq (x :=: y) goal config '[Just node_eq, Nothing, TryInfer Search (Substitute goal y x) config]

    TryElimEq (x :=: y) goal config '[Just node_eq, Nothing, Just node_pred] =
        Just (ElimPredicate (Predicate goal y y) (ElimEq (y :=: x) (Symmetry node_eq) (IntroPredicate node_pred)))

    TryElimEq (x :=: y) goal config '[Just node_eq, Nothing, Nothing] = Nothing
