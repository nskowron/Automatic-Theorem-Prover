module SearchUtils where

import Utils
import Proposition
import FOL

import Data.Kind ( Type )
import Data.Type.Nat ( Nat(..) )


-- === FV X === --
data X (n :: Nat)


-- === Config === --
data Heuristic = Default | Async

data Config (context :: [Type]) (tabu_temp :: [Type]) (tabu_perm :: [Type]) (free_variable :: Type) (heuristic :: Heuristic)

type family GetContext config where
    GetContext (Config context _ _ _ _) = context

type family GetTabu config where
    GetTabu (Config _ tabu_temp tabu_perm _ _) = Concat tabu_perm tabu_temp

type family GetFV config where
    GetFV (Config _ _ _ free_variable _) = free_variable

type family GetNextFV config where
    GetNextFV (Config _ _ _ (X n) _) = X (S n)

type family GetHeuristic config where
    GetHeuristic (Config _ _ _ _ heuristic) = heuristic

type family IncrementFV config where
    IncrementFV (Config context tabu_temp tabu_perm (X n) heuristic) =
        Config context tabu_temp tabu_perm (X (S n)) heuristic

type family Assume a config where
    Assume a (Config context tabu_temp tabu_perm free_variable heuristic) =
        If (Member a context)
        (Config (True ': context) tabu_temp tabu_perm free_variable heuristic)
        (Config (a ': context) '[] tabu_perm free_variable heuristic)

type family Unassume a config where
    Unassume a (Config context tabu_temp tabu_perm free_variable heuristic) =
        Config context (a ': tabu_temp) tabu_perm free_variable heuristic

type family UnassumePerm a config where
    UnassumePerm a (Config context tabu_temp tabu_perm free_variable heuristic) =
        Config context tabu_temp (a ': tabu_perm) free_variable heuristic

-- type family ClearTabu tabu where
--     ClearTabu '[] = '[]
--     ClearTabu (Exists x a p ': tabu) = Exists x a p ': ClearTabu tabu
--     ClearTabu ((x :=: y) ': tabu) = (x :=: y) ': ClearTabu tabu
--     ClearTabu (p ': tabu) = ClearTabu tabu


-- === Apply === --
type family Apply (p :: Type) (env :: [(Type, Type)]) where

    Apply (X n) env = Get (X n) env

    Apply (a -> b) env = Apply a env -> Apply b env
    Apply (a `And` b) env = Apply a env `And` Apply b env
    Apply (a `Or` b) env = Apply a env `Or` Apply b env

    Apply (a :=: b) env = Apply a env :=: Apply b env

    Apply (Predicate p x t) env = Predicate (Apply p ('(x, x) ': env)) x (Apply t env)
    Apply (Forall x a p) env = Forall x a (Apply p env)
    Apply (Exists x a p) env = Exists x a (Apply p env)

    Apply p env = p


-- === Map === --
type family Map k e m where
    Map (X n) e m = m
    Map k e ('(x, k) ': m) = '(x, e) ': m
    Map k e ('(x, f) ': m) = '(x, f) ': Map k e m
