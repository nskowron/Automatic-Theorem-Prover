module Utils where

import Proposition

import Data.Type.Nat ( Nat(..) )


-- === Utils === --
type family Member a l where
    Member a '[] = False
    Member a (a ': l) = True
    Member a (l ': ls) = Member a ls

type family If p a b where
    If True a _ = a
    If false _ b = b

type family Equal a b where
    Equal a a = True
    Equal _ _ = False

type family FromMaybe d a where
    FromMaybe d Nothing = d
    FromMaybe _ (Just a) = a

type family Get k m where
    Get k '[] = k
    Get k ('(k, e) ': m) = e
    Get k ('(l, e) ': m) = Get k m

type family Concat l1 l2 where
    Concat '[] l2 = l2
    Concat (l ': ls) l2 = l ': Concat ls l2
