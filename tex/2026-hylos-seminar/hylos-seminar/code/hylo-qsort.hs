hylo :: Functor f => (f b -> b) -> (a -> f a) -> a -> b
hylo a c = a . fmap (hylo a c) . c

data TreeF x = Leaf | Node x Int x  deriving Functor   -- one layer

split :: [Int] -> TreeF [Int]                          -- coalgebra
split []      = Leaf
split (p : t) = Node [x | x <- t, x < p] p [x | x <- t, x >= p]

merge :: TreeF [Int] -> [Int]                          -- algebra
merge Leaf         = []
merge (Node l p r) = l ++ [p] ++ r

qsort = hylo merge split
