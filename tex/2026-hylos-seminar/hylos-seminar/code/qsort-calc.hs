  map double . qsort
=   { definition }
  map double . hylo join split
=   { fusion, left: map double . join = join2 . fmap (map double) }
  hylo join2 split

join2 = join . double_pivot     -- double_pivot (Node l p r) = Node l (2*p) r
