map double (join (Node l p r))
  ==  map double l ++ [double p] ++ map double r
  ==  join2 (fmap (map double) (Node l p r))
