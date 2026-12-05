+++
id = "primeQ"
kind = "call"
title = "primeQ"
summary = "`#cas (primeQ n)` is not supported."
calls = ["primeQ"]
see_also = ["cas", "jacobiSymbol"]
guide = "number-theory"
+++

`#cas (primeQ ‹n›)` would decide whether the natural number ‹n› is prime, with a theorem either way. A proof that a large number is prime needs a primality certificate, and for those SymLean relies on the verified algorithms of [Hex](https://github.com/leanprover/hex). Hex isn’t released for Lean 4.36 yet, so for now the call refuses:

```lean error
#cas (primeQ 97)
```

The other number theory calls, such as [[powerMod]] and [[jacobiSymbol]], don’t depend on Hex.
