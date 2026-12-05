+++
id = "factorInteger"
kind = "mode"
title = "factorInteger"
summary = "`#cas [factorInteger] n` is not supported."
forms = ["CAS.Command.casFactorIntegerCommand"]
see_also = ["divisors", "divisorSigma"]
+++

`#cas [factorInteger] ‹n›` would give the prime factorization of the natural number ‹n›, proved in Lean. That proof needs a primality certificate for every factor, and for those SymLean relies on the verified algorithms of [Hex](https://github.com/leanprover/hex). Hex isn’t released for Lean 4.36 yet, so for now the mode refuses:

```lean error
#cas [factorInteger] 360
```

[[divisors]], [[divisorSigma]] and [[eulerPhi]] work without a factorization.
