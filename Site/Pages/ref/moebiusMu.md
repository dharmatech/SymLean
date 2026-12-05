+++
id = "moebiusMu"
kind = "call"
title = "moebiusMu"
summary = "`#cas (moebiusMu n)` is not supported."
calls = ["moebiusMu"]
see_also = ["divisors", "eulerPhi"]
guide = "number-theory"
+++

`#cas (moebiusMu ‹n›)` would give the Möbius function $\mu(n)$, which is $0$ when a square greater than $1$ divides ‹n› and $(-1)^k$ when ‹n› is a product of $k$ distinct primes. Computing it means factoring ‹n›, and a proof of the factorization needs primality certificates, for which SymLean relies on the verified algorithms of [Hex](https://github.com/leanprover/hex). Hex isn’t released for Lean 4.36 yet, so for now the call refuses:

```lean error
#cas (moebiusMu 30)
```

[[divisors]] and [[eulerPhi]] work without a factorization.
