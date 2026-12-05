+++
id = "GegenbauerC"
kind = "call"
title = "GegenbauerC"
summary = "The Gegenbauer polynomial $C_n^{(a)}$ in monomials, proved in every field of characteristic zero, and its exact values at rational points."
calls = ["GegenbauerC"]
see_also = ["LegendreP", "ChebyshevU", "JacobiP", "LaguerreL", "expand", "N"]
guide = "special-functions"
tutorials = ["proving"]
+++

::: usage
`#cas (GegenbauerC ‹n› ‹a› ‹x›)`
: gives the Gegenbauer polynomial $C_n^{(a)}$ in the variable ‹x›, in monomials, and proves the expansion in every field of characteristic zero.
`#cas (GegenbauerC ‹n› ‹a› ‹q›)`
: gives the exact value of $C_n^{(a)}$ at the rational number ‹q› and proves it.
`#cas [N ‹d›] (GegenbauerC ‹n› ‹a› ‹q›)`
: adds the first ‹d› significant digits of that value, truncated toward zero, and proves their decimal bounds.
:::

`GegenbauerC` writes a Gegenbauer, or ultraspherical, polynomial in powers of its argument, or gives its exact value at a rational point. The theorem is about SymLean’s `CAS.Analysis.SpecialFunctions.gegenbauer n a`, which we define by the three-term recurrence [DLMF (18.9.1)](https://dlmf.nist.gov/18.9.E1). The kernel checks each coefficient against the explicit representation $C_n^{(a)}(x) = \sum_{k \le n/2} (-1)^k \frac{(a)_{n-k}}{k!\,(n-2k)!} (2x)^{n-2k}$, [DLMF (18.5.10)](https://dlmf.nist.gov/18.5.E10).

## Details and Options

- ‹n› is a natural number with $n \le 30$ and ‹a› a rational number, literals or closed expressions.
- The last argument is a variable or a rational number. The polynomial is written in the variable, which may have any name other than `pi`, `π`, `Pi`, `e` and `E`.
- For the polynomial the theorem is `∀ (K : Type) [Field K] [CharZero K] (x : K), Polynomial.eval x (CAS.Analysis.SpecialFunctions.gegenbauer n a) = p` for the printed $p$.
- At a rational $q$ the theorem is `Polynomial.eval q (CAS.Analysis.SpecialFunctions.gegenbauer n a) = v` in $\mathbb{R}$. With `[N d]` it adds the first $d$ significant digits of $v$, truncated toward zero, and their decimal bounds, for $1 \le d \le 2000$ as for [[N]].
- At $a = 0$ the recurrence gives $C_n^{(0)} = 0$ for $n \ge 1$. Mathematica’s `GegenbauerC[n, 0, x]` is $\frac{2}{n} T_n(x)$ instead.
- `#cas [expand] (GegenbauerC n a x)` prints the same polynomial, and [[cas]] proves the same expansions in a proof.
- There are no options.

## Examples

### Basic Examples

$C_3^{(3/2)}$ in monomials, with the theorem in every field of characteristic zero:

```lean
#cas (GegenbauerC 3 (3/2) x)
```

---

The exact value at a rational point:

```lean
#cas (GegenbauerC 3 (3/2) (1/2))
```

### Scope

Only the powers of the parity of $n$ appear:

```lean
#cas (GegenbauerC 6 (1/3) x)
```

### Applications

`cas` proves the expansion in a proof. Only the three standard axioms are used:

```lean
theorem gegenbauer_three (x : ℝ) :
    (CAS.Analysis.SpecialFunctions.gegenbauer 3 (3 / 2 : ℝ)).eval x =
      35 / 2 * x ^ 3 - 15 / 2 * x := by
  cas

#print axioms gegenbauer_three
```

### Properties and Relations

$C_n^{(1/2)} = P_n$, `CAS.Analysis.SpecialFunctions.gegenbauer_half_eq_legendre`, so this is [[LegendreP]] at $n = 4$:

```lean
#cas (GegenbauerC 4 (1/2) x)
```

---

$C_n^{(1)} = U_n$, `CAS.Analysis.SpecialFunctions.gegenbauer_one_eq_U`, as [[ChebyshevU]] prints it:

```lean
#cas [expand] (GegenbauerC 4 1 x)
```

### Possible Issues

At $a = 0$ the polynomial is zero:

```lean
#cas (GegenbauerC 3 0 x)
```

---

The degree is at most 30:

```lean error
#cas (GegenbauerC 31 1 x)
```
