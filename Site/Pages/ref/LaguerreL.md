+++
id = "LaguerreL"
kind = "call"
title = "LaguerreL"
summary = "The Laguerre polynomials $L_n$ and $L_n^{(a)}$ in monomials, proved in every field of characteristic zero, and their exact values at rational points."
calls = ["LaguerreL"]
see_also = ["JacobiP", "GegenbauerC", "LegendreP", "expand", "N"]
guide = "special-functions"
tutorials = ["proving"]
+++

::: usage
`#cas (LaguerreL ‹n› ‹x›)`
: gives the Laguerre polynomial $L_n$ in the variable ‹x›, in monomials, and proves the expansion in every field of characteristic zero.
`#cas (LaguerreL ‹n› ‹a› ‹x›)`
: gives the generalized Laguerre polynomial $L_n^{(a)}$ for a rational ‹a›.
`#cas (LaguerreL ‹n› ‹a› ‹q›)`
: gives the exact value of $L_n^{(a)}$ at the rational number ‹q› and proves it.
`#cas [N ‹d›] (LaguerreL ‹n› ‹a› ‹q›)`
: adds the first ‹d› significant digits of that value, truncated toward zero, and proves their decimal bounds.
:::

`LaguerreL` writes a Laguerre polynomial in powers of its argument, or gives its exact value at a rational point. Mathlib has no Laguerre polynomials, so the theorem is about SymLean’s `CAS.Analysis.SpecialFunctions.laguerre n a`. We define it by the three-term recurrence [DLMF (18.9.1)](https://dlmf.nist.gov/18.9.E1), which works for every parameter, and the kernel checks each coefficient against the explicit representation $L_n^{(a)}(x) = \sum_{k \le n} \binom{n + a}{n - k} \frac{(-x)^k}{k!}$, [DLMF (18.5.12)](https://dlmf.nist.gov/18.5.E12).

## Details and Options

- ‹n› is a natural number with $n \le 30$ and ‹a› a rational number, literals or closed expressions. `LaguerreL n x` is `LaguerreL n 0 x`.
- The last argument is a variable or a rational number. The polynomial is written in the variable, which may have any name other than `pi`, `π`, `Pi`, `e` and `E`.
- For the polynomial the theorem is `∀ (K : Type) [Field K] [CharZero K] (x : K), Polynomial.eval x (CAS.Analysis.SpecialFunctions.laguerre n a) = p` for the printed $p$, with ‹a› written in `K`.
- At a rational $q$ the theorem is `Polynomial.eval q (CAS.Analysis.SpecialFunctions.laguerre n a) = v` in $\mathbb{R}$. With `[N d]` it adds the first $d$ significant digits of $v$, truncated toward zero, and their decimal bounds, for $1 \le d \le 2000$ as for [[N]].
- `#cas [expand] (LaguerreL n a x)` prints the same polynomial, and [[cas]] proves the same expansions in a proof.
- There are no options.

## Examples

### Basic Examples

$L_3$ in monomials, with the theorem in every field of characteristic zero:

```lean
#cas (LaguerreL 3 x)
```

---

A generalized Laguerre polynomial:

```lean
#cas (LaguerreL 2 (1/2) x)
```

### Scope

The parameter may be negative, and [[expand]] prints the same polynomial:

```lean
#cas [expand] (LaguerreL 1 (-1/2) t)
```

---

The exact value at a rational point, and its digits:

```lean
#cas [N 10] (LaguerreL 3 (1/3))
```

### Applications

`cas` proves the expansion in a proof, in whatever form the other side is written. Only the three standard axioms are used:

```lean
theorem laguerre_two_half (x : ℝ) :
    (CAS.Analysis.SpecialFunctions.laguerre 2 (1 / 2 : ℝ)).eval x =
      x ^ 2 / 2 - 5 / 2 * x + 15 / 8 := by
  cas

#print axioms laguerre_two_half
```

### Properties and Relations

$L_n(0) = 1$ for every $n$, `CAS.Analysis.SpecialFunctions.laguerre_zero_eval_zero`, and the constant term of $L_5$ shows it:

```lean
#cas (LaguerreL 5 x)
```

### Possible Issues

The degree is at most 30. The recurrence `CAS.Analysis.SpecialFunctions.laguerre_add_two` gives higher degrees from two lower ones:

```lean error
#cas (LaguerreL 31 x)
```

---

The parameter is a number, not a symbol:

```lean error
#cas (LaguerreL 2 a x)
```
