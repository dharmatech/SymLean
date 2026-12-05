+++
id = "JacobiP"
kind = "call"
title = "JacobiP"
summary = "The Jacobi polynomial $P_n^{(a,b)}$ in monomials, proved in every field of characteristic zero, and its exact values at rational points."
calls = ["JacobiP"]
see_also = ["LegendreP", "ChebyshevT", "GegenbauerC", "LaguerreL", "expand", "N"]
guide = "special-functions"
tutorials = ["proving"]
+++

::: usage
`#cas (JacobiP ‹n› ‹a› ‹b› ‹x›)`
: gives the Jacobi polynomial $P_n^{(a,b)}$ in the variable ‹x›, in monomials, and proves the expansion in every field of characteristic zero.
`#cas (JacobiP ‹n› ‹a› ‹b› ‹q›)`
: gives the exact value of $P_n^{(a,b)}$ at the rational number ‹q› and proves it.
`#cas [N ‹d›] (JacobiP ‹n› ‹a› ‹b› ‹q›)`
: adds the first ‹d› significant digits of that value, truncated toward zero, and proves their decimal bounds.
:::

`JacobiP` writes a Jacobi polynomial in powers of its argument, or gives its exact value at a rational point. Mathlib has no Jacobi polynomials, so the theorem is about SymLean’s `CAS.Analysis.SpecialFunctions.jacobi n a b`, which we define by the explicit representation in powers of $(x - 1)/2$, [DLMF (18.5.7)](https://dlmf.nist.gov/18.5.E7). It holds for all parameters, where the three-term recurrence has a leading factor that can vanish. The kernel checks each coefficient of that representation, and one `ring` multiplies the powers out.

## Details and Options

- ‹n› is a natural number with $n \le 20$, and ‹a› and ‹b› are rational numbers, literals or closed expressions.
- The last argument is a variable or a rational number. The polynomial is written in the variable, which may have any name other than `pi`, `π`, `Pi`, `e` and `E`.
- For the polynomial the theorem is `∀ (K : Type) [Field K] [CharZero K] (x : K), Polynomial.eval x (CAS.Analysis.SpecialFunctions.jacobi n a b) = p` for the printed $p$.
- At a rational $q$ the theorem is `Polynomial.eval q (CAS.Analysis.SpecialFunctions.jacobi n a b) = v` in $\mathbb{R}$. With `[N d]` it adds the first $d$ significant digits of $v$, truncated toward zero, and their decimal bounds, for $1 \le d \le 2000$ as for [[N]].
- `#cas [expand] (JacobiP n a b x)` prints the same polynomial, and [[cas]] proves the same expansions in a proof.
- There are no options.

## Examples

### Basic Examples

$P_2^{(1,0)}$ in monomials, with the theorem in every field of characteristic zero:

```lean
#cas (JacobiP 2 1 0 x)
```

---

The exact value at a rational point:

```lean
#cas (JacobiP 2 1 0 (1/3))
```

### Scope

Negative and fractional parameters, here $P_3^{(1/2,-1/2)}$:

```lean
#cas [expand] (JacobiP 3 (1/2) (-1/2) x)
```

### Applications

`cas` proves the expansion in a proof. Only the three standard axioms are used:

```lean
theorem jacobi_two_one_zero (x : ℝ) :
    (CAS.Analysis.SpecialFunctions.jacobi 2 (1 : ℝ) 0).eval x = 5 / 2 * x ^ 2 + x - 1 / 2 := by
  cas

#print axioms jacobi_two_one_zero
```

### Properties and Relations

With $a = b = 0$ the Jacobi polynomials are the Legendre polynomials, `CAS.Analysis.SpecialFunctions.jacobi_zero_zero`, so this is [[LegendreP]] at $n = 3$:

```lean
#cas (JacobiP 3 0 0 x)
```

---

With $a = b = -\tfrac{1}{2}$ they are $\frac{(1/2)_n}{n!} T_n$, `CAS.Analysis.SpecialFunctions.jacobi_neg_half_neg_half`, here $\tfrac{5}{16}(4x^3 - 3x)$ with $T_3$ from [[ChebyshevT]]:

```lean
#cas (JacobiP 3 (-1/2) (-1/2) x)
```

### Possible Issues

The degree is at most 20. The recurrence `CAS.Analysis.SpecialFunctions.jacobi_add_two` gives higher degrees from two lower ones:

```lean error
#cas (JacobiP 21 0 0 x)
```

---

The call takes the degree, two parameters and the variable:

```lean error
#cas (JacobiP 2 1 x)
```
