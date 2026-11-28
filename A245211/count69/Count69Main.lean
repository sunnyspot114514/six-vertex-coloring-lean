import A245211.count69.Finite69
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

/-!
# Excluding squarefree fixed points with exactly 69 prime factors

This reuses the existing prime-cycle, token-allocation and modular-checker
soundness theorems. Modulo 3 and 5 leave two position patterns, hence only
138 possibilities for the fifth token; modulo 7 and 11 exclude all of them.

Verification status and reproducibility records are documented in count69/README.md.
-/

namespace A245211New

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

abbrev factors69 : List Nat := [3, 3, 139, 2796203, 168749965921]

/-- A short Lucas certificate avoids trial division of the 38-bit factor.
Its predecessor is `2^5 * 3 * 5 * 23 * 15285323` and 17 is a witness. -/
private theorem prime168749965921 : Nat.Prime 168749965921 := by
  apply lucas_primality 168749965921 (17 : ZMod 168749965921)
  · reduce_mod_char <;> norm_num
  · intro q hq hdiv
    have hsmall : Nat.Prime 15285323 := by norm_num
    have hfactor : (168749965921 : Nat) - 1 =
        2 * 2 * 2 * 2 * 2 * 3 * 5 * 23 * 15285323 := by norm_num
    rw [hfactor] at hdiv
    have hcases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 23 ∨ q = 15285323 := by
      simpa only [hq.dvd_mul,
        Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23),
        Nat.prime_dvd_prime_iff_eq hq hsmall, or_self, or_assoc] using hdiv
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
      reduce_mod_char <;> decide +kernel

theorem no_fixed_count69 {n : Nat} (hs : Squarefree n)
    (hr : n.primeFactors.card = 69) : OeisA245211.a n ≠ n := by
  intro ha
  have hprime : ∀ q ∈ factors69, Nat.Prime q := by
    simp only [factors69, List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime168749965921
  have hfactor : factors69.prod = 2 ^ 69 + 1 := by
    norm_num [factors69]
  obtain ⟨pos, p, hzero, hp, hrec⟩ :=
    squarefree_token_cycle hs ha hr (by decide)
      factors69 hprime hfactor (0 : Fin 5)
  have hlarge (i : Fin 69) : 11 < p i := by
    exact lt_trans (by norm_num : 11 < 2 ^ (69 - 1)) (hp i).2
  have hspec : tokenSpec factors69 pos =
      [(3, 0), (3, (pos 1).val), (139, (pos 2).val),
        (2796203, (pos 3).val), (168749965921, (pos 4).val)] := by
    simp [tokenSpec, factors69, List.ofFn_succ, hzero]
  have hprojected (q : Nat) (hq : 1 < q) (ho : Odd q) (hb : q ≤ 11) :
      positionTest 69 q (projectedTokenSpec q factors69 pos) = true :=
    positionTest_of_projected_token_cycle (by decide) q hq ho
      factors69 pos p hfactor hrec (fun i => (hp i).1)
      (fun i => lt_of_le_of_lt hb (hlarge i))
  have hfull (q : Nat) (hq : 1 < q) (ho : Odd q) (hb : q ≤ 11) :
      positionTest 69 q (tokenSpec factors69 pos) = true :=
    positionTest_of_token_cycle (by decide) q hq ho
      factors69 pos p hfactor hrec (fun i => (hp i).1)
      (fun i => lt_of_le_of_lt hb (hlarge i))
  apply exclude69 (pos 1) (pos 2) (pos 3) (pos 4)
  · have hfiltered : projectedTokenSpec 3 factors69 pos =
        [(3, 0), (3, (pos 1).val), (2796203, (pos 3).val)] := by
      change (tokenSpec factors69 pos).filter
        (fun tp => decide (tp.1 % 3 ≠ 1)) = _
      rw [hspec]
      norm_num [List.filter_cons, List.filter_nil]
    have hh := hprojected 3 (by decide) (by decide) (by decide)
    rw [hfiltered] at hh
    exact hh
  · have hfiltered : projectedTokenSpec 5 factors69 pos =
        [(3, 0), (3, (pos 1).val), (139, (pos 2).val),
          (2796203, (pos 3).val)] := by
      change (tokenSpec factors69 pos).filter
        (fun tp => decide (tp.1 % 5 ≠ 1)) = _
      rw [hspec]
      norm_num [List.filter_cons, List.filter_nil]
    have hh := hprojected 5 (by decide) (by decide) (by decide)
    rw [hfiltered] at hh
    exact hh
  · simpa only [test69, hspec] using
      hfull 7 (by decide) (by decide) (by decide)
  · simpa only [test69, hspec] using
      hfull 11 (by decide) (by decide) (by decide)

theorem squarefree_no_fixed_count69 :
    ∀ n : Nat, Squarefree n → n.primeFactors.card = 69 →
      OeisA245211.a n ≠ n := by
  intro n hs hr
  exact no_fixed_count69 hs hr

end A245211New
