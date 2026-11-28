import A245211.Projection

/-!
# Finite modular obstructions for 69 prime factors

The two occurrences of 3 are distinct tokens. The first is at position zero;
the other four positions may coincide. Every finite implication is proved by
Lean's kernel, including the completeness of the three modulo-3 cases.

Verification status and reproducibility records are documented in count69/README.md.
-/

namespace A245211New

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

abbrev test69_3 (a c : Nat) : Bool :=
  positionTest 69 3 [(3, 0), (3, a), (2796203, c)]

abbrev test69_5 (a b c : Nat) : Bool :=
  positionTest 69 5 [(3, 0), (3, a), (139, b), (2796203, c)]

abbrev test69 (q a b c d : Nat) : Bool :=
  positionTest 69 q
    [(3, 0), (3, a), (139, b), (2796203, c), (168749965921, d)]

private def classify69_3 :
    ∀ a c : Fin 69, test69_3 a.val c.val = true →
      (a.val = 0 ∧ c.val = 1) ∨
      (a.val = 1 ∧ c.val = 2) ∨
      (a.val = 68 ∧ c.val = 1) := by
  decide +kernel

private def reject69_5_zero :
    ∀ b : Fin 69, test69_5 0 b.val 1 = true → False := by
  decide +kernel

private def classify69_5_one :
    ∀ b : Fin 69, test69_5 1 b.val 2 = true → b.val = 4 := by
  decide +kernel

private def classify69_5_last :
    ∀ b : Fin 69, test69_5 68 b.val 1 = true → b.val = 3 := by
  decide +kernel

private def reject69_one :
    ∀ d : Fin 69,
      test69 7 1 4 2 d.val = true →
      test69 11 1 4 2 d.val = true → False := by
  decide +kernel

private def reject69_last :
    ∀ d : Fin 69,
      test69 7 68 3 1 d.val = true →
      test69 11 68 3 1 d.val = true → False := by
  decide +kernel

theorem exclude69 (a b c d : Fin 69)
    (h3 : test69_3 a.val c.val = true)
    (h5 : test69_5 a.val b.val c.val = true)
    (h7 : test69 7 a.val b.val c.val d.val = true)
    (h11 : test69 11 a.val b.val c.val d.val = true) : False := by
  rcases classify69_3 a c h3 with ⟨ha, hc⟩ | ⟨ha, hc⟩ | ⟨ha, hc⟩
  · exact reject69_5_zero b (by simpa only [ha, hc] using h5)
  · have hb := classify69_5_one b (by simpa only [ha, hc] using h5)
    exact reject69_one d
      (by simpa only [ha, hb, hc] using h7)
      (by simpa only [ha, hb, hc] using h11)
  · have hb := classify69_5_last b (by simpa only [ha, hc] using h5)
    exact reject69_last d
      (by simpa only [ha, hb, hc] using h7)
      (by simpa only [ha, hb, hc] using h11)

end A245211New
