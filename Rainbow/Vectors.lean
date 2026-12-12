import Rainbow.Marking
import Rainbow.Simultaneous

open Finset
namespace Rainbow.Corridor
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S T U Y Z : Finset V} {B F : Finset C}
  {h l m p q b A j : ℕ} {v w x y z : V} {f g : ℕ → V}

open Filter
/-- Choose a single vector before the colouring or any of the lengths. -/
theorem vector (h : ℕ) (hh : 3 ≤ h) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop,
      let n := ⌊scale k/D⌋₊
      ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
        (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
        ∀ c : Fin n → Fin n → Fin k, Matches w c →
        ∀ p q m, 2 ≤ p → 1 ≤ q → 3 ≤ m → m+p+q ≤ h →
          (4 ≤ p+q ∨ 4 ≤ m) → Joint c (layer c h univ h) h (p+q) p m := by
  obtain ⟨D,hd,hb⟩ := eventual_strong (quad h+40*h^3) (logCost h)
  refine ⟨D,hd,?_⟩
  filter_upwards [hb,eventually_ge_atTop 1] with k budget hk
  let n := ⌊scale k/D⌋₊
  obtain ⟨_,b,A,w,B,ws,bp,ba,ab,ns,wa,wb,large⟩ := budget
  refine ⟨w,ws,any_budget hk w ws,?_⟩
  rintro c ⟨hs,hw⟩ p q m hp hq hm room openSide
  have H : Caps c univ B b A :=
    ⟨hs,bp,ba,fun i => (hw i).le.trans (Nat.mul_le_mul_left _ (wa i)),
      fun i hi => (hw i).le.trans (Nat.mul_le_mul_left _ (wb i hi))⟩
  have total : mass c univ B = 2 * ∑ i ∈ B, w i := by
    rw [mass_sum,mul_sum]
    exact sum_congr rfl fun i _ => hw i
  let S := layer c h univ h
  have sub : S ⊆ univ := subset_univ _
  have size : S.card ≤ n := by simpa using card_le_card sub
  apply mark (H.sub sub Subset.rfl) ab ((Nat.pow_le_pow_left size 2).trans ns)
    hp hq hm room openSide
  have loss : mass c univ B ≤ mass c S B + h*(40*h^2*b^2) := layer_mass (peel H hh) h
  rw [total] at loss
  have pay := Nat.cast_le (α:=ℝ) |>.mpr loss
  have logs : Real.log S.card ≤ Real.log n := by simpa using logCard_mono sub
  change ((quad h+40*h^3:ℕ):ℝ)*b^2 + logCost h*A*(1+Real.log n) < ∑ i ∈ B, (w i:ℝ) at large
  push_cast at pay large
  change (quad h:ℝ)*b^2 + logCost h*A*(1+Real.log S.card) < (mass c S B:ℝ)
  linarith only [large,pay,mul_le_mul_of_nonneg_left logs
    (by positivity : 0 ≤ (logCost h:ℝ)*A),show 0 ≤ ∑ i ∈ B, (w i:ℝ) from
      sum_nonneg fun i _ => Nat.cast_nonneg _]

end Rainbow.Corridor
