import Rainbow.Run
import Rainbow.Join
import Rainbow.Harmonic

open Finset
namespace Rainbow.Corridor
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S T U Y Z : Finset V} {B F : Finset C}
  {h l m p q b A j : ℕ} {v w x y z : V} {f g : ℕ → V}

open Layer
noncomputable def quad (h : ℕ) := quadratic (rootRate h) + 2*(cut h*width h+1)
noncomputable def logCost (h : ℕ) := logarithmic (rootRate h) + 8*(2*h+8)

lemma prune_marks (H : Caps c S B b A) (hl : 3 ≤ l) (lh : l ≤ h) (hp : 2 ≤ p)
    (pl : p < l) (bad : ¬ Double c S h l p) (sub : T ⊆ abundant c S h) :
    ∃ U ⊆ T, U.card ≤ cut h*b ∧
      ((∑ v ∈ T, (nbr c S B v).card : ℕ) : ℝ) ≤
        ((∑ v ∈ U, (nbr c S B v).card : ℕ) : ℝ) +
        4*(2*(h:ℝ)+8)*A*(1+Real.log T.card) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases e : T.card ≤ cut h*b
    · have z : 0 ≤ Real.log T.card := by
        by_cases f : T.card = 0
        · simp [f]
        exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero f)
      exact ⟨T,Subset.rfl,e,le_add_of_nonneg_right (by positivity)⟩
    obtain ⟨v,hv,cost⟩ := cheap H hl lh hp pl bad sub (by omega)
    obtain ⟨U,ut,nu,paid⟩ := ih (T.erase v) (erase_ssubset hv) ((erase_subset v T).trans sub)
    refine ⟨U,ut.trans (erase_subset ..),nu,?_⟩
    have step := card_erase_add_one hv
    have pos : 1 ≤ cut h*b := Nat.mul_pos (by unfold cut;positivity) H.pos
    have inc := log_increment T.card (T.erase v).card (nbr c S B v).card (4*(2*(h:ℝ)+8)*A)
      (by exact_mod_cast (show 0 < (T.erase v).card by omega)) (by exact_mod_cast step)
      (by positivity) (by exact_mod_cast cost)
    rw [← add_sum_erase T _ hv,Nat.cast_add]
    linarith only [inc,paid]

/-- A finite criterion for a marked central cycle and one further cycle.
There is no minimum colour degree requirement. -/
theorem mark (H : Caps c S B b A) (ha : b ≤ A) (size : S.card^2 ≤ b^3)
    (hp : 2 ≤ p) (hq : 1 ≤ q) (hm : 3 ≤ m) (room : m+p+q ≤ h)
    (openSide : 4 ≤ p+q ∨ 4 ≤ m)
    (big : (quad h : ℝ)*b^2 + logCost h*A*(1+Real.log S.card) < mass c S B) :
    Joint c S h (p+q) p m := by
  classical
  by_contra bad
  have bp := H.pos
  have ns : S.card ≤ b^2 := by
    by_contra! e
    linarith only [size,Nat.pow_lt_pow_left e (by decide : 2 ≠ 0),Nat.mul_le_mul_left (b^3) bp]
  have no : ¬ Double c S h (p+q) p := fun d => bad (d.joint (by omega) hm (by omega))
  let R := abundant c S h
  let X := S \ R
  have rs : R ⊆ S := fun _ e => (mem_abundant.mp e).1
  have xs : X ⊆ S := sdiff_subset
  have subcap := H.sub xs Subset.rfl
  have non (v) (hv : v ∈ X) (r : RootSupply c X v h) : False :=
    (mem_sdiff.mp hv).2 (mem_abundant.mpr ⟨xs hv,supply_mono r xs⟩)
  have nx := card_le_card xs
  have low := no_roots subcap (by omega : 3 ≤ h) non ha subcap.small (nx.trans ns)
    (by linarith only [Nat.mul_le_mul_right b ((Nat.pow_le_pow_left nx 2).trans size)])
  obtain ⟨U,ur,lim,paid⟩ := prune_marks H (by omega : 3 ≤ p+q) (by omega) hp (by omega) no (Subset.refl R)
  let T := U.filter fun x => width h*b < (nbr c S B x).card
  have few : T.card ≤ 1 := by
    by_contra! many
    obtain ⟨v,hv,w,hw,ne⟩ := one_lt_card.mp many
    obtain ⟨uv,dv⟩ := mem_filter.mp hv
    obtain ⟨uw,dw⟩ := mem_filter.mp hw
    obtain ⟨vs,rv⟩ := mem_abundant.mp (ur uv)
    obtain ⟨ws,rw⟩ := mem_abundant.mp (ur uw)
    exact bad (rich H vs ws ne rv rw dv dw hp hq hm room openSide)
  have rows : (∑ v ∈ U, (nbr c S B v).card) ≤ (cut h*width h+1)*b^2 := by
    have step (v : V) (_ : v ∈ U) : (nbr c S B v).card ≤ width h*b +
        if width h*b < (nbr c S B v).card then S.card else 0 := by
      have z : (nbr c S B v).card ≤ S.card := card_filter_le _ _
      split <;> omega
    have bound := sum_le_sum step
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at bound
    unfold T at few
    linarith only [bound,Nat.mul_le_mul_right (width h*b) lim,Nat.mul_le_mul_right S.card few,ns]
  have drop := mass_drop H.sym B xs
  have eq : S \ X = R := by
    ext v
    simp only [X,mem_sdiff]
    exact ⟨fun i => Classical.byContradiction fun e => i.2 ⟨i.1,e⟩,fun e => ⟨rs e,fun p => p.2 e⟩⟩
  rw [eq] at drop
  have a := Nat.cast_le (α:=ℝ) |>.mpr drop
  have d := Nat.cast_le (α:=ℝ) |>.mpr rows
  unfold quad logCost at big
  push_cast at a d big paid
  linarith only [big,a,d,paid,low,
    mul_le_mul_of_nonneg_left (logCard_mono xs)
      (by positivity : 0 ≤ (logarithmic (rootRate h):ℝ)*A),
    mul_le_mul_of_nonneg_left (logCard_mono rs)
      (by positivity : 0 ≤ 4*(2*(h:ℝ)+8)*A)]

end Rainbow.Corridor
