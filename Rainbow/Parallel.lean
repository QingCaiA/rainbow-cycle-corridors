import Rainbow.TwoPalettes

open Finset
namespace Rainbow.Corridor
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S T U Y Z : Finset V} {B F : Finset C}
  {h l m p q b A j : ℕ} {v w x y z : V} {f g : ℕ → V}

open Layer ChainRate
variable {a d : ℕ} {D : Finset C}

/-- A two-edge path with both endpoints still able to take arbitrary petals. -/
def Span (c : V → V → C) (S : Finset V) (h : ℕ) : Prop :=
  ∃ f, Trail c S ∅ f 2 ∧ RootSupply c S (f 0) h ∧ RootSupply c S (f 2) h

/-- Keep the full degrees of every available root, with no hypothesis on
their internal colouring. -/
lemma incident (H : Caps c S D d A) (hh : 3 ≤ h)
    (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a) (da : d ≤ A)
    (n : S.card ≤ A) (ns : S.card^2*a ≤ d^4)
    (ds : d^2 ≤ 4*b*a) (logs : (A:ℝ)*(1+Real.log S.card) ≤ (b:ℝ)*a) :
    mass c S D ≤ (4*quadratic (rootRate h)+logarithmic (rootRate h))*b*a +
      2*∑ v ∈ abundant c S h, (nbr c S D v).card := by
  let R := abundant c S h
  let X := S \ R
  have rs : R ⊆ S := fun _ e => (mem_abundant.mp e).1
  have xs : X ⊆ S := sdiff_subset
  have no (v) (hv : v ∈ X) (p : RootSupply c X v h) : False :=
    (mem_sdiff.mp hv).2 (mem_abundant.mpr ⟨xs hv,supply_mono p xs⟩)
  have low := no_roots (H.sub xs Subset.rfl) hh no da
    (fun i hi => (mass_mono xs Subset.rfl).trans (tiny i hi))
    ((card_le_card xs).trans (n.trans H.sq))
    ((Nat.mul_le_mul_right a (Nat.pow_le_pow_left (card_le_card xs) 2)).trans ns)
  have drop := mass_drop H.sym D xs
  have eq : S \ X = R := by
    ext v
    simp only [X,mem_sdiff]
    exact ⟨fun i => Classical.byContradiction fun e => i.2 ⟨i.1,e⟩,
      fun e => ⟨rs e,fun p => p.2 e⟩⟩
  rw [eq] at drop
  have lx : (A:ℝ)*(1+Real.log X.card) ≤ (b:ℝ)*a :=
    (mul_le_mul_of_nonneg_left (add_le_add_left (logCard_mono xs) 1) (Nat.cast_nonneg (α:=ℝ) A)).trans logs
  apply drop.trans
  apply Nat.add_le_add_right
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  have dr : (d:ℝ)^2 ≤ 4*(b:ℝ)*a := by exact_mod_cast ds
  linarith only [low,mul_le_mul_of_nonneg_left dr
    (by positivity : (0:ℝ) ≤ quadratic (rootRate h)),mul_le_mul_of_nonneg_left lx
    (by positivity : (0:ℝ) ≤ logarithmic (rootRate h))]

/-- The first palette forces more roots than can imitate even one
incidence of the second palette. -/
theorem span (H : Caps c S B b A) (hh : 3 ≤ h)
    (small : ∀ i ∈ D, mass c S {i} ≤ 2*a) (sz : Sizes S.card a b d A)
    (many : cost h*b*b < mass c S B) (many' : cost h*b*a < mass c S D) :
    Span c S h := by
  let R := abundant c S h
  have large : 2*a < R.card := by
    by_contra! few
    have inc := incident H hh H.small sz.ba sz.order sz.med
      (show b^2 ≤ 4*b*b by nlinarith) (sz.logs.trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr sz.ab) (by positivity)))
    have u : (∑ v ∈ R, (nbr c S B v).card) ≤ 2*a*S.card := by
      have e := sum_le_sum (s:=R) (fun v _ => show (nbr c S B v).card ≤ S.card from card_filter_le _ _)
      rw [sum_const,smul_eq_mul] at e
      exact e.trans (Nat.mul_le_mul_right _ few)
    unfold R at u
    unfold cost at many
    linarith only [many,inc,u,sz.width,Nat.zero_le (b*b)]
  have K : Caps c S D d A := ⟨H.sym,sz.ap.trans sz.ad,sz.cap,H.all,fun i hi =>
    (small i hi).trans (Nat.mul_le_mul_left _ sz.ad)⟩
  have inc := incident K hh small sz.da sz.order sz.tiny sz.ds sz.logs
  have existsEdge : ∃ v ∈ R, ∃ y, y ∈ nbr c S D v := by
    by_contra! no
    have zero : (∑ v ∈ abundant c S h, (nbr c S D v).card) = 0 := by
      apply sum_eq_zero
      intro v hv
      exact card_eq_zero.mpr (subset_empty.mp fun y hy => (no v hv y hy).elim)
    unfold cost at many'
    linarith only [zero,inc,many',Nat.zero_le (b*a)]
  obtain ⟨v,hv,y,hy⟩ := existsEdge
  obtain ⟨ys,vy,dy⟩ := mem_nbr.mp hy
  obtain ⟨vs,rv⟩ := mem_abundant.mp hv
  have few := degree_bound H.sym ys (small _ dy)
  have miss : ¬ R ⊆ insert y (nbr c S {c v y} y) := by
    intro incl
    have := (card_le_card incl).trans (card_insert_le ..)
    have := sz.ap
    omega
  obtain ⟨w,hw,out⟩ := not_subset.mp miss
  obtain ⟨ws,rw⟩ := mem_abundant.mp hw
  have yw : y ≠ w := fun e => out (mem_insert.mpr (.inl e.symm))
  have ne : c y w ≠ c v y := fun e => out (mem_insert_of_mem
    (mem_nbr.mpr ⟨ws,yw,mem_singleton.mpr e⟩))
  have vw : v ≠ w := fun e => ne (by rw [e,H.sym])
  obtain ⟨f,t,f0,f2,_⟩ := seed vs ys vy (F:=∅) (by simp) ws vw yw (by simp) ne
  exact ⟨f,t,by rwa [f0],by rwa [f2]⟩

end Rainbow.Corridor
