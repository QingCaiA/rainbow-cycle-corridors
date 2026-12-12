import Rainbow.Change

open Finset
namespace Rainbow.Corridor
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S T U Y Z : Finset V} {B F : Finset C}
  {h l m p q b A j : ℕ} {v w x y z : V} {f g : ℕ → V}

/-! Canonical labelling. Rows 0, 1, 2 are the middle, the far petal,
and the near petal. Row 0 contains both identifications. -/
abbrev Point := ℕ × ℕ
noncomputable def mid (l i : ℕ) : Point := (0,if i=l then 0 else i)
noncomputable def endAt (s r p i : ℕ) : Point :=
  if i=0 ∨ i=r then (0,p) else (s,i)

noncomputable def nodes (l p m n : ℕ) : Finset Point :=
  used (mid l) l ∪ used (endAt 1 m p) m ∪ used (endAt 2 n 0) n
noncomputable def arcs (l p m n : ℕ) : Finset (Point × Point) :=
  ringEdges l (mid l) ∪ ringEdges m (endAt 1 m p) ∪ ringEdges n (endAt 2 n 0)
def adj (l p m n : ℕ) (x y : Point) : Prop :=
  (x,y) ∈ arcs l p m n ∨ (y,x) ∈ arcs l p m n
noncomputable instance decidableAdj (l p m n : ℕ) : DecidableRel (adj l p m n) :=
  fun _ _ => by unfold adj; infer_instance

lemma end_inj {s : ℕ} (hs : s ≠ 0) : Set.InjOn (endAt s m p) ↑(range m) := by
  intro i hi j hj eq
  simp only [mem_coe,mem_range] at hi hj
  by_cases a : i=0 <;> by_cases b : j=0 <;>
    simp [endAt,hi.ne,hj.ne,a,b,hs,Ne.symm hs] at eq <;> omega

theorem realize {n : ℕ} (hp : 2 ≤ p) (pl : p < l) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    Family l p m (nodes l p m n) (adj l p m n) ∧
    (nodes l p m n).card + 2 = l+m+n := by
  have s : Shape l p m (mid l) := by
    refine ⟨hp,pl,hm,by simp [mid],?_⟩
    intro i hi j hj eq
    simpa [mid,(mem_range.mp hi).ne,(mem_range.mp hj).ne] using eq
  have z : endAt 1 m p 0 = mid l p := by simp [endAt,mid,pl.ne]
  have w : endAt 2 n 0 0 = mid l 0 := by simp [endAt,mid]
  have a : ∀ i < m, i ≠ 0 → endAt 1 m p i ∉ used (mid l) l := by
    intro i hi ni
    simp [endAt,hi.ne,ni,used,mid]
  have b : ∀ i < n, i ≠ 0 → endAt 2 n 0 i ∉ used (mid l) l ∪ used (endAt 1 m p) m := by
    intro i hi ni
    simp [endAt,hi.ne,ni,used,mid]
    intros
    split <;> simp
  have one : Rims l p m (mid l) (used (mid l) l ∪ used (endAt 1 m p) m)
      (ringEdges l (mid l) ∪ ringEdges m (endAt 1 m p)) :=
    .base _ (by simp [endAt]) (end_inj (by decide)) z a
  have two : Rims l p m (mid l) (nodes l p m n) (arcs l p m n) :=
    one.add hn _ (by simp [endAt]) (end_inj (by decide)) w b
  obtain ⟨_,ends⟩ := (two.general s).info s.initial.1 s.initial.2.1
  refine ⟨⟨_,_,_,_,s,two,.start,?_⟩,?_⟩
  · intro x y
    constructor
    · rintro (e|e)
      · exact ⟨(ends _ e).1,(ends _ e).2,.inl e⟩
      · exact ⟨(ends _ e).2,(ends _ e).1,.inr e⟩
    exact fun e => e.2.2
  have num := petal_card hm (end_inj (s:=1) (by decide)) (by rw [z];exact s.mem.2) a
  have total := petal_card hn (end_inj (s:=2) (by decide))
    (by rw [w];exact mem_union_left _ s.mem.1) b
  have len : (used (mid l) l).card = l := by rw [used,card_image_iff.mpr s.inj,card_range]
  unfold nodes
  unfold used at *
  omega

noncomputable def old (i : Fin 7) : Point :=
  if i.val < 2 then (2,i.val+1) else if i.val < 5 then (0,i.val-2) else (1,i.val-4)

/-- The exception is exactly the old chain, including the orientations
needed for its inherited cover certificate. -/
lemma exceptional : ChainRate.Order (nodes 3 2 3 3) (adj 3 2 3 3) := by
  have inj : Function.Injective old := by unfold Function.Injective;decide
  have eq : ChainRate.base old = nodes 3 2 3 3 := by decide
  have same : ∀ e ∈ ChainRate.edges old, e ∈ arcs 3 2 3 3 ∨ e.swap ∈ arcs 3 2 3 3 := by
    decide
  have rev : ∀ e ∈ arcs 3 2 3 3, e ∈ ChainRate.edges old ∨ e.swap ∈ ChainRate.edges old := by
    decide
  apply ChainRate.family_order
  rw [← eq]
  refine ⟨old,_,_,_,inj,.start,.start,?_⟩
  have ends := (ChainRate.base_info inj).2.1
  intro x y
  constructor
  · rintro (e|e)
    · exact ⟨(ends _ e).1,(ends _ e).2,same _ e⟩
    · exact ⟨(ends _ e).2,(ends _ e).1,(same _ e).symm⟩
  rintro ⟨_,_,xy|yx⟩
  · exact rev _ xy
  exact (rev _ yx).symm

/-- d and e are the lengths of the two arcs between the cut vertices.
The terminal lengths are r and s. Sorting fixes the orientation. -/
theorem classification (d e r s : ℕ) (hd : 1 ≤ d) (he : 1 ≤ e) (hl : 3 ≤ d+e)
    (hr : 3 ≤ r) (hs : 3 ≤ s) :
    let X := nodes (d+e) (max d e) (max r s) (min r s)
    let G := adj (d+e) (max d e) (max r s) (min r s)
    X.card + 2 = d+e+r+s ∧
      (if d+e=3 ∧ r=3 ∧ s=3 then ChainRate.Order X G else Large X G) := by
  obtain ⟨a,n⟩ := realize (by omega : 2 ≤ max d e) (by omega : max d e < d+e)
    (by omega : 3 ≤ max r s) (by omega : 3 ≤ min r s)
  dsimp only
  refine ⟨by omega,?_⟩
  split
  · rw [show d+e=3 by omega,show max d e=2 by omega,show max r s=3 by omega,
      show min r s=3 by omega]
    exact exceptional
  exact family_order a (by omega)

end Rainbow.Corridor
