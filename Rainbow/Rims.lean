import Rainbow.Circuit
import Rainbow.Fringe

open Finset
namespace Rainbow.Corridor
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S T U Y Z : Finset V} {B F : Finset C}
  {h l m p q b A j : ℕ} {v w x y z : V} {f g : ℕ → V}

variable {W : Type*} [DecidableEq W] {a r : ℕ → W} {X R : Finset W}
  {D E : Finset (W × W)} {G : W → W → Prop}

/-- Start with the l-cycle a and the m-cycle r attached at position p.
Further cycles attach at position 0 of a, with fresh interiors. -/
inductive Rims (l p m : ℕ) (a : ℕ → W) : Finset W → Finset (W × W) → Prop
  | base (r : ℕ → W) (cl : r m = r 0) (inj : Set.InjOn r ↑(range m))
      (root : r 0 = a p) (fresh : ∀ i < m, i ≠ 0 → r i ∉ used a l) :
      Rims l p m a (used a l ∪ used r m) (ringEdges l a ∪ ringEdges m r)
  | add {X E} (old : Rims l p m a X E) {j : ℕ} (hj : 3 ≤ j) (r : ℕ → W)
      (cl : r j = r 0) (inj : Set.InjOn r ↑(range j))
      (root : r 0 = a 0) (fresh : ∀ i < j, i ≠ 0 → r i ∉ X) :
      Rims l p m a (X ∪ used r j) (E ∪ ringEdges j r)

structure Shape (l p m : ℕ) (a : ℕ → W) : Prop where
  hp : 2 ≤ p
  pl : p < l
  hm : 3 ≤ m
  cl : a l = a 0
  inj : Set.InjOn a ↑(range l)

def Family (l p m : ℕ) (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ a R D E, Shape l p m a ∧ Rims l p m a R D ∧ ForestOver R D X E ∧ Graph.Covers G X E

omit [DecidableEq W] in
lemma Shape.hl (s : Shape l p m a) : 3 ≤ l := lt_of_le_of_lt s.hp s.pl

lemma Shape.mem (s : Shape l p m a) : a 0 ∈ used a l ∧ a p ∈ used a l :=
  ⟨mem_image_of_mem _ (mem_range.mpr (by have := s.hl;omega)),mem_image_of_mem _ (mem_range.mpr s.pl)⟩

lemma Shape.initial (s : Shape l p m a) :
    (ringEdges l a).card ≤ 2*(used a l).card ∧
    (∀ e ∈ ringEdges l a, e.1 ∈ used a l ∧ e.2 ∈ used a l) ∧
    Graph.Oriented (ringEdges l a) := by
  have one := (one_ring s.hl a s.cl s.inj).1
  have e := Graph.oriented one
  obtain ⟨_,_,rings,t⟩ := one
  obtain ⟨n,sub⟩ := t.info rings
  exact ⟨n.trans (by unfold used;omega),sub,e⟩

lemma Rims.general (d : Rims l p m a X E) (s : Shape l p m a) :
    Bouquets (used a l) (ringEdges l a) X E := by
  induction d with
  | base r cl inj root fresh =>
    exact .add .start s.hm r cl inj (by rw [root]; exact s.mem.2) fresh
  | add _ hj r cl inj root fresh ih =>
    exact ih.add hj r cl inj (by rw [root]; exact s.mem.1) fresh

lemma Rims.size (d : Rims l p m a X E) (s : Shape l p m a) : m+l ≤ X.card+1 := by
  induction d with
  | base r cl inj root fresh =>
    have num := petal_card s.hm inj (show r 0 ∈ used a l by rw [root];exact s.mem.2) fresh
    rw [show (used a l).card = l by rw [used,card_image_iff.mpr s.inj,card_range]] at num
    exact (add_comm m l).le.trans num.ge
  | add _ _ _ _ _ _ _ ih =>
    exact ih.trans (Nat.add_le_add_right (card_le_card (subset_union_left ..)) _)



/-- Transfer a marked circuit and its terminal cycle to any labelling. -/
lemma base_place (s : Shape l p m a) (cl : r m = r 0) (inj : Set.InjOn r ↑(range m))
    (root : r 0 = a p) (fresh : ∀ i < m, i ≠ 0 → r i ∉ used a l)
    (joint : Joint c S h l p m) :
    ∃ g : W → V, RootSupply c S (g (a 0)) h ∧ (∀ x ∈ used a l ∪ used r m, g x ∈ S) ∧
      Set.InjOn g ↑(used a l ∪ used r m) ∧
      Set.InjOn (tint c g) ↑(ringEdges l a ∪ ringEdges m r) := by
  obtain ⟨u,t,sup,v,v0,vc,vi,ei,mem⟩ := joint
  let f := fun x => u (Function.invFunOn a ↑(range l) x)
  have read (i) (hi : i < l) : f (a i) = u i :=
    congrArg u (s.inj.leftInvOn_invFunOn (mem_range.mpr hi))
  have hl := s.hl
  have edges (i) (hi : i < l) : tint c f (a i,a (i+1)) = c (u i) (u (i+1)) := by
    change c (f (a i)) (f (a (i+1))) = _
    rw [read _ hi]
    rcases Nat.lt_or_eq_of_le (show i+1 ≤ l from hi) with z|z
    · rw [read _ z]
    · rw [z,s.cl,t.close,read 0 (by omega)]
  have vf : Set.InjOn f ↑(used a l) := by
    intro x hx y hy e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    rw [read _ (mem_range.mp hi),read _ (mem_range.mp hk)] at e
    exact congrArg a (t.inj hi hk e)
  have ef : Set.InjOn (tint c f) ↑(ringEdges l a) := by
    intro x hx y hy e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    rw [edges _ (mem_range.mp hi),edges _ (mem_range.mp hk)] at e
    rw [t.diff hi hk e]
  obtain ⟨g,old,new⟩ := glue_maps s.hm cl inj fresh vc
    (show v 0 = f (r 0) by rw [root,read _ s.pl,v0])
  refine ⟨g,by rwa [old _ s.mem.1,read 0 (by omega)],?_,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with ho|hn
    · rw [old x ho]
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ho
      rw [read _ (mem_range.mp hi)]
      exact t.loc i (mem_range.mp hi)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    rw [new _ (mem_range.mp hi).le]
    exact (mem_sdiff.mp (mem i (mem_range.mp hi)).1).1
  · refine glue_injection vf old vi (fun i hi => new i hi.le) ?_
    intro x hx k hk eq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [read _ (mem_range.mp hi)] at eq
    have same : u i = u p := by
      apply Classical.byContradiction
      intro ne
      have inside : u i ∈ (used u l).erase (u p) := mem_erase.mpr ⟨ne,mem_image_of_mem u hi⟩
      exact (mem_sdiff.mp (mem k hk).1).2 (eq ▸ inside)
    have ip := t.inj hi (mem_range.mpr s.pl) same
    have k0 := vi (mem_range.mpr hk) (mem_range.mpr (by have := s.hm;omega : 0 < m))
      (eq.symm.trans (same.trans v0.symm))
    rw [ip,k0,root]
  · refine glue_injection ef (tint_eq s.initial.2.1 old) ei ?_ ?_
    · intro i hi
      change c (g (r i)) (g (r (i+1))) = _
      rw [new _ hi.le,new _ hi]
    intro e he k hk eq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    rw [edges _ (mem_range.mp hi)] at eq
    exact ((mem k hk).2 (eq ▸ mem_link c u (mem_range.mp hi))).elim

lemma Rims.place (d : Rims l p m a X E) (s : Shape l p m a)
    (joint : Joint c S h l p m) (size : 2*X.card ≤ h) :
    ∃ g : W → V, RootSupply c S (g (a 0)) h ∧ (∀ x ∈ X, g x ∈ S) ∧
      Set.InjOn g ↑X ∧ Set.InjOn (tint c g) ↑E := by
  induction d with
  | base _ cl inj root fresh => exact base_place s cl inj root fresh joint
  | @add X E old j hj r cl inj root fresh ih =>
    have bl := old.general s
    have first := bl.mono.1 s.mem.1
    have centre : r 0 ∈ X := by rwa [root]
    have num := petal_card hj inj centre fresh
    change 2*(X ∪ (range j).image r).card ≤ h at size
    have xp := card_pos.mpr (show X.Nonempty from ⟨_,first⟩)
    obtain ⟨f,sup,loc,vf,ef⟩ := ih (by omega)
    obtain ⟨few,ends⟩ := bl.info s.initial.1 s.initial.2.1
    obtain ⟨g,eq,wherein,vg,eg⟩ := extend_petal (h:=h) hj cl inj centre fresh ends
      (by omega) (by omega) (by omega) loc vf ef (by rwa [root])
    exact ⟨g,by rwa [eq _ first],wherein,vg,eg⟩

end Rainbow.Corridor
