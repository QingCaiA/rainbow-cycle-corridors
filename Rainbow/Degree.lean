import Rainbow.Rims
import Rainbow.Bridge
import Rainbow.Examples

open Finset
namespace Rainbow.Corridor
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S T U Y Z : Finset V} {B F : Finset C}
  {h l m p q b A j : ℕ} {v w x y z : V} {f g : ℕ → V}

variable {W : Type*} [DecidableEq W] {a r : ℕ → W} {X R : Finset W}
  {D E : Finset (W × W)} {G : W → W → Prop}

variable {L : Finset W}
def Thin (X : Finset W) (E : Finset (W × W)) : Prop :=
  ∀ T ⊆ X, T.Nonempty → ∃ x ∈ T, ∃ K : Finset W, K.card ≤ 2 ∧
    ∀ y ∈ T, (x,y) ∈ E ∨ (y,x) ∈ E → y ∈ K

lemma ring_bound (hl : 3 ≤ l) (cl : a l = a 0) (inj : Set.InjOn a ↑(range l))
    (x : W) (T : Finset W) :
    ∃ K : Finset W, K.card ≤ 2 ∧ ∀ y ∈ T,
      (x,y) ∈ ringEdges l a ∨ (y,x) ∈ ringEdges l a → y ∈ K := by
  let A := T.filter fun y => (x,y) ∈ ringEdges l a
  let B := T.filter fun y => (y,x) ∈ ringEdges l a
  have u : A.card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro y z hy hz
    obtain ⟨i,hi,ei⟩ := mem_image.mp (mem_filter.mp hy).2
    obtain ⟨k,hk,ek⟩ := mem_image.mp (mem_filter.mp hz).2
    simp only [Prod.mk.injEq] at ei ek
    have same := inj hi hk (ei.1.trans ek.1.symm)
    rw [← ei.2,← ek.2,same]
  have v : B.card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro y z hy hz
    obtain ⟨i,hi,ei⟩ := mem_image.mp (mem_filter.mp hy).2
    obtain ⟨k,hk,ek⟩ := mem_image.mp (mem_filter.mp hz).2
    simp only [Prod.mk.injEq] at ei ek
    let s := fun j => if j+1 = l then 0 else j+1
    have small (j) (e : j < l) : s j < l := by unfold s;split <;> omega
    have read (j) : a (s j) = a (j+1) := by
      unfold s
      split
      · rename_i h;rw [h,cl]
      rfl
    have same := inj (mem_range.mpr (small i (mem_range.mp hi))) (mem_range.mpr (small k (mem_range.mp hk)))
      ((read i).trans (ei.2.trans (ek.2.symm.trans (read k).symm)))
    have eq : i=k := by unfold s at same;split_ifs at same <;> omega
    rw [← ei.1,← ek.1,eq]
  refine ⟨A ∪ B,(card_union_le ..).trans (by omega),?_⟩
  intro y hy e
  exact mem_union.mpr (e.imp (fun h => mem_filter.mpr ⟨hy,h⟩) (fun h => mem_filter.mpr ⟨hy,h⟩))

lemma thin_soil (d : Bouquets R D X E) (init : Thin R D) (few : D.card ≤ 2*R.card)
    (ends : ∀ e ∈ D, e.1 ∈ R ∧ e.2 ∈ R) : Thin X E := by
  induction d with
  | start => exact init
  | @add X E old l hl a cl inj _ fresh ih =>
    intro T _ ne
    by_cases inside : T ⊆ X
    · obtain ⟨x,hx,K,z,ok⟩ := ih T inside ne
      refine ⟨x,hx,K,z,?_⟩
      have no (x y : W) (h : x ∈ T) (k : y ∈ T) (e : (x,y) ∈ ringEdges l a) : False := by
        obtain ⟨i,hi,eq⟩ := mem_image.mp e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        by_cases zero : i=0
        · subst i
          exact fresh 1 (by omega) (by decide) (inside k)
        exact fresh i (mem_range.mp hi) zero (inside h)
      intro y hy e
      exact ok _ hy (e.imp (fun h => (mem_union.mp h).resolve_right (no x y hx hy))
        (fun h => (mem_union.mp h).resolve_right (no y x hy hx)))
    obtain ⟨x,hx,out⟩ := not_subset.mp inside
    obtain ⟨K,num,ok⟩ := ring_bound hl cl inj x T
    refine ⟨x,hx,K,num,?_⟩
    have loc := (old.info few ends).2
    intro y hy e
    exact ok _ hy (e.imp (fun h => (mem_union.mp h).resolve_left (fun r => out (loc _ r).1))
      (fun h => (mem_union.mp h).resolve_left (fun r => out (loc _ r).2)))

lemma thin_forest (d : ForestOver R D X E) (init : Thin R D) (few : D.card ≤ 2*R.card)
    (ends : ∀ e ∈ D, e.1 ∈ R ∧ e.2 ∈ R) : Thin X E := by
  induction d with
  | start => exact init
  | @isolated X E old u fresh ih =>
    intro T sub ne
    by_cases h : u ∈ T
    · have loc := (old.bounds few ends).2
      refine ⟨u,h,∅,by simp,?_⟩
      intro y _ e
      exact (fresh (e.elim (fun t => (loc _ t).1) (fun t => (loc _ t).2))).elim
    exact ih T (fun x hx => (mem_insert.mp (sub hx)).resolve_left (fun e => h (e ▸ hx))) ne
  | @leaf X E old x u parent fresh ih =>
    intro T sub ne
    by_cases h : u ∈ T
    · have loc := (old.bounds few ends).2
      refine ⟨u,h,{x},by simp,?_⟩
      intro y _ e
      rcases e with a|a
      · have eq := (mem_insert.mp a).resolve_right (fun t => fresh (loc _ t).1)
        exact (fresh ((Prod.mk.inj eq).1.symm ▸ parent)).elim
      have eq := (mem_insert.mp a).resolve_right (fun t => fresh (loc _ t).2)
      exact mem_singleton.mpr (Prod.mk.inj eq).1
    obtain ⟨z,hz,K,num,ok⟩ := ih T
      (fun x hx => (mem_insert.mp (sub hx)).resolve_left (fun e => h (e ▸ hx))) ne
    refine ⟨z,hz,K,num,?_⟩
    intro y hy e
    exact ok _ hy (e.imp (fun t => (mem_insert.mp t).resolve_left
      (fun eq : (z,y) = (x,u) => h ((Prod.mk.inj eq).2 ▸ hy))) (fun t => (mem_insert.mp t).resolve_left
      (fun eq : (y,z) = (x,u) => h ((Prod.mk.inj eq).2 ▸ hz))))

lemma degree [DecidableRel G] (t : Thin X E) (cov : Graph.Covers G X E) (cy : Graph.HasCycle G X) :
    ChainRate.DegTwo X G := by
  constructor
  · intro T sub ne
    obtain ⟨x,hx,K,num,ok⟩ := t T sub ne
    refine ⟨x,hx,(card_le_card ?_).trans num⟩
    intro y hy
    obtain ⟨ht,e⟩ := mem_filter.mp hy
    exact ok _ ht ((cov x y).mpr ⟨sub hx,sub ht,e⟩)
  obtain ⟨l,a,hl,cl,inj,mem⟩ := cy
  let U := used a l
  have sub : U ⊆ X := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem i (mem_range.mp hi)).1
  let J := fun x y => (x,y) ∈ E ∨ (y,x) ∈ E
  have c : Graph.Circuit J U a l := ⟨hl,cl,inj,fun i hi =>
    ⟨mem_image_of_mem _ (mem_range.mpr hi),(cov _ _).mpr ⟨(mem i hi).1,sub (ring_next cl hi),(mem i hi).2⟩⟩⟩
  refine ⟨U,sub,⟨a 0,mem_image_of_mem _ (mem_range.mpr (by omega))⟩,?_⟩
  intro x hx
  obtain ⟨u,v,ne,ux,xv⟩ := c.two hx
  obtain ⟨hu,_,e⟩ := c.arc ux
  obtain ⟨_,hv,d⟩ := c.arc xv
  have pair : ({u,v} : Finset W) ⊆ U.filter (G x) :=
    insert_subset (mem_filter.mpr ⟨hu,((cov x u).mp (Or.symm e)).2.2⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv,((cov x v).mp d).2.2⟩))
  exact (card_pair ne).ge.trans (card_le_card pair)

theorem Family.degree_two [DecidableRel G] (f : Family l p m X G) : ChainRate.DegTwo X G := by
  obtain ⟨a,R,D,E,s,d,t,cov⟩ := f
  have bl := d.general s
  obtain ⟨few,ends,_⟩ := s.initial
  obtain ⟨few',ends'⟩ := bl.info few ends
  have init : Thin (used a l) (ringEdges l a) := by
    intro T _ ne
    obtain ⟨x,hx⟩ := ne
    exact ⟨x,hx,ring_bound s.hl s.cl s.inj x T⟩
  exact degree (thin_forest t (thin_soil bl init few ends) few' ends') cov
    ⟨l,a,s.hl,s.cl,s.inj,fun i hi =>
      ⟨t.mono.1 (bl.mono.1 (mem_image_of_mem a (mem_range.mpr hi))),
       ((cov _ _).mp (.inl (t.mono.2 (bl.mono.2 (mem_image_of_mem
         (fun j => (a j,a (j+1))) (mem_range.mpr hi)))))).2.2⟩⟩

theorem Bridge.degree_two [DecidableRel G] (b : Bridge X G) (no : ¬ Screen X G) :
    ChainRate.DegTwo X G := by
  obtain ⟨a,R,D,E,ai,d,t,cov⟩ := b
  have cy : Graph.HasCycle G X := Classical.byContradiction fun miss =>
    no ⟨∅,empty_subset _,by rwa [sdiff_empty],by simp⟩
  let T := (range 3).image a
  have size : T.card = 3 := by rw [show T = (range 3).image a from rfl,card_image_iff.mpr ai,card_range]
  have seedStem : EndBouquets 2 a T (stemEdges 2 a) := .start
  have init : Thin T (stemEdges 2 a) := by
    intro U sub ne
    obtain ⟨x,hx⟩ := ne
    refine ⟨x,hx,T.erase x,by rw [card_erase_of_mem (sub hx),size],?_⟩
    intro y hy e
    refine mem_erase.mpr ⟨?_,sub hy⟩
    rintro rfl
    have xx := e.elim id id
    exact seedStem.oriented ai _ _ xx xx
  obtain ⟨few,ends⟩ := seedStem.info ai
  obtain ⟨few',ends'⟩ := d.info ai
  exact degree (thin_forest t (thin_soil d.bouquets init few ends) few' ends') cov cy

end Rainbow.Corridor
