import Rainbow.Bridge
import Rainbow.Examples

open Finset
namespace Rainbow.Corridor
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S T U Y Z : Finset V} {B F : Finset C}
  {h l m p q b A j : ℕ} {v w x y z : V} {f g : ℕ → V}

namespace Eleven
abbrev P := Fin 11
noncomputable def line (i : ℕ) : P := if i=0 then 0 else if i=1 then 1 else 2
noncomputable def tri (x y z : P) (i : ℕ) := if i=1 then y else if i=2 then z else x
noncomputable def e0 : Finset (P × P) := stemEdges 2 line
noncomputable def e1 := e0 ∪ ringEdges 3 (tri 0 3 4)
noncomputable def e2 := e1 ∪ ringEdges 3 (tri 0 5 6)
noncomputable def e3 := e2 ∪ ringEdges 3 (tri 2 7 8)
noncomputable def e4 := e3 ∪ ringEdges 3 (tri 2 9 10)
noncomputable def x0 := (range 3).image line
noncomputable def x1 := x0 ∪ (range 3).image (tri 0 3 4)
noncomputable def x2 := x1 ∪ (range 3).image (tri 0 5 6)
noncomputable def x3 := x2 ∪ (range 3).image (tri 2 7 8)
noncomputable def x4 := x3 ∪ (range 3).image (tri 2 9 10)

def graph (x y : P) : Prop := (x,y) ∈ e4 ∨ (y,x) ∈ e4
noncomputable instance dec : DecidableRel graph := fun _ _ => by unfold graph;infer_instance

private lemma three (r : ℕ → P) (diff : r 0 ≠ r 1 ∧ r 0 ≠ r 2 ∧ r 1 ≠ r 2) :
    Set.InjOn r ↑(range 3) := by
  obtain ⟨u,v,w⟩ := diff
  intro i hi k hk e
  simp only [mem_coe,mem_range] at hi hk
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;>
      first | rfl | exact (u e).elim | exact (u e.symm).elim | exact (v e).elim |
        exact (v e.symm).elim | exact (w e).elim | exact (w e.symm).elim

private lemma new_pair (r : ℕ → P) (T : Finset P) (miss : r 1 ∉ T ∧ r 2 ∉ T) :
    ∀ i < 3, i ≠ 0 → r i ∉ T := by
  intro i hi ne
  rcases (show i=1 ∨ i=2 by omega) with rfl|rfl
  · exact miss.1
  exact miss.2

theorem build : Bridge univ graph ∧ e4.card = 14 := by
  have a : EndBouquets 2 line x0 e0 := .start
  have d : EndBouquets 2 line x1 e1 := a.add (m:=3) le_rfl (tri 0 3 4) rfl
    (three _ (by decide)) (.inl rfl) (new_pair _ _ (by decide))
  have e : EndBouquets 2 line x2 e2 := d.add (m:=3) le_rfl (tri 0 5 6) rfl
    (three _ (by decide)) (.inl rfl) (new_pair _ _ (by decide))
  have f : EndBouquets 2 line x3 e3 := e.add (m:=3) le_rfl (tri 2 7 8) rfl
    (three _ (by decide)) (.inr rfl) (new_pair _ _ (by decide))
  have g : EndBouquets 2 line x4 e4 := f.add (m:=3) le_rfl (tri 2 9 10) rfl
    (three _ (by decide)) (.inr rfl) (new_pair _ _ (by decide))
  rw [show x4=univ by decide] at g
  exact ⟨⟨line,_,_,_,three _ (by decide),g,.start,fun x y => by simp [graph]⟩,by decide⟩

theorem barrier : Barrier univ graph :=
  ⟨0,2,⟨3,4,5,6,by unfold Tri;decide⟩,⟨7,8,9,10,by unfold Tri;decide⟩,by decide,
    1,by decide,by decide,by decide⟩

private lemma acyclic {T : Finset P} (thin : ∀ x ∈ T, x ≠ 1 → (T.filter (graph x)).card ≤ 1) :
    ¬ Graph.HasCycle graph T := by
  rintro ⟨l,a,t⟩
  have sym (x y) (e : graph x y) : graph y x := Or.symm e
  have all (i : ℕ) (hi : i < l) : a i = 1 := by
    by_contra ne
    obtain ⟨u,v,neq,_,_,sub⟩ := t.neighbors sym (mem_image_of_mem _ (mem_range.mpr hi))
    have pair := (card_le_card sub).trans (thin _ (t.2.2.2 i hi).1 ne)
    rw [card_pair neq] at pair
    omega
  have hl := t.1
  exact (by decide : (0:ℕ) ≠ 1) (t.2.2.1 (mem_range.mpr (by omega)) (mem_range.mpr (by omega))
    ((all 0 (by omega)).trans (all 1 (by omega)).symm))

theorem split : Graph.SplitOne graph univ := by
  refine ⟨{0,1,2},subset_univ _,acyclic (by decide),acyclic (by decide),?_⟩
  decide

theorem missing : ¬ ChainRate.Contains univ graph := by
  rintro ⟨f,inj,_,edges⟩
  have two : ∀ u : P, 4 ≤ (univ.filter (graph u)).card → u=0 ∨ u=2 := by decide
  have hub (i : Fin 7) (deg : 4 ≤ (univ.filter (Graph.Chain i)).card) : f i=0 ∨ f i=2 := by
    apply two
    have sub : (univ.filter (Graph.Chain i)).image f ⊆ univ.filter (graph (f i)) := by
      intro y hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨mem_univ _,edges i j (mem_filter.mp hj).2⟩
    have size := card_le_card sub
    rw [card_image_of_injective _ inj] at size
    exact deg.trans size
  have no : ∀ x y : P, (x=0 ∨ x=2) → (y=0 ∨ y=2) → ¬ graph x y := by decide
  exact no _ _ (hub 2 (by decide)) (hub 4 (by decide)) (edges 2 4 (by decide))

theorem separation : ChainRate.Order univ graph ∧ Graph.SplitOne graph univ ∧
    ¬ Screen univ graph ∧ ¬ ChainRate.Contains univ graph :=
  ⟨bridge_order build.1 (obstruct barrier),split,obstruct barrier,missing⟩
end Eleven

end Rainbow.Corridor
