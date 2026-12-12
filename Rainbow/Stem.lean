import Rainbow.Bouquet

/-!
# Bouquets at the ends of a prescribed rainbow path

The path may have length zero. Only its endpoints need rooted cycles.
All vertices of the path keep their prescribed images during extension.
-/

open Finset
namespace Rainbow
variable {W V C : Type*} [DecidableEq W]
  {X : Finset W} {E : Finset (W × W)} {l h : ℕ}
  {a : ℕ → W} {f : ℕ → V} {c : V → V → C} {S : Finset V}

noncomputable def stemEdges (l : ℕ) (a : ℕ → W) : Finset (W × W) :=
  (range l).image fun i => (a i,a (i+1))

inductive EndBouquets (l : ℕ) (a : ℕ → W) : Finset W → Finset (W × W) → Prop
  | start : EndBouquets l a ((range (l+1)).image a) (stemEdges l a)
  | add {X E} (old : EndBouquets l a X E) {m : ℕ} (hm : 3 ≤ m) (b : ℕ → W)
      (cl : b m = b 0) (inj : Set.InjOn b ↑(range m))
      (root : b 0 = a 0 ∨ b 0 = a l) (fresh : ∀ i < m, i ≠ 0 → b i ∉ X) :
      EndBouquets l a (X ∪ (range m).image b) (E ∪ ringEdges m b)

private theorem stem_info (ai : Set.InjOn a ↑(range (l+1))) :
    (stemEdges l a).card ≤ 2*((range (l+1)).image a).card ∧
    ∀ e ∈ stemEdges l a, e.1 ∈ (range (l+1)).image a ∧ e.2 ∈ (range (l+1)).image a := by
  constructor
  · rw [card_image_iff.mpr ai,card_range]
    have len : (stemEdges l a).card ≤ l := card_image_le.trans (card_range _).le
    omega
  intro e he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  have il := mem_range.mp hi
  exact ⟨mem_image_of_mem a (mem_range.mpr (by omega)),
    mem_image_of_mem a (mem_range.mpr (by omega))⟩

private theorem stem_root {v : W} (eq : v = a 0 ∨ v = a l) :
    v ∈ (range (l+1)).image a := by
  rcases eq with rfl | rfl <;> exact mem_image_of_mem a (mem_range.mpr (by omega))

theorem EndBouquets.bouquets (p : EndBouquets l a X E) :
    Bouquets ((range (l+1)).image a) (stemEdges l a) X E := by
  induction p with
  | start => exact .start
  | add _ hm b cl inj root fresh ih => exact ih.add hm b cl inj (stem_root root) fresh

theorem EndBouquets.info (p : EndBouquets l a X E) (ai : Set.InjOn a ↑(range (l+1))) :
    E.card ≤ 2*X.card ∧ ∀ e ∈ E, e.1 ∈ X ∧ e.2 ∈ X :=
  p.bouquets.info (stem_info ai).1 (stem_info ai).2

theorem EndBouquets.cyclic (p : EndBouquets l a X E)
    (larger : X ≠ (range (l+1)).image a) : Cyclic X E := p.bouquets.cyclic larger

theorem EndBouquets.oriented (p : EndBouquets l a X E)
    (ai : Set.InjOn a ↑(range (l+1))) : Graph.Oriented E := by
  apply p.bouquets.oriented (stem_info ai).1 (stem_info ai).2
  intro x y xy yx
  obtain ⟨i,hi,ei⟩ := mem_image.mp xy
  obtain ⟨j,hj,ej⟩ := mem_image.mp yx
  simp only [Prod.mk.injEq] at ei ej
  have il := mem_range.mp hi
  have jl := mem_range.mp hj
  have h₁ : i = j+1 := ai (mem_range.mpr (by omega)) (mem_range.mpr (by omega))
    (ei.1.trans ej.2.symm)
  have h₂ : j = i+1 := ai (mem_range.mpr (by omega)) (mem_range.mpr (by omega))
    (ej.1.trans ei.2.symm)
  omega

private theorem stem_initial (ai : Set.InjOn a ↑(range (l+1))) (path : Trail c S ∅ f l) :
    ∃ g : W → V, (∀ j ≤ l, g (a j) = f j) ∧
      (∀ x ∈ (range (l+1)).image a, g x ∈ S) ∧
      Set.InjOn g ↑((range (l+1)).image a) ∧ Set.InjOn (tint c g) ↑(stemEdges l a) := by
  let u : ↥(range (l+1)) → W := fun j => a j.val
  let v : ↥(range (l+1)) → V := fun j => f j.val
  have iu : Function.Injective u := fun i j e => Subtype.ext (ai i.property j.property e)
  let g := Function.extend u v (fun _ => f 0)
  have read (j : ℕ) (hj : j ≤ l) : g (a j) = f j :=
    iu.extend_apply v (fun _ => f 0) ⟨j,mem_range.mpr (by omega)⟩
  refine ⟨g,read,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have il := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [read _ il]
    exact path.sub i il
  · intro x hx y hy eq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rw [read i (Nat.le_of_lt_succ (mem_range.mp hi)),
      read j (Nat.le_of_lt_succ (mem_range.mp hj))] at eq
    exact congrArg a (path.inj hi hj eq)
  · intro x hx y hy eq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have il := mem_range.mp hi
    have jl := mem_range.mp hj
    change c (g (a i)) (g (a (i+1))) = c (g (a j)) (g (a (j+1))) at eq
    rw [read i il.le,read (i+1) il,read j jl.le,read (j+1) jl] at eq
    exact congrArg (fun k => (a k,a (k+1))) (path.diff hi hj eq)

variable [DecidableEq V] [DecidableEq C]

/-- Extend the given path pointwise with arbitrary petals at either end. -/
theorem stem_extend (ai : Set.InjOn a ↑(range (l+1))) (p : EndBouquets l a X E)
    (size : X.card*2 ≤ h) (path : Trail c S ∅ f l)
    (supply : ∀ j ≤ l, j = 0 ∨ j = l → RootSupply c S (f j) h) :
    ∃ g : W → V, (∀ j ≤ l, g (a j) = f j) ∧ (∀ x ∈ X, g x ∈ S) ∧
      Set.InjOn g ↑X ∧ Set.InjOn (tint c g) ↑E := by
  induction p with
  | start => exact stem_initial ai path
  | @add X E old m hm b cl inj root fresh ih =>
    have base := old.bouquets.mono.1
    have br := base (stem_root root)
    have eq := petal_card hm inj br fresh
    have nx : 0 < X.card := card_pos.mpr ⟨_,br⟩
    obtain ⟨g,read,inside,vg,eg⟩ := ih (by omega)
    obtain ⟨ne,ends⟩ := old.info ai
    have good : RootSupply c S (g (b 0)) h := by
      rcases root with left | right
      · rw [left,read 0 (Nat.zero_le l)]
        exact supply 0 (Nat.zero_le l) (Or.inl rfl)
      · rw [right,read l le_rfl]
        exact supply l le_rfl (Or.inr rfl)
    obtain ⟨k,same,loc,vk,ek⟩ := extend_petal hm cl inj br fresh ends
      (by omega) (by omega) (by omega) inside vg eg good
    exact ⟨k,fun j hj => (same _ (base (mem_image_of_mem a
      (mem_range.mpr (by omega))))).trans (read j hj),loc,vk,ek⟩

theorem stem_place (ai : Set.InjOn a ↑(range (l+1))) (p : EndBouquets l a X E)
    (size : X.card*2 ≤ h) (path : Trail c S ∅ f l)
    (supply : ∀ j ≤ l, j = 0 ∨ j = l → RootSupply c S (f j) h) :
    Placed c S X E := by
  obtain ⟨g,_,inside,vg,eg⟩ := stem_extend ai p size path supply
  exact ⟨g,inside,vg,eg⟩

end Rainbow
