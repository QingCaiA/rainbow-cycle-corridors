import Rainbow.Root
import Rainbow.Rotate

open Finset
namespace Rainbow.Corridor
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S T U Y Z : Finset V} {B F : Finset C}
  {h l m p q b A j : ℕ} {v w x y z : V} {f g : ℕ → V}

/-- Index l is the repeated initial vertex. -/
structure Circuit (c : V → V → C) (S : Finset V) (f : ℕ → V) (l : ℕ) : Prop where
  close : f l = f 0
  inj : Set.InjOn f ↑(range l)
  diff : Set.InjOn (fun i => c (f i) (f (i+1))) ↑(range l)
  loc : ∀ i < l, f i ∈ S

noncomputable def used (f : ℕ → V) (l : ℕ) := (range l).image f

def Joint (c : V → V → C) (S : Finset V) (h l p m : ℕ) : Prop :=
  ∃ f, Circuit c S f l ∧ RootSupply c S (f 0) h ∧
    RootCycle c (S \ (used f l).erase (f p)) (links c f l) (f p) m

def Double (c : V → V → C) (S : Finset V) (h l p : ℕ) : Prop :=
  ∃ f, Circuit c S f l ∧ RootSupply c S (f 0) h ∧ RootSupply c S (f p) h

lemma Double.joint (d : Double c S h l p) (lh : l ≤ h) (hm : 3 ≤ m) (mh : m ≤ h) :
    Joint c S h l p m := by
  obtain ⟨a,i,r,t⟩ := d
  exact ⟨a,i,r,t ((used a l).erase (a p)) (links c a l) ((card_le_card (erase_subset ..)).trans (card_image_le.trans
    ((card_range _).le.trans lh))) ((links_le ..).trans lh) (not_mem_erase _ _) m hm mh⟩

/-- A flexible ordered pair supplies paths after arbitrary bounded exclusions. -/
def Roads (c : V → V → C) (S : Finset V) (h : ℕ) (y v : V) : Prop :=
  ∀ l, 2 ≤ l → l ≤ h → ∀ (U : Finset V) (F : Finset C), U.card ≤ h → F.card ≤ h →
    y ∉ U → v ∉ U → ∃ f, Trail c (S \ U) F f l ∧ f 0 = y ∧ f l = v

omit [DecidableEq V] [DecidableEq C] in
lemma Circuit.mono (a : Circuit c S f l) (sub : S ⊆ T) : Circuit c T f l :=
  ⟨a.close,a.inj,a.diff,fun i hi => sub (a.loc i hi)⟩

omit [DecidableEq V] [DecidableEq C] in
lemma Circuit.atIndex (a : Circuit c S f l) (hi : p < l) (ok : ∀ i < l, c (f i) (f (i+1)) ∉ F) :
    RootCycle c S F (f p) l :=
  rotate_root hi a.close a.inj a.diff (fun i e => ⟨a.loc i e,ok i e⟩)

/-- Join two paths from y to v, reversing the first. -/
lemma splice (sym : ∀ a b, c a b = c b a) (hq : 0 < q)
    (a : Trail c S F f p) (f0 : f 0 = y) (fp : f p = v)
    (d : Trail c T (links c f p ∪ F) g q) (g0 : g 0 = y) (gq : g q = v)
    (sub : T ⊆ S) (apart : ∀ i < q, 0 < i → g i ∉ verts f p) :
    ∃ u, Circuit c S u (p+q) ∧ u 0 = v ∧ u p = y ∧
      ∀ i < p+q, c (u i) (u (i+1)) ∉ F := by
  let u := fun i => if i ≤ p then f (p-i) else g (i-p)
  have left (i) (hi : i ≤ p) : u i = f (p-i) := if_pos hi
  have right (i) (hi : p ≤ i) : u i = g (i-p) := by
    rcases hi.eq_or_lt with rfl|lt
    · simp [u,f0,g0]
    · exact if_neg (by omega)
  have zero : u 0 = v := by simp [u,fp]
  have last : u (p+q) = u 0 := by rw [right _ (by omega),Nat.add_sub_cancel_left,gq,zero]
  have cross (i k) (hi : i ≤ p) (hk : p < k) (e : k < p+q) : u i ≠ u k := by
    rw [left _ hi,right _ hk.le]
    exact fun eq => apart (k-p) (by omega) (by omega) (eq ▸ mem_vert f (Nat.sub_le p i))
  have le (i) (hi : i < p) : c (u i) (u (i+1)) = c (f (p-(i+1))) (f (p-(i+1)+1)) := by
    rw [left _ hi.le,left _ hi,sym,show p-(i+1)+1 = p-i by omega]
  have re (i) (hi : p ≤ i) : c (u i) (u (i+1)) = c (g (i-p)) (g (i-p+1)) := by
    rw [right _ hi,right _ (by omega),show i+1-p = i-p+1 by omega]
  have mixed (i k) (hi : i < p) (hk : p ≤ k) (e : k < p+q) :
      c (u i) (u (i+1)) ≠ c (u k) (u (k+1)) := by
    rw [le _ hi,re _ hk]
    exact fun eq => d.ok (k-p) (by omega) (mem_union_left _
      (eq ▸ mem_link c f (show p-(i+1) < p by omega)))
  refine ⟨u,⟨last,?_,?_,?_⟩,zero,by simp [u,f0],?_⟩
  · intro i hi k hk eq
    simp only [mem_coe,mem_range] at hi hk
    change u i = u k at eq
    by_cases x : i ≤ p <;> by_cases z : k ≤ p
    · rw [left _ x,left _ z] at eq
      have := a.inj (mem_range.mpr (by omega : p-i < p+1)) (mem_range.mpr (by omega : p-k < p+1)) eq
      omega
    · exact (cross i k x (by omega) hk eq).elim
    · exact (cross k i z (by omega) hi eq.symm).elim
    rw [right _ (by omega),right _ (by omega)] at eq
    have := d.inj (mem_range.mpr (by omega : i-p < q+1)) (mem_range.mpr (by omega : k-p < q+1)) eq
    omega
  · intro i hi k hk eq
    simp only [mem_coe,mem_range] at hi hk
    change c (u i) (u (i+1)) = c (u k) (u (k+1)) at eq
    by_cases x : i < p <;> by_cases z : k < p
    · rw [le _ x,le _ z] at eq
      have := a.diff (mem_range.mpr (by omega : p-(i+1) < p)) (mem_range.mpr (by omega : p-(k+1) < p)) eq
      omega
    · exact (mixed i k x (by omega) hk eq).elim
    · exact (mixed k i z (by omega) hi eq.symm).elim
    rw [re _ (by omega),re _ (by omega)] at eq
    have := d.diff (mem_range.mpr (by omega : i-p < q)) (mem_range.mpr (by omega : k-p < q)) eq
    omega
  · intro i hi
    rcases le_or_gt i p with t|t
    · rw [left _ t];exact a.sub _ (Nat.sub_le ..)
    rw [right _ t.le];exact sub (d.sub _ (by omega))
  intro i hi
  rcases lt_or_ge i p with t|t
  · rw [le _ t];exact a.ok _ (by omega)
  rw [re _ t];exact fun e => d.ok _ (by omega : i-p < q) (mem_union_right _ e)

end Rainbow.Corridor
