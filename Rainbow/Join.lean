import Rainbow.Shift

open Finset
namespace Rainbow.Corridor
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S T U Y Z : Finset V} {B F : Finset C}
  {h l m p q b A j : ℕ} {v w x y z : V} {f g : ℕ → V}

lemma second (a : Circuit c S f l) (rp : RootSupply c S (f 0) h)
    (d : Circuit c (S \ (used f l).erase (f p)) g m)
    (edges : ∀ i < m, c (g i) (g (i+1)) ∉ links c f l)
    (jm : j < m) (atj : g j = f p) : Joint c S h l p m := by
  refine ⟨f,a,rp,?_⟩
  rw [← atj] at d ⊢
  exact d.atIndex jm edges

/-- After moving the junction, the second circuit can play either role. -/
theorem relocate (sym : ∀ x y, c x y = c y x)
    (rv : RootSupply c S v h) (rw : RootSupply c S w h)
    (a : Circuit c (S.erase v) f m) (src : f 0 = w) (road : Roads c S h (f (m-1)) v)
    (hm : 3 ≤ m) (hp : 2 ≤ p) (hq : 2 ≤ q) (room : m+p+q ≤ h) :
    Joint c S h (p+q) p m ∧ Joint c S h m (m-1) (p+q) := by
  let y := f (m-1)
  let U := (used f m).erase y
  have nu : U.card ≤ m := (card_le_card (erase_subset ..)).trans
    (card_image_le.trans (card_range _).le)
  have ve (i) (hi : i < m) := (mem_erase.mp (a.loc i hi)).1
  have ne : y ≠ v := ve (m-1) (by omega)
  have out : v ∉ U := by
    intro e
    obtain ⟨i,hi,eq⟩ := mem_image.mp (mem_erase.mp e).2
    exact ve i (mem_range.mp hi) eq
  obtain ⟨g,d,g0,gp,col⟩ := road.circuit sym ne hp (show 1 ≤ q by omega)
    (by omega) (U:=U) (F:=links c f m) (by omega) (by have := links_le c f m;omega)
    (not_mem_erase _ _) out (by omega)
  constructor
  · refine ⟨g,d.mono sdiff_subset,by rwa [g0],?_⟩
    rw [gp]
    apply rotate_root (f:=f) (by omega : m-1 < m) a.close a.inj a.diff
    intro i hi
    refine ⟨mem_sdiff.mpr ⟨(mem_erase.mp (a.loc i hi)).2,?_⟩,?_⟩
    · intro e
      obtain ⟨neq,inset⟩ := mem_erase.mp e
      obtain ⟨j,hj,eq⟩ := mem_image.mp inset
      exact (mem_sdiff.mp (d.loc j (mem_range.mp hj))).2 (eq.symm ▸ mem_erase.mpr
        ⟨neq,mem_image_of_mem f (mem_range.mpr hi)⟩ : g j ∈ U)
    intro e
    obtain ⟨j,hj,eq⟩ := mem_image.mp e
    exact col j (mem_range.mp hj) (eq.symm ▸ mem_link c f hi)
  · exact second (a.mono (erase_subset ..)) (by rwa [src]) d col (by omega) gp

theorem rich (H : Caps c S B b A) (hv : v ∈ S) (hw : w ∈ S) (vw : v ≠ w)
    (rv : RootSupply c S v h) (rw : RootSupply c S w h)
    (dv : width h*b < (nbr c S B v).card) (dw : width h*b < (nbr c S B w).card)
    (hp : 2 ≤ p) (hq : 1 ≤ q) (hm : 3 ≤ m) (room : m+p+q ≤ h)
    (openSide : 4 ≤ p+q ∨ 4 ≤ m) : Joint c S h (p+q) p m := by
  by_cases r : Roads c S h v w
  · exact (r.double H.sym vw hp hq (by omega) rw rv).joint (by omega) hm (by omega)
  by_cases adj : q = 1
  · subst q
    by_cases long : 3 ≤ p
    · obtain ⟨f,t,f0,fp⟩ := free_bridge H (by omega : 3 ≤ h) hv hw vw
        (by exact lt_of_le_of_lt (Nat.mul_le_mul_right b (by unfold width;omega)) dv)
        (by exact lt_of_le_of_lt (Nat.mul_le_mul_right b (by unfold width;omega)) dw)
        p long (by omega) (insert (c v w) ∅) (by simp;omega)
      obtain ⟨u,d,u0,up,_⟩ := short_side H.sym (F:=∅) t f0 fp vw (by simp)
      exact Double.joint ⟨u,d,by rwa [u0],by rwa [up]⟩ (by omega) hm (by omega)
    obtain ⟨f,t,a,roads⟩ := shift H hv hw vw dv dw r (by omega : 3 ≤ p+1) (by omega)
    have pair := relocate H.sym rv rw t a roads (by omega)
      (by omega : 2 ≤ m-2) (by decide : 2 ≤ 2) (by omega)
    rw [show p+1-1 = p by omega,show m-2+2=m by omega] at pair
    exact pair.2
  obtain ⟨f,t,a,roads⟩ := shift H hv hw vw dv dw r hm (by omega)
  exact (relocate H.sym rv rw t a roads hm hp (by omega : 2 ≤ q) room).1

end Rainbow.Corridor
