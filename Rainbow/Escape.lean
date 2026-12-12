import Rainbow.Roads
import Rainbow.Collision

open Finset
namespace Rainbow.Corridor
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S T U Y Z : Finset V} {B F : Finset C}
  {h l m p q b A j : ℕ} {v w x y z : V} {f g : ℕ → V}

open ChainRate
noncomputable def width (h : ℕ) :=
  5 * bridgeRate (2*h) + freeRate h + h + 2*toll h + 10*h + 32

/-- A large set of leaves with a common colour at w. The edge wy can
be the last edge of a cycle, even if its colour has very large degree. -/
theorem escape (H : Caps c S B b A) (hw : w ∈ S) (vw : v ≠ w)
    (dw : width h*b < (nbr c S B w).card)
    (large : 8*b < Y.card) (ys : Y ⊆ S) (out : ∀ y ∈ Y, v ≠ y ∧ w ≠ y)
    (i : C) (fixed : ∀ y ∈ Y, c w y = i) (hm : 3 ≤ m) (mh : m ≤ h) :
    ∃ u, Circuit c (S.erase v) u m ∧ u 0 = w ∧ u (m-1) ∈ Y := by
  let R := S.erase v
  have wr := mem_erase.mpr ⟨vw.symm,hw⟩
  have K := H.sub (erase_subset v S) Subset.rfl
  have bp := H.pos
  have big : bridgeRate (2*h)*(5*b) < (nbr c R B w).card := by
    have sub : nbr c S B w ⊆ insert v (nbr c R B w) := by
      intro x hx
      obtain ⟨xs,wx,col⟩ := mem_nbr.mp hx
      by_cases eq : x = v
      · exact mem_insert.mpr (.inl eq)
      exact mem_insert_of_mem (mem_nbr.mpr ⟨mem_erase.mpr ⟨eq,xs⟩,wx,col⟩)
    have a := (card_le_card sub).trans (card_insert_le ..)
    have t : 5*bridgeRate (2*h)+1 ≤ width h := by unfold width;omega
    linarith only [Nat.mul_le_mul_right b t,bp,a,dw]
  have wide : Caps c R B (5*b) A :=
    ⟨H.sym,by omega,H.sq.trans (Nat.pow_le_pow_left (by omega) _),K.all,
      fun j hj => (K.small j hj).trans (by omega)⟩
  obtain ⟨T,sub,good,room⟩ := bridge_room wide (by omega) wr big (m-4) (by omega)
  let Z := deep c T ∅ (2*h) (m-4)
  have zs : Z ⊆ nbr c R B w := (deep_sub ..).trans sub
  have rz : Z ⊆ R := zs.trans (filter_subset _ _)
  let L := fun y => insert y (nbr c S (B ∩ {i}) w)
  have ll (y) (_ : y ∈ Y) : (L y).card ≤ 6*b := by
    have cap : (nbr c S (B ∩ {i}) w).card ≤ b := by
      by_cases hi : i ∈ B
      · rw [inter_eq_right.mpr (singleton_subset_iff.mpr hi)]
        exact degree_bound H.sym hw (H.small i hi)
      have emp : B ∩ {i} = ∅ := by
        ext x
        simp
        intro hx e
        exact hi (e ▸ hx)
      simp [emp,nbr]
    exact (card_insert_le ..).trans (by omega)
  have yr : Y ⊆ R := fun y hy => mem_erase.mpr ⟨(out y hy).1.symm,ys hy⟩
  obtain ⟨y,hy,z,hz,away,back,ci⟩ := cross_find K i Y Z yr rz L
    (fun z => nbr c R {c w z} z) ll
    (fun z hz => degree_bound K.sym (rz hz) (K.small _ (mem_nbr.mp (zs hz)).2.2))
    large (by change 4*(5*b)+4 < Z.card at room;omega)
  obtain ⟨zr,wz,cw⟩ := mem_nbr.mp (zs hz)
  have wy := (out y hy).2
  have yz : y ≠ z := fun e => away (mem_insert.mpr (.inl e.symm))
  have zw : c z w ≠ i := fun e => away (mem_insert_of_mem
    (mem_nbr.mpr ⟨(mem_erase.mp zr).2,wz,mem_inter.mpr ⟨cw,mem_singleton.mpr ((H.sym _ _).trans e)⟩⟩))
  have diff : c z w ≠ c y z := fun e => back
    (mem_nbr.mpr ⟨yr hy,yz.symm,mem_singleton.mpr ((H.sym z y).trans (e.symm.trans (H.sym z w)))⟩)
  have sy : c y w = i := (H.sym _ _).trans (fixed _ hy)
  let F : Finset C := insert (c y w) ∅
  have e : c y z ∉ F := by simp [F,sy,ci yz]
  have a := (Trail.start c F (yr hy)).step zr (by simp [verts,yz.symm]) e (by simp [links])
  have path : ∃ f, Trail c R F f (m-1) ∧ f 0 = y ∧ f (m-1) = w := by
    by_cases small : m = 3
    · subst m
      exact ⟨_,a.step wr (by rw [verts_snoc];simp [verts,wz,wy])
        (by rw [snoc_last];simp [F,sy,zw]) (by rw [snoc_last,links_snoc];simp [links,diff]),rfl,rfl⟩
    have z0 := free_walk K wr (by simp [F];omega : F.card ≤ h) sub good (j:=m-4) a
      (v:=y) rfl (by rw [verts_snoc];simp [verts,wz,wy]) (by rwa [snoc_last]) (by omega)
    rwa [show 1+(m-4)+2 = m-1 by omega] at z0
  obtain ⟨f,d,f0,fp⟩ := path
  obtain ⟨u,t,u0,ul,_⟩ := short_side H.sym (F:=∅) d f0 fp wy.symm (by simp)
  rw [show m-1+1 = m by omega] at t
  exact ⟨u,t,u0,ul.symm ▸ hy⟩

end Rainbow.Corridor
