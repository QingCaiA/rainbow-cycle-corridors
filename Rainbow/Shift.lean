import Rainbow.Escape

open Finset
namespace Rainbow.Corridor
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S T U Y Z : Finset V} {B F : Finset C}
  {h l m p q b A j : ℕ} {v w x y z : V} {f g : ℕ → V}

lemma after_delete (H : Caps c S B b A) (nv : width h*b < (nbr c S B v).card)
    (nu : U.card ≤ h) : freeRate h*b < (nbr c (S \ U) B v).card := by
  have sub : nbr c S B v ⊆ nbr c (S \ U) B v ∪ U := by
    intro x hx
    obtain ⟨xs,vx,e⟩ := mem_nbr.mp hx
    by_cases u : x ∈ U
    · exact mem_union_right _ u
    exact mem_union_left _ (mem_nbr.mpr ⟨mem_sdiff.mpr ⟨xs,u⟩,vx,e⟩)
  have t : freeRate h + h ≤ width h := by unfold width;omega
  linarith only [(card_le_card sub).trans (card_union_le ..),nv,nu,Nat.mul_le_mul_right b t,
    Nat.mul_le_mul_left h H.pos]

/-- Only length two can fail between rich roots. Any failure supplies
bounded exceptional sets, shared by every candidate for the moved junction. -/
lemma blocked (H : Caps c S B b A) (hv : v ∈ S) (hw : w ∈ S) (vw : v ≠ w)
    (dv : width h*b < (nbr c S B v).card) (dw : width h*b < (nbr c S B w).card)
    (bad : ¬ Roads c S h v w) :
    ∃ (U : Finset V) (F : Finset C), U.card ≤ h ∧ F.card ≤ h ∧
      ∀ y ∈ nbr c S B v, y ∉ U → w ≠ y → c v y ∉ F → c w y ∉ F → c w y = c v y := by
  unfold Roads at bad
  push_neg at bad
  obtain ⟨l,hl,lh,U,F,hu,hf,vu,wu,no⟩ := bad
  have a := mem_sdiff.mpr ⟨hv,vu⟩
  have d := mem_sdiff.mpr ⟨hw,wu⟩
  rcases hl.eq_or_lt with rfl|big
  · refine ⟨U,F,hu,hf,?_⟩
    intro y hy yu wy ev ew
    obtain ⟨ys,vy,_⟩ := mem_nbr.mp hy
    by_contra ne
    obtain ⟨f,p,f0,f2,_⟩ := seed a (mem_sdiff.mpr ⟨ys,yu⟩) vy ev d vw wy.symm
      (by rwa [H.sym y w]) (by rwa [H.sym y w])
    exact no f p f0 f2
  obtain ⟨f,p,f0,fl⟩ := free_bridge (H.sub sdiff_subset Subset.rfl) (by omega) a d vw
    (after_delete H dv hu) (after_delete H dw hu) l big lh F hf
  exact (no f p f0 fl).elim

/-- Move a junction to a flexible neighbour of v. Its other cycle can
have any prescribed length, and avoids v. -/
theorem shift (H : Caps c S B b A) (hv : v ∈ S) (hw : w ∈ S) (vw : v ≠ w)
    (dv : width h*b < (nbr c S B v).card) (dw : width h*b < (nbr c S B w).card)
    (bad : ¬ Roads c S h v w) (hm : 3 ≤ m) (mh : m+1 ≤ h) :
    ∃ u, Circuit c (S.erase v) u m ∧ u 0 = w ∧ Roads c S h (u (m-1)) v := by
  classical
  obtain ⟨U,F,hu,hf,block⟩ := blocked H hv hw vw dv dw bad
  obtain ⟨Y,ys,ny,fy⟩ := many_roads H (by omega : 3 ≤ h) hv
  obtain ⟨Z,zs,nz,fz⟩ := many_roads H (by omega : 3 ≤ h) hw
  by_cases common : ∃ y ∈ Y, y ∈ Z
  · obtain ⟨y,hy,hz⟩ := common
    have vy := (mem_nbr.mp (ys hy)).2.1
    have wy := (mem_nbr.mp (zs hz)).2.1
    obtain ⟨u,t,a,d,_⟩ := (fz y hz).circuit H.sym wy.symm
      (by omega : 2 ≤ m-1) le_rfl (by omega : m-1+1 ≤ h)
      (U:={v}) (F:=∅) (by simp;omega) (by simp;omega)
      (by simp [vy.symm]) (by simp [vw.symm]) (by simp)
    rw [show m-1+1 = m by omega] at t
    exact ⟨u,t.mono (fun x hx => mem_erase.mpr
      ⟨fun e => (mem_sdiff.mp hx).2 (mem_singleton.mpr e),(mem_sdiff.mp hx).1⟩),
      a,by rw [d]; exact fy _ hy⟩
  let L := fun i => Y.filter fun y => c v y = i
  let R := fun i => Y.filter fun y => w ≠ y ∧ c w y = i
  have left (i) (_ : i ∈ F) : (L i).card ≤ b := by
    by_cases t : (L i).Nonempty
    · obtain ⟨y,hy⟩ := t
      obtain ⟨a,e⟩ := mem_filter.mp hy
      have ib : i ∈ B := e ▸ (mem_nbr.mp (ys a)).2.2
      apply le_trans _ (degree_bound H.sym hv (H.small _ ib))
      apply card_le_card
      intro z hz
      obtain ⟨k,j⟩ := mem_filter.mp hz
      obtain ⟨s,r,_⟩ := mem_nbr.mp (ys k)
      exact mem_nbr.mpr ⟨s,r,mem_singleton.mpr j⟩
    simp [not_nonempty_iff_eq_empty.mp t]
  by_cases heavy : ∃ i ∈ F, 8*b < (R i).card
  · obtain ⟨i,_,big⟩ := heavy
    have sub : R i ⊆ Y := filter_subset _ _
    obtain ⟨u,t,a,d⟩ := escape H hw vw dw big ((sub.trans ys).trans (filter_subset _ _))
      (fun y hy => ⟨(mem_nbr.mp (ys (sub hy))).2.1,(mem_filter.mp hy).2.1⟩)
      i (fun _ hy => (mem_filter.mp hy).2.2) hm (by omega)
    exact ⟨u,t,a,fy _ (sub d)⟩
  push_neg at heavy
  let P := nbr c S B w \ Z
  have few : P.card ≤ toll h*b := by
    have := card_sdiff_add_card_eq_card zs
    unfold P;omega
  have cover : Y ⊆ insert w U ∪ F.biUnion L ∪ F.biUnion R ∪ P := by
    intro y hy
    by_cases e : y ∈ insert w U
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ e))
    simp only [mem_insert,not_or] at e
    by_cases f : c v y ∈ F
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_biUnion.mpr ⟨_,f,mem_filter.mpr ⟨hy,rfl⟩⟩)))
    by_cases g : c w y ∈ F
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨_,g,mem_filter.mpr ⟨hy,(Ne.symm e.1),rfl⟩⟩))
    obtain ⟨s,_,col⟩ := mem_nbr.mp (ys hy)
    exact mem_union_right _ (mem_sdiff.mpr
      ⟨mem_nbr.mpr ⟨s,(Ne.symm e.1),by rwa [block y (ys hy) e.2 (Ne.symm e.1) f g]⟩,
       fun hz => common ⟨y,hy,hz⟩⟩)
  have cnt := (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add
    ((card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add (card_insert_le ..)
        (card_biUnion_le_card_mul F L b left))) (card_biUnion_le_card_mul F R (8*b) heavy))) few))
  have z : 2*toll h+10*h+1 ≤ width h := by unfold width;omega
  exfalso
  linarith only [dv,ny,cnt,hu,Nat.mul_le_mul_right b hf,
    Nat.mul_le_mul_left h H.pos,H.pos,Nat.mul_le_mul_right b z]

end Rainbow.Corridor
