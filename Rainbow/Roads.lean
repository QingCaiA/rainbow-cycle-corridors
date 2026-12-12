import Rainbow.Circuit
import Rainbow.Embed
import Rainbow.FreeBridge

open Finset
namespace Rainbow.Corridor
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S T U Y Z : Finset V} {B F : Finset C}
  {h l m p q b A j : ℕ} {v w x y z : V} {f g : ℕ → V}

/-- The edge yv plus any longer return. -/
lemma short_side (sym : ∀ a b, c a b = c b a) (a : Trail c S (insert (c y v) F) f p)
    (f0 : f 0 = y) (fp : f p = v) (ne : y ≠ v) (free : c y v ∉ F) :
    ∃ u, Circuit c S u (p+1) ∧ u 0 = v ∧ u p = y ∧
      ∀ i < p+1, c (u i) (u (i+1)) ∉ F := by
  have vy : y ∈ S := f0 ▸ a.sub 0 (by omega)
  have vv : v ∈ S := fp ▸ a.sub p le_rfl
  have t : Trail c S F f p :=
    ⟨a.inj,a.diff,a.sub,fun i hi e => a.ok i hi (mem_insert_of_mem e)⟩
  have ok : c y v ∉ links c f p ∪ F := by
    rw [mem_union,not_or]
    refine ⟨?_,free⟩
    intro e
    obtain ⟨i,hi,eq⟩ := mem_image.mp e
    exact a.ok i (mem_range.mp hi) (mem_insert.mpr (.inl eq))
  have d := (Trail.start c (links c f p ∪ F) vy).step vv (by simp [verts,ne.symm])
    ok (by simp [links])
  exact splice sym (by decide : 0 < 1) t f0 fp d rfl rfl Subset.rfl (by intros;omega)

lemma Roads.circuit (r : Roads c S h y v) (sym : ∀ a b, c a b = c b a)
    (ne : y ≠ v) (hp : 2 ≤ p) (hq : 1 ≤ q) (size : p+q ≤ h)
    (nu : U.card + p + 1 ≤ h) (nf : F.card + p + 1 ≤ h)
    (yu : y ∉ U) (vu : v ∉ U) (direct : q = 1 → c y v ∉ F) :
    ∃ u, Circuit c (S \ U) u (p+q) ∧ u 0 = v ∧ u p = y ∧
      ∀ i < p+q, c (u i) (u (i+1)) ∉ F := by
  rcases hq.eq_or_lt with eq|big
  · subst q
    obtain ⟨f,a,f0,fp⟩ := r p hp (by omega) U (insert (c y v) F) (by omega)
      ((card_insert_le ..).trans (by omega)) yu vu
    exact short_side sym a f0 fp ne (direct rfl)
  obtain ⟨f,a,f0,fp⟩ := r p hp (by omega) U F (by omega) (by omega) yu vu
  let D := U ∪ ((verts f p).erase y).erase v
  have nd : D.card ≤ h := (card_union_le ..).trans (Nat.add_le_add_left
    ((card_le_card (erase_subset ..)).trans ((card_le_card (erase_subset ..)).trans
    (verts_le ..))) _ |>.trans (by omega))
  have fc : (links c f p ∪ F).card ≤ h :=
    (card_union_le ..).trans (by have := links_le c f p;omega)
  obtain ⟨g,d,g0,gq⟩ := r q big (by omega) D _ nd fc (by simp [D,yu]) (by simp [D,vu])
  refine splice sym (by omega) a f0 fp d g0 gq (sdiff_subset_sdiff Subset.rfl (subset_union_left ..)) ?_
  intro i hi ip e
  have unique (k : ℕ) (hk : k ≤ q) (nk : i ≠ k) : g i ≠ g k :=
    fun eq => nk (d.inj (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) eq)
  exact (mem_sdiff.mp (d.sub _ hi.le)).2 (mem_union_right _ (mem_erase.mpr
    ⟨by rw [← gq];exact unique q le_rfl (by omega),mem_erase.mpr
      ⟨by rw [← g0];exact unique 0 (by omega) (by omega),e⟩⟩))

lemma Roads.double (r : Roads c S h y v) (sym : ∀ a b, c a b = c b a)
    (ne : y ≠ v) (hp : 2 ≤ p) (hq : 1 ≤ q) (size : p+q ≤ h)
    (rv : RootSupply c S v h) (ry : RootSupply c S y h) :
    Double c S h (p+q) p := by
  obtain ⟨f,t,a,d,_⟩ := r.circuit sym ne hp hq size (U:=∅) (F:=∅)
    (by simp;omega) (by simp;omega) (by simp) (by simp) (by simp)
  rw [sdiff_empty] at t
  exact ⟨f,t,by rwa [a],by rwa [d]⟩

/-- All but O_h(b) neighbours are flexible. We peel inside the successful
two-step endpoints, keeping enough choices for both types of exclusions. -/
noncomputable def toll (h : ℕ) := 1 + 2*(2*h+2*h+1) + 4*h + h*(5*(2*h))

lemma many_roads (H : Caps c S B b A) (hh : 3 ≤ h) (hv : v ∈ S) :
    ∃ Y ⊆ nbr c S B v, (nbr c S B v).card ≤ Y.card + toll h*b ∧
      ∀ y ∈ Y, Roads c S h y v := by
  classical
  let N := nbr c S B v
  let T := N.filter (FinishAt c N v (2*h))
  have sub : T ⊆ N := filter_subset _ _
  have small : (N \ T).card ≤ 1+2*(2*h+2*h*b+b)+2*(2*h)*b :=
    bridge_bad H hv sdiff_subset fun _ hy a =>
      (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,a⟩)
  have ts : T ⊆ S := sub.trans (filter_subset _ _)
  have loss := deep_loss (H.sub ts Subset.rfl) (by omega : 3 ≤ 2*h) (F:=∅) (by simp) h
  refine ⟨layer c (2*h) T h,(layer_sub ..).trans sub,?_,?_⟩
  · change N.card ≤ (deep c T ∅ (2*h) h).card + toll h*b
    unfold toll
    linarith only [small,loss,card_sdiff_add_card_eq_card sub,H.pos,Nat.mul_le_mul_left h H.pos]
  intro y hy l hl lh U F hu hf yu vu
  have go (j : ℕ) (hj : j ≤ h) {m : ℕ} {f : ℕ → V} (s : m+j+2 ≤ h)
      (d : Trail c (S \ U) F f m) (st : f 0 = y) (out : v ∉ verts f m)
      (last : f m ∈ layer c (2*h) T j) :
      ∃ g, Trail c (S \ U) F g (m+j+2) ∧ g 0 = y ∧ g (m+j+2) = v := by
    induction j generalizing m f with
    | zero =>
      obtain ⟨x,hx,away,ex,ev,diff⟩ := (mem_filter.mp (show f m ∈ T from last)).2
        (verts f m ∪ U) (links c f m ∪ F)
        ((card_union_le ..).trans (by have := verts_le f m;omega))
        ((card_union_le ..).trans (by have := links_le c f m;omega))
      simp only [mem_union,not_or] at away ex ev
      obtain ⟨xs,vx,_⟩ := mem_nbr.mp hx
      have path := d.step (mem_sdiff.mpr ⟨xs,away.2⟩) away.1 ex.2 ex.1
      have no : v ∉ verts (snoc f m x) (m+1) := by rw [verts_snoc];simp [vx,out]
      have fresh : c (snoc f m x (m+1)) v ∉ links c (snoc f m x) (m+1) := by
        rw [snoc_last,H.sym x v,links_snoc];simp [ev.1,diff.symm]
      refine ⟨_,path.step (mem_sdiff.mpr ⟨hv,vu⟩) no (by rw [snoc_last,H.sym]; exact ev.2)
        fresh,?_,snoc_last ..⟩
      rwa [snoc_old _ _ (Nat.zero_le _),snoc_old _ _ (Nat.zero_le _)]
    | succ j ih =>
      obtain ⟨x,hx,away,ex⟩ := layer_next last (verts f m ∪ U) (links c f m ∪ F)
        ((card_union_le ..).trans (by have := verts_le f m;omega))
        ((card_union_le ..).trans (by have := links_le c f m;omega))
      simp only [mem_union,not_or] at away ex
      obtain ⟨xs,vx,_⟩ := mem_nbr.mp (sub (layer_sub _ _ _ _ hx))
      rw [show m+(j+1)+2 = m+1+j+2 by omega]
      apply ih (by omega) (by omega) (d.step (mem_sdiff.mpr ⟨xs,away.2⟩) away.1 ex.2 ex.1)
      · rwa [snoc_old _ _ (Nat.zero_le _)]
      · rw [verts_snoc];simp [vx,out]
      · rwa [snoc_last]
  have yt := layer_sub _ _ _ _ hy
  have vy := (mem_nbr.mp (sub yt)).2.1
  have ok := go (l-2) (by omega) (by omega : 0+(l-2)+2 ≤ h)
    (Trail.start c F (mem_sdiff.mpr ⟨ts yt,yu⟩)) rfl (by simp [verts,vy])
    (layer_nested _ _ _ (by omega : l-2 ≤ h) hy)
  rwa [show 0+(l-2)+2 = l by omega] at ok

end Rainbow.Corridor
