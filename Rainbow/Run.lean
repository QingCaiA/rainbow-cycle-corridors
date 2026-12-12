import Rainbow.Circuit
import Rainbow.Roots

open Finset
namespace Rainbow.Corridor
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S T U Y Z : Finset V} {B F : Finset C}
  {h l m p q b A j : ℕ} {v w x y z : V} {f g : ℕ → V}

/-- Starting with a rainbow corner v-y-z, return through the star at v.
Every vertex except y is available, so the second mark can be prescribed. -/
lemma run_home {i : C} (sym : ∀ x y, c x y = c y x)
    (sub : T ⊆ abundant c S h) (av : v ∈ T) (a : Trail c S ∅ f m)
    (st : f 0 = v) (clean : i ∉ links c f m)
    (pos : f m ∈ deep c (nbr c T {i} v) ∅ h j)
    (all : ∀ k, 2 ≤ k → k ≤ m → f k ∈ T)
    (hm : 2 ≤ m) (hp : 2 ≤ p) (lim : p ≤ m+j) (size : m+j+1 ≤ h) :
    Double c S h (m+j+1) p := by
  induction j generalizing f m with
  | zero =>
    have back : c (f m) (f 0) = i := by
      rw [st,sym];exact mem_singleton.mp (mem_nbr.mp pos).2.2
    refine ⟨snoc f m (f 0),⟨?_,?_,a.diff_snoc (by rwa [back]),?_⟩,?_,?_⟩
    · rw [snoc_last,snoc_old _ _ (Nat.zero_le m)]
    · intro x hx y hy e
      simp only [mem_coe,mem_range] at hx hy
      rw [snoc_old _ _ (by omega : x ≤ m),snoc_old _ _ (by omega : y ≤ m)] at e
      exact a.inj (mem_range.mpr hx) (mem_range.mpr hy) e
    · intro k hk
      rw [snoc_old _ _ (by omega : k ≤ m)]
      exact a.sub k (by omega)
    · rw [snoc_old _ _ (Nat.zero_le m),st]; exact (mem_abundant.mp (sub av)).2
    · rw [snoc_old _ _ (by omega : p ≤ m)]
      exact (mem_abundant.mp (sub (all p hp (by omega)))).2
  | succ j ih =>
    change f m ∈ core c (deep c (nbr c T {i} v) ∅ h j) ∅ (2*h) at pos
    obtain ⟨x,hx,out,ok,fr,ne⟩ := step_out (f:=f) (m:=m) pos (by omega) i
    have xt := (mem_nbr.mp (deep_sub _ _ _ _ _ hx)).1
    rw [show m+(j+1)+1 = m+1+j+1 by omega]
    apply ih (a.step (mem_abundant.mp (sub xt)).1 out ok fr)
    · rwa [snoc_old _ _ (Nat.zero_le m)]
    · rw [links_snoc,mem_insert];exact fun e => e.elim ne.symm clean
    · rwa [snoc_last]
    · intro k hk ke
      rcases Nat.lt_or_eq_of_le ke with lt|rfl
      · rw [snoc_old _ _ (by omega : k ≤ m)];exact all k hk (by omega)
      · rwa [snoc_last]
    · omega
    · omega
    · omega

lemma force_corner {i : C} (sym : ∀ x y, c x y = c y x) (sub : T ⊆ abundant c S h)
    (av : v ∈ T) (ys : y ∈ S) (vy : v ≠ y) (ne : c v y ≠ i)
    (pos : z ∈ deep c (nbr c T {i} v) ∅ h (l-3))
    (hl : 3 ≤ l) (lh : l ≤ h) (hp : 2 ≤ p) (pl : p < l) (bad : ¬ Double c S h l p) :
    c y z = c v y ∨ c y z = i := by
  by_contra! no
  obtain ⟨zt,vz,zi⟩ := mem_nbr.mp (deep_sub _ _ _ _ _ pos)
  have yz : y ≠ z := fun e => ne ((congrArg (c v) e).trans (mem_singleton.mp zi))
  obtain ⟨f,a,f0,f2,cols,_⟩ := seed (mem_abundant.mp (sub av)).1 ys vy (F:=∅)
    (by simp) (mem_abundant.mp (sub zt)).1 vz yz (by simp) no.1
  have clean : i ∉ links c f 2 := by rw [cols];simp [ne.symm,no.2.symm]
  have hit := run_home sym sub av a f0 clean (by rwa [f2] : f 2 ∈ deep c (nbr c T {i} v) ∅ h (l-3))
    (fun k hk ke => by rw [show k=2 by omega,f2];exact zt)
    le_rfl hp (by omega) (by omega)
  rw [show 2+(l-3)+1=l by omega] at hit
  exact bad hit

noncomputable def cut (h : ℕ) := (2*h+8)*(10*h*h+8)

lemma cheap (H : Caps c S B b A) (hl : 3 ≤ l) (lh : l ≤ h) (hp : 2 ≤ p)
    (pl : p < l) (bad : ¬ Double c S h l p)
    (sub : T ⊆ abundant c S h) (big : cut h*b < T.card) :
    ∃ v ∈ T, T.card * (nbr c S B v).card ≤ 4*(2*h+8)*A := by
  have no : ¬ RingIn c T ∅ l := by
    rintro ⟨f,cl,iv,ie,m⟩
    have ok (k) (hk : k < l) := mem_abundant.mp (sub (m k hk).1)
    exact bad ⟨f,⟨cl,iv,ie,fun k hk => (ok k hk).1⟩,(ok 0 (by omega)).2,(ok p pl).2⟩
  let d := 2*h+8
  let s := T.card / d
  have ds : d*s ≤ T.card := Nat.mul_div_le _ _
  have sd : (10*h*h+8)*b ≤ s := (Nat.le_div_iff_mul_le (by unfold d;omega : 0 < d)).mpr
    (by unfold cut at big; unfold d;linarith only [big])
  have bs : b ≤ s := (Nat.le_mul_of_pos_left _ (by omega : 0 < 10*h*h+8)).trans sd
  have lim : (2*(l-3)+4)*s+2*0+2*(l-3)+2 < T.card := by
    unfold d at ds
    linarith only [ds, Nat.mul_le_mul_right s (by omega : 2*(l-3)+4 ≤ 2*h),
      sd, Nat.mul_le_mul_left (10*h*h+8) H.pos,
      (show (2*(l-3):ℕ) ≤ 2*h by omega), show h ≤ h*h from Nat.le_mul_of_pos_left _ (by omega)]
  obtain ⟨v,hv,i,_,star⟩ := big_star H.sym no hl Subset.rfl (fun _ _ => by simp [nbr]) lim
  let R := nbr c T {i} v
  let Z := deep c R ∅ h (l-3)
  let N := nbr c S B v
  have ts : T ⊆ S := fun _ hx => (mem_abundant.mp (sub hx)).1
  have rs : R ⊆ S := (filter_subset _ _).trans ts
  have loss : R.card ≤ Z.card+(l-3)*(5*h*b) :=
    deep_loss (H.sub rs Subset.rfl) (by omega) (by simp) _
  change s < R.card at star
  have cap : T.card + 2*d*b ≤ 2*d*Z.card := by
    have step : T.card < (s+1)*d := (Nat.div_lt_iff_lt_mul (by unfold d;omega : 0 < d)).mp
      (show s < s+1 by omega)
    have more : s+1+2*b ≤ 2*Z.card := by
      linarith only [loss,star,sd,Nat.mul_le_mul_right (5*h*b) (by omega : l-3 ≤ h),H.pos]
    linarith only [step,Nat.mul_le_mul_left d more]
  have ni : i ∉ B := by
    intro hi
    have bnd : R.card ≤ b := (card_le_card (filter_subset_filter _ ts)).trans
      (degree_bound H.sym (ts hv) (H.small _ hi))
    omega
  have per (y) (hy : y ∈ N) : Z.card ≤ b + (nbr c S {i} y).card := by
    obtain ⟨ys,vy,dy⟩ := mem_nbr.mp hy
    apply le_trans _ (Nat.add_le_add_right (degree_bound H.sym ys (H.small _ dy)) (nbr c S {i} y).card)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro z hz
    obtain ⟨zt,_,zi⟩ := mem_nbr.mp (deep_sub _ _ _ _ _ hz)
    have ne : c v y ≠ i := fun e => ni (e ▸ dy)
    have yz : y ≠ z := fun e => ne ((congrArg (c v) e).trans (mem_singleton.mp zi))
    exact (force_corner H.sym sub hv ys vy ne hz hl lh hp pl bad).imp
      (fun e => mem_nbr.mpr ⟨ts zt,yz,mem_singleton.mpr e⟩)
      (fun e => mem_nbr.mpr ⟨ts zt,yz,mem_singleton.mpr e⟩) |>.elim
        (mem_union_left _) (mem_union_right _)
  have cnt := sum_le_sum per
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at cnt
  have cost : (∑ y ∈ N, (nbr c S {i} y).card) ≤ 2*A := by
    apply le_trans (sum_le_sum_of_subset (show N ⊆ S from filter_subset _ _))
    rw [← mass_rows]
    exact H.all i
  refine ⟨v,hv,?_⟩
  change T.card*N.card ≤ 4*d*A
  linarith only [Nat.mul_le_mul_left (2*d) cnt,Nat.mul_le_mul_left (2*d) cost,
    Nat.mul_le_mul_right N.card cap]

end Rainbow.Corridor
