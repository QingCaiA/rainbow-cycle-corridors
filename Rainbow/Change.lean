import Rainbow.Rims
import Rainbow.Vectors
import Rainbow.Results

open Finset
namespace Rainbow.Corridor
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S T U Y Z : Finset V} {B F : Finset C}
  {h l m p q b A j : ℕ} {v w x y z : V} {f g : ℕ → V}

variable {W : Type*} [DecidableEq W] {a r : ℕ → W} {X R : Finset W}
  {D E : Finset (W × W)} {G : W → W → Prop}

open Filter
def Large (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    IsLeast {n | Graph.Universal X G k n} N ∧
    scale k / D < N ∧ (N:ℝ) ≤ 801*scale k

lemma Family.upper (family : Family l p m X G) :
    ∀ᶠ k : ℕ in atTop, Graph.Universal X G k ⌈800 * scale k⌉₊ := by
  obtain ⟨a,R,D,E,s,r,t,cov⟩ := family
  have bl := r.general s
  obtain ⟨bound,ends,ori⟩ := s.initial
  obtain ⟨few,loc⟩ := bl.info bound ends
  have orient := t.orient few loc (bl.oriented bound ends ori)
  have cy : Cyclic X E := ⟨l,s.hl,a,s.cl,s.inj,fun i hi =>
    ⟨t.mono.1 (bl.mono.1 (mem_image_of_mem a (mem_range.mpr hi))),
     t.mono.2 (bl.mono.2 (mem_image_of_mem _ (mem_range.mpr hi)))⟩⟩
  filter_upwards [cyclic_upper cy] with k hk
  exact (Graph.universal_iff cov orient ..).mpr hk

lemma Family.place (family : Family l p m X G) (sc : ∀ x y, c x y = c y x)
    (size : 2*X.card ≤ h) (joint : Joint c (layer c h S h) h l p m) :
    Graph.Copy c X G := by
  obtain ⟨a,R,D,E,s,r,t,cov⟩ := family
  have bl := r.general s
  obtain ⟨bound,ends,ori⟩ := s.initial
  obtain ⟨few,loc⟩ := bl.info bound ends
  have orient := t.orient few loc (bl.oriented bound ends ori)
  obtain ⟨f,_,inside,vf,ef⟩ := r.place s joint ((Nat.mul_le_mul_left _ (card_le_card t.mono.1)).trans size)
  have ne : (layer c h S h).Nonempty := ⟨_,inside _ (bl.mono.1 s.mem.1)⟩
  obtain ⟨g,_,vg,eg⟩ := fringe_layers t few loc ⟨f,inside,vf,ef⟩ ne 0 (by omega)
  exact (Graph.copy_iff cov orient sc).mpr ⟨g,vg,eg⟩

/-- Arbitrary labels and spacing. Any number of petals may be added at
the first mark. The condition refers to the middle and the single terminal. -/
theorem family_order (family : Family l p m X G) (long : 4 ≤ l ∨ 4 ≤ m) : Large X G := by
  classical
  let h := 2*X.card+3
  obtain ⟨D,hd,low⟩ := vector h (by unfold h;omega)
  refine ⟨D,hd,?_⟩
  filter_upwards [family.upper,low,scale_large.eventually (eventually_ge_atTop 1)]
    with k hu hl hs
  have hex : ∃ n, Graph.Universal X G k n := ⟨_,hu⟩
  refine ⟨Nat.find hex,Nat.isLeast_find hex,?_,?_⟩
  · apply (Nat.floor_lt (by positivity : 0 ≤ scale k/D)).mp
    by_contra! rev
    obtain ⟨w,ws,_,hit⟩ := hl
    obtain ⟨c,sc,mc,free⟩ := Nat.find_spec hex _ rev w ws
    apply free
    apply family.place sc (by unfold h;omega : 2*X.card ≤ h)
    obtain ⟨a,R,D',E,s,r,t,_⟩ := family
    have le := card_le_card t.mono.1
    have size := r.size s
    have pl := s.pl
    have ok := hit c ⟨sc,mc⟩ p (l-p) m s.hp (by omega) s.hm (by unfold h;omega) (by omega)
    rwa [show p+(l-p)=l by omega] at ok
  · have hn : (Nat.find hex : ℝ) ≤ ↑⌈800 * scale k⌉₊ := Nat.cast_le.mpr (Nat.find_min' hex hu)
    have b := Nat.ceil_lt_add_one (by positivity : 0 ≤ 800 * scale k)
    linarith only [hn,b,hs]

open ChainRate
omit [DecidableEq W] in
theorem gap {W' : Type*} {Y : Finset W'} {J : W' → W' → Prop}
    (a : Large X G) (b : Order Y J) (M : ℝ) (hm : 0 ≤ M) :
    ∀ᶠ k : ℕ in atTop, ∃ N P : ℕ,
      IsLeast {n | Graph.Universal X G k n} N ∧
      IsLeast {n | Graph.Universal Y J k n} P ∧ M*P < (N:ℝ) := by
  obtain ⟨D,hd,up⟩ := a
  obtain ⟨_,_,lo⟩ := b
  have logs : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [regular,up,lo,logs.eventually (eventually_ge_atTop ((M*131*D)^2))]
    with k h ua ub log
  obtain ⟨N,i,n,_⟩ := ua
  obtain ⟨P,j,_,z⟩ := ub
  refine ⟨N,P,i,j,lt_of_le_of_lt ((mul_le_mul_of_nonneg_left z hm).trans ?_) n⟩
  rw [le_div_iff₀ (by positivity : (0:ℝ) < D)]
  have lpos : 0 < Real.log k := by linarith only [h.lower]
  have eq : scale k ^ 2 = rate k ^ 2 * unit k := by
    rw [scale,Real.sq_sqrt (by positivity),div_eq_iff lpos.ne',rate]
    linarith only [congrArg (fun x => (k:ℝ)^2*x) h.eq]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (show 0 ≤ scale k from Real.sqrt_nonneg _)
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_left (log.trans h.upper) (sq_nonneg (rate k))]

end Rainbow.Corridor
