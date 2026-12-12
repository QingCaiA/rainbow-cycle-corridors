import Rainbow.Block
import Rainbow.Stem
import Rainbow.Results

open Finset
namespace Rainbow.Corridor
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S T U Y Z : Finset V} {B F : Finset C}
  {h l m p q b A j : ℕ} {v w x y z : V} {f g : ℕ → V}

variable {W : Type*} [DecidableEq W] {a r : ℕ → W} {X R : Finset W}
  {D E : Finset (W × W)} {G : W → W → Prop}

open Filter ChainRate
/-- Exactly two edges in the stem. At each end use any fixed bouquet,
then add arbitrary trees. The lower bound needs no triangle. -/
def Bridge (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ a R D E, Set.InjOn a ↑(range 3) ∧ EndBouquets 2 a R D ∧
    ForestOver R D X E ∧ Graph.Covers G X E

lemma Bridge.place (d : Bridge X G) (sc : ∀ x y, c x y = c y x)
    (size : 2*X.card ≤ h) (z : Span c (layer c h S h) h) : Graph.Copy c X G := by
  obtain ⟨a,R,D,E,ai,bouq,t,cov⟩ := d
  obtain ⟨path,walk,left,right⟩ := z
  have len := card_le_card t.mono.1
  obtain ⟨few,loc⟩ := bouq.info ai
  have orient := t.orient few loc (bouq.oriented ai)
  have here := stem_place (h:=h) ai bouq (by omega) walk (by
    rintro j _ (rfl|rfl) <;> assumption)
  obtain ⟨g,_,vg,eg⟩ := fringe_layers t few loc here ⟨_,walk.sub 0 (by decide)⟩ 0 (by omega)
  exact (Graph.copy_iff cov orient sc).mpr ⟨g,vg,eg⟩

/-- Universal obstruction, without assuming the target is a cactus. -/
theorem screen_upper {k : ℕ} (hk : Regular k) (bad : ¬ Screen X G) :
    ∃ N : ℕ, Least X G k N ∧ (N:ℝ) ≤ 131*rate k := by
  apply least_upper hk
  intro n hn e he
  obtain ⟨c,m,t⟩ := uniform hk ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) e he
  exact ⟨c,m.1,m.2,fun cp => bad (t W X G cp)⟩

theorem bridge_lower (d : Bridge X G) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
      let n := ⌊rate k/L⌋₊
      ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
        (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
        ∀ c : Fin n → Fin n → Fin k, Matches w c → Graph.Copy c X G := by
  obtain ⟨L,pos,event⟩ := together (2*X.card+3) (by omega)
  refine ⟨L,pos,?_⟩
  filter_upwards [event] with k hk
  obtain ⟨w,total,ex,hit⟩ := hk
  exact ⟨w,total,ex,fun c mc => d.place mc.1 (by omega) (hit c mc).2⟩

theorem bridge_order (d : Bridge X G) (bad : ¬ Screen X G) : Order X G := by
  obtain ⟨L,pos,event⟩ := bridge_lower d
  refine ⟨L,pos,?_⟩
  filter_upwards [regular,event] with k hk witness
  obtain ⟨N,least,up⟩ := screen_upper hk bad
  refine ⟨N,least,?_,up⟩
  have hr : 0 < rate k := by linarith only [hk.one]
  apply (Nat.floor_lt (by positivity : 0 ≤ rate k/L)).mp
  by_contra! lo
  obtain ⟨w,ws,_,hit⟩ := witness
  obtain ⟨c,sc,m,free⟩ := least.1 _ lo w ws
  exact free (hit c ⟨sc,m⟩)

theorem two_hubs (d : Bridge X G) (b : Barrier X G) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Graph.Universal X G k n} N ∧
      ((k:ℝ)^4 / Real.log k)^((1:ℝ)/3) / L < N ∧
      (N:ℝ) ≤ 131*((k:ℝ)^4 / Real.log k)^((1:ℝ)/3) := by
  obtain ⟨L,pos,event⟩ := bridge_order d (obstruct b)
  refine ⟨L,pos,?_⟩
  filter_upwards [regular,event] with k hk z
  rwa [← formula hk]

end Rainbow.Corridor
