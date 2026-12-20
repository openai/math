module

public import OAI.NumberTheory.ShaFiniteness.Activation.Night
public import OAI.NumberTheory.ShaFiniteness.Gauge.Basic
import OAI.NumberTheory.ShaFiniteness.Activation.BlockCRT

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Square (Stamp)
open Stage Obj

variable {D : Script} {W : WC D.wt} [W.Sound] {s : Stamp}

namespace Board.Eye

/-- Local left inverse built from row identities. -/
theorem left_inverse {P : Board D W s} (e : P.Eye)
    {ι : Type*} (I : Finset ι)
    {A : D.Bop} (a : e.Valid A)
    {R : ι → D.Bop} (r : ∀ i, e.Valid (R i))
    {L K : (P.loc e.v).Lat} (hR : ∀ i ∈ I, (P.hot e.v (R i)).Sends L K)
    (hK : ∀ {T : D.Bop}, e.Valid T → T.BlockConst e.v.2 → (P.hot e.v T).Sends K K)
    {C : ι → D.Bop} (c : ∀ i, (C i).Local e.v.2 ∧ (C i).BlockConst e.v.2)
    (s : ∀ i, (C i).Safe e.safe)
    (h : (∑ i ∈ I, C i * R i) * A = 1) :
    ∃ f : e.bar ⟶ₒ e.bar, f * e.see A = 1 ∧ f.map (e.film L) ≤ e.film K := by
  choose B b d k using fun i => (c i).1.approx (s i) e.precision_nn
  let T := ∑ i ∈ I, B i * R i
  have bi (i) := (b i).mul (r i)
  have t : e.Valid T := .sum _ fun i _ => bi i
  refine ⟨e.see T, ?_, ?_⟩
  · rw [← e.see_mul t a, ← e.see_one]
    symm
    apply e.see_congr .one (t.mul a)
    rw [← h, ← sub_mul]
    apply Script.Bop.DivAt.mul_right _ a.integral
    unfold T
    rw [← Finset.sum_sub_distrib]
    refine .sum _ fun i _ => ?_
    rw [← sub_mul]
    exact (d i).mul_right (r i).integral
  · unfold T
    rw [e.see_sum _ (fun i _ => bi i)]
    refine Hom.sum_map_le fun i hi => ?_
    rw [e.see_mul (b i) (r i), Hom.mul_map]
    exact ((e.see _).map_mono (e.map_film_le (r i) (hR i hi))).trans
      (e.map_film_le (b i) (hK (b i) (k i (c i).2)))

end Board.Eye


namespace Plate

variable (P : Plate D W s) (v : FinPlace D.K)

abbrev gainAt (L : (P.loc v).Lat) (X : P.obj.Cut) := (P.red v X).idx (P.enf v) L

theorem gainAt_can_le (full : P.Full) (hr : 0 ≤ s.ram D v.1) (X) :
    P.gainAt v (P.base v) X ≤ s.ram D v.1 * len X :=
  (P.night v full hr).gain_le (P.ram v) (P.le_enf v) X

/-- Compare output gain on `V` to input gain on the gauged `U`. The error
is at most ramification depth times mismatch with the comparison output,
here given by gauged `Z`. Only that `X` maps `Z` into `U` is required.
The last argument `h` is precisely the row identity supplied by the
gauge bridge in the matrix certificate. -/
theorem gainAt_inertia (full : P.Full) (hr : 0 ≤ s.ram D v.1)
    {L : (P.loc v).Lat} (hl : (P.enf v).down (s.ram D v.1) ≤ L)
    (hm : L ≤ P.base v)
    {g : Gauge D} (ok : g.OK)
    (I : Finset ℕ)
    (hL : ∀ r ∈ I, (P.hot v (g.extra r)).Sends L (P.base v))
    {X : D.Bop} (x : X.Rat) (y : X.IntegralAt v.2)
    {U Z : P.obj.Cut} (hXZ : (P.act X).map Z ≤ U)
    (V : P.obj.Cut)
    {C : ℕ → D.Bop} (c : ∀ r, (C r).Local v.2 ∧ (C r).BlockConst v.2)
    (h : (∑ r ∈ I, C r * g.G r) * X = g.G 0) :
    P.gainAt v (P.base v) V - P.gainAt v L ((P.act (g.G 0)).map U) ≤
      s.ram D v.1 * gap V ((P.act (g.G 0)).map Z) := by
  let e := P.night v full hr
  have x' : e.Valid X := ⟨x,y,Script.Bop.safe_top _⟩
  have g' : e.Valid (g.G 0) := (ok.Ggood 0).valid (Script.Bop.safe_top _) _
  have b' : e.Valid g.B := ok.Bgood.valid (Script.Bop.safe_top _) _
  let A := g.G 0 * X * g.B
  have a : e.Valid A := (g'.mul x').mul b'
  have r i : e.Valid (g.extra i) := (ok.extraGood i).valid (Script.Bop.safe_top _) _
  have hid : (∑ i ∈ I, C i * g.extra i) * A = 1 := by
    simp only [Gauge.extra, A, ← mul_assoc, ← Finset.sum_mul]
    rw [mul_assoc _ g.B, ok.BG, mul_one, h, ok.GB]
  obtain ⟨f,hf,k⟩ := e.left_inverse I a r hL
    (fun a => full.base_maps a.rat v a.integral) c (fun _ => Script.Bop.safe_top _) hid
  refine e.gain_transfer a hl hm (P.le_enf v) hf k ?_ V
  rw [← Hom.mul_map, ← P.act_mul a.rat g'.rat]
  unfold A
  rw [mul_assoc, ok.BG, mul_one, P.act_mul g'.rat x, Hom.mul_map]
  exact (P.act _).map_mono hXZ

end Plate
end OAI.NumberTheory.ShaFiniteness
