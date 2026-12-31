module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Canvas
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WeightAtlas

/-! Weighted descent certificates.

In the raw square
```
X -- f --> O
|          |
v          v
Y -- g --> atlas
```
use the cover V of Y induced by the weight atlas. The atlas sections
lift to maps V → X. A cycle on X yields an averaged cycle on Y when
after passage to V they match. To work in ECy we project the atlas
weights to ℚ.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading.WeightAtlas
open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {D : Setting R}
  {r : Reading D O} {ν : D.Trace} {X Y : Space R.k}

structure Wheel (M : r.WeightAtlas ν)
    (f : X ⟶ O.sp) (g : Y ⟶ S.atlas O.level) (a : X ⟶ Y) where
  base : IsPullback f a O.spBase g
  V : Space R.k
  l : V ⟶ M.U
  u : V ⟶ Y
  low : IsPullback l u M.q g
  t : M.ι → (V ⟶ X)
  high (i) : IsPullback l (t i) (M.σ i) f
  over (i) : t i ≫ a = u
  etale (i) : MiniEtale (t i)

variable [ChowBM R.k] [ChartChow R.k]

def Gauges (M : r.WeightAtlas ν) (L : ℝ →ₗ[ℚ] ℚ)
    (f : X ⟶ O.sp) (g : Y ⟶ S.atlas O.level) (a : X ⟶ Y)
    {n} (z : ECy X n) (w : ECy Y n) : Prop :=
  ∃ h : M.Wheel f g a, ECy.pull h.u w = ∑ i, L (M.w i) • ECy.pull (h.t i) z

structure Dispersion (M : r.WeightAtlas ν) where
  I : Type
  [fin : Fintype I]
  c : I → ℝ
  l : I → (ℝ →ₗ[ℚ] ℚ)
  val (i) : M.w i = ∑ j, c j * (l j (M.w i) : ℝ)

attribute [instance] Dispersion.fin

variable [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)]
  [NeZero O.level] [ChartDimAPI R.k] [S.Canvas] [S.BedAPI] [RiseAPI R]

lemma Gauges.atlas {M : r.WeightAtlas ν} {L : ℝ →ₗ[ℚ] ℚ}
    {f : X ⟶ O.sp} {g : Y ⟶ S.atlas O.level} {a : X ⟶ Y}
    (ho : O.Valid)
    (hx : Cup.Thin O.spAct.gd (S.overhead O.level) f)
    (hy : Cup.Thin (S.gd O.level) (S.overhead O.level) g)
    {z : ECy X (S.overhead O.level)} {w : ECy Y (S.overhead O.level)}
    (h : M.Gauges L f g a z w) (x : M.U (baseAlg R.k)) :
    S.gather g g w (M.q.app x) =
      ∑ i, L (M.w i) * S.gather (f ≫ O.spBase) f z ((M.σ i).app x) := by
  obtain ⟨h,e⟩ := h
  have wx := (Shape.Stand.screen ho hx).whir
  have wy := (Shape.Stand.raw hy).whir
  have hv := M.chart.charted.pullback hy.charted (S.bed _).charted h.low
  have me := MiniEtale.of_etale (ChartedAPI.etale_base M.chart.etale h.low)
  have wv := wy.mini hv me
  have fin := wy.fin.base h.low.flip
  rw [← wy.gather_base h.low.flip hv me,e, ← wv.collected_apply fin,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,wv.collected_apply fin,
      ← wx.gather_base (h.high i).flip hv (h.etale i),h.base.w, ← Category.assoc,h.over,
      smul_eq_mul]

lemma Dispersion.sample {M : r.WeightAtlas ν} (d : M.Dispersion)
    {f : X ⟶ O.sp} {g : Y ⟶ S.atlas O.level} {a : X ⟶ Y}
    (ho : O.Valid)
    (hx : Cup.Thin O.spAct.gd (S.overhead O.level) f)
    (hy : Cup.Thin (S.gd O.level) (S.overhead O.level) g)
    {z : ECy X (S.overhead O.level)} {w : d.I → ECy Y (S.overhead O.level)}
    (h : ∀ j, M.Gauges (d.l j) f g a z (w j)) (b : Badge S (baseAlg R.k)) :
    ν (r.wingSample b f z) =
      ∑ j, d.c j * (S.gather g g (w j) (b.low O.level) : ℝ) := by
  obtain ⟨x,e⟩ := M.chart.charted.exists_ratPt_lift (S.bed _).charted
    (M.surj (ratPt (b.low O.level)))
  refine (M.formula x b.inspector e.symm
    (fun y => (S.gather (f ≫ O.spBase) f z y : ℝ))).trans ?_
  conv_rhs =>
    rw [← e]
    enter [2,j]
    rw [(h j).atlas ho hx hy, Rat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [d.val,Finset.sum_mul]
  simp only [Rat.cast_mul, mul_assoc]

lemma Dispersion.price {M : r.WeightAtlas ν} (d : M.Dispersion)
    {f : X ⟶ O.sp} {g : Y ⟶ S.atlas O.level} {a : X ⟶ Y}
    (ho : O.Valid)
    (hx : Cup.Thin O.spAct.gd (S.overhead O.level) f)
    (hy : Cup.Thin (S.gd O.level) (S.overhead O.level) g)
    {z : ECy X (S.overhead O.level)} {w : d.I → ECy Y (S.overhead O.level)}
    (h : ∀ j, M.Gauges (d.l j) f g a z (w j))
    {ι : Type} [Fintype ι] {b} (c : Orchard.Cover (ι := ι) b g) :
    ∑ i, ν (r.wingSample (b i) f z) / R.Haar.real (b i).stabilizer =
      ∑ j, d.c j * (S.rawDegree O.level).mass g (w j) := by
  simp only [d.sample ho hx hy h,Shape.Canvas.mass hy c,div_eq_mul_inv,Finset.sum_mul,
    Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading.WeightAtlas
