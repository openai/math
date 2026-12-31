module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tablet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.OrbitLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Polaris
public import OAI.NumberTheory.Langlands.AG.TopAPI
import OAI.NumberTheory.Langlands.AG.ECy.Top
import OAI.NumberTheory.Langlands.AG.Cup.Slim
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Glint

/-!
Two singleton inputs for weights.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [MarkerOrientation R.p R.k R.n R.E]
    [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
    [ChartChow R.k] [Good (pt R.k)]
variable {a t m l n : ℕ} {X : Space R.k}

open MeasureTheory

class Luster : Prop where
  degree {l : ℕ} [NeZero l] {X : Space R.k} {f : X ⟶ S.atlas l}
      (hx : Cup.Thin (S.gd l) (S.overhead l) f)
      {x : X (baseAlg R.k)} {b : Badge S (baseAlg R.k)}
      (e : b.low l = f.app x) {c : ECy X (S.overhead l)} :
      S.tablet f b c → S.wingMoment f x c = 1
  existsAt {l : ℕ} [NeZero l] {X : Space R.k} {f : X ⟶ S.atlas l}
      (hx : Cup.Thin (S.gd l) (S.overhead l) f)
      {x : X (baseAlg R.k)} {b : Badge S (baseAlg R.k)}
      (e : b.low l = f.app x)
      {w : pt R.k ⟶ S.poles} (ew : b.pole = w.app ())
      {a} (hw : S.WithinCores w a) {q : Eon} (v : q.Valid S a) (h : (l : ℕ∞) ≤ q.l) :
      ∃ c, S.tabletAt f b w v h c

class Satin : Prop where
  nonneg {l : ℕ} [NeZero l] {X : Space R.k} {f : X ⟶ S.atlas l}
      (hx : Cup.Thin (S.gd l) (S.overhead l) f)
      (x : X (baseAlg R.k)) {z : ECy X (S.overhead l)} (hz : z.Effective) :
      0 ≤ S.wingMoment f x z

variable {S} [NeZero l] {f : X ⟶ S.atlas l}
variable [ChartDimAPI R.k] [ECyAPI R.k] [S.Luster]
variable (hx : Cup.Thin (S.gd l) (S.overhead l) f) [IrreducibleSpace X.Pt]
    {x : X (baseAlg R.k)} {b : Badge S (baseAlg R.k)}
    (e : b.low l = f.app x) {c : ECy X (S.overhead l)}
include hx e

open TopologicalSpace

lemma tablet_spans (t : S.tablet f b c) (z : ECy X (S.overhead l)) :
    S.wingMoment f x z • c = z := by
  have := hx.charted.quasiSober
  have := hx.charted.t0
  let p := genericPoint X.Pt
  have ext {a b : ECy X (S.overhead l)} (h : ECy.coeff p a = ECy.coeff p b) : a = b := by
    refine ECy.ext_coeff hx.charted hx.dim fun y d => ?_
    have l : p ≤ y := by rw [pt_le_iff,genericPoint_closure]; trivial
    have w : p = y :=
      ((specializes_iff_mem_closure.mpr (pt_le_iff.mp l)).antisymm
        (specializes_iff_mem_closure.mpr (pt_le_iff.mp (Cup.top_min hx.dim d l)))).eq
    rwa [← w]
  have one := Luster.degree hx e t
  have g : ECy.coeff p c ≠ 0 := by
    intro w
    have zero : (0:ℚ) • c = c := ext (by simp [w])
    have := glint_scale (f:=f) x 0 c
    rw [zero,one] at this
    norm_num at this
  let r := ECy.coeff p z / ECy.coeff p c
  have a : r • c = z := ext (by rw [map_smul,smul_eq_mul]; exact div_mul_cancel₀ _ g)
  conv_lhs => rw [← a, glint_scale,one,mul_one]
  exact a

omit hx e
variable [S.WeightLaw] [S.OrbitLaw] [R.Valid]

set_option backward.isDefEq.respectTransparency.types false in
lemma tabletLaw : S.TabletLaw := by
  have main {l : ℕ} [NeZero l] {X : Space R.k} {f : X ⟶ S.atlas l}
      (hx : Cup.Thin (S.gd l) (S.overhead l) f) [hi : IrreducibleSpace X.Pt]
      (b : Badge S (baseAlg R.k)) (x) (e : b.low l = f.app x) (c) :
      (S.rawDegree l).mass f c = 1 / R.Haar.real b.stabilizer ↔ S.wingMoment f x c = 1 := by
    have h := OrbitLaw.stabilizer b
    have pos : 0 < R.Haar.real b.stabilizer :=
      ENNReal.toReal_pos (h.isOpen.measure_pos _ ⟨_, b.stabilizer.one_mem⟩).ne' h.isCompact.measure_lt_top.ne
    rw [(S.weight l).formula hx hi x b e, div_left_inj' pos.ne']
    exact_mod_cast Iff.rfl
  constructor
  · intro l _ X f hx hi b x e
    refine ⟨?_,fun c t => (main hx b x e _).mpr (Luster.degree hx e t)⟩
    let w := (ptIso _).hom ≫ ofPoint b.pole
    have ew : b.pole = w.app () := by simp [w]
    obtain ⟨a,hw⟩ := S.withinCores_pt w
    obtain ⟨q,v,-,-,g⟩ := ((Eon.high_valid S a).and (Eon.high_large l)).exists
    have h : (l : ℕ∞) ≤ q.l := by exact_mod_cast g
    obtain ⟨c,hc⟩ := Luster.existsAt hx e ew hw v h
    exact ⟨c,inferInstance,w,ew,a,hw,q,v,h,hc⟩
  · intro l _ X f hx hi b x e w ew a hw q v h c
    rw [main hx b x e]
    have lift {z} (t : S.tabletAt f b w v h z) : S.tablet f b z :=
      ⟨inferInstance,w,ew,a,hw,q,v,h,t⟩
    refine ⟨fun t => Luster.degree hx e (lift t),fun k => ?_⟩
    obtain ⟨d,t⟩ := Luster.existsAt hx e ew hw v h
    rwa [← tablet_spans hx e (lift t) c, k, one_smul]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
