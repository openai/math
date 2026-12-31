module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Recorder
public import OAI.NumberTheory.Langlands.LMS.Stage.Cylinders
public import OAI.NumberTheory.Langlands.LMS.AtlasPack
public import OAI.NumberTheory.Langlands.AR.Register
public import OAI.NumberTheory.Langlands.EN.Geo.GeoPage
import OAI.NumberTheory.Langlands.EN.LiftGeo.Page
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.Arrows.Scene.PackCuts
import OAI.NumberTheory.Langlands.BTMetric

/-!
# Gaussian registers from lifts

At a lifted stage, each finite alphabet produces a Book in generic scores.
Tensor induction shows zero degree. This descends to zero degree on generic
indicators by supermodularity, clipping and usc. We thus get an arithmetic
register in the grade block of this row.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Geometry.Langlands

open Arrows _root_.Filter _root_.Topology

section ramp
variable {D : Ac.{0}} {S : Scene D} [S.IsCone] [RecognitionAPI.{0}]
  (g : S.Indicators) {X : D}

/-- Soft superlevel cut tends to indicator. -/
private theorem tendsto_ramp (x : S.P X) (t : ℝ) :
    Tendsto (fun s => S.ramp x s t) (𝓝[<] t) (𝓝 (g.lens.read ((g.pack x).ge t))) := by
  let := Ranked.metricSpace (Sb (g.gen X))
  have h (a b : Sb (g.gen X)) :
      dist (g.lens.read a) (g.lens.read b) = Real.sqrt (dist a b) := by
    rw [← g.dist_pack, g.pack_read, g.pack_read, dist_eq_rdist a]
    rw [← Real.sqrt_sq dist_nonneg, Score2.dist_eq,
      Score.d2_sq (Score2.ind a).l2 (Score2.ind b).l2]
    simp [rdist, gap, inf_comm b]
    ring_nf
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _
    (show Tendsto (fun s => Real.sqrt (dist ((g.pack x).ge t) ((g.pack x).gt s))) _ (𝓝 0)
      from by simpa using
        ((tendsto_const_nhds (x := (g.pack x).ge t)).dist ((g.pack x).tendsto_gt_left t)).sqrt)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have ha := g.read_ge_le_ramp x hs
  have hb := g.ramp_le_read_gt x hs
  exact (BTMetric.dist_le_of_mem_Icc ⟨ha, hb⟩ ⟨le_rfl, ha.trans hb⟩).trans_eq (h _ _)

end ramp

namespace LMS.Stage.AtlasBridge

variable {C : Ac.{0}} [Tensor C] [Rows C] {V : Type} {n : V → ℝ}
  {S : Stage C n} {A : Row C}

private theorem clipZero (x : S.G A) (hx : S.ht.d x = 0) {s t : ℝ} (h : s < t) :
    S.ht.d (shift 0 0 ⊔ (dilate (t - s)⁻¹ (shift x (-s)) ⊓ shift 0 1)) = 0 := by
  have both (y z : S.G A) (hy : S.ht.d y = 0) (hz : S.ht.d z = 0) :
      S.ht.d (y ⊔ z) = 0 ∧ S.ht.d (y ⊓ z) = 0 := by
    have supmod : Supermodular (S.ht.d (A := A)) := by simpa using S.ht.ref_supermod ∅ 0
    have e := supmod y z
    rw [hy, hz, zero_add] at e
    exact ⟨(S.neutral.nonpos _).antisymm (e.trans (add_le_of_nonpos_right (S.neutral.nonpos _))),
      (S.neutral.nonpos _).antisymm (e.trans (add_le_of_nonpos_left (S.neutral.nonpos _)))⟩
  refine (both _ _ ?_ (both _ _ ?_ ?_).2).1
  · simp [S.ht.d_zero]
  · rw [S.ht.d_dilate _ (inv_nonneg.mpr (sub_nonneg.mpr h.le))]
    simp [S.ht.d_shift, S.neutral.top_zero, hx]
  · simp [S.ht.d_shift, S.neutral.top_zero, S.ht.d_zero]

variable {D : Ac.{0}} {v : Rows.View C D} {T : Atlas n D} [RecognitionAPI.{0}]
  (b : S.AtlasBridge v T) (g : T.gen.Indicators)

/-- Zero-degree points have cuts of zero degree. -/
theorem deg_asScore_ge {X} (j : v.Frame X A) (x : S.G A) (hx : S.ht.d x = 0) (t : ℝ) :
    T.deg g X ((b.asScore g j x).ge t) = 0 := by
  let u := (b.asScore g j x).ge t
  let y := (b.gen.pack j).symm (g.lens.read u)
  change T.d X (g.lens.read u) = 0
  rw [← (b.gen.pack j).apply_symm_apply (g.lens.read u), b.d_pack]
  suffices S.ht.d y = 0 from by rw [this, mul_zero]
  refine (S.neutral.nonpos _).antisymm (le_of_not_gt ?_)
  intro h
  have e := ((b.gen.continuous_symm j).tendsto _).comp (tendsto_ramp g (b.gen.pack j x) t)
  obtain ⟨s, hs, hs'⟩ := ((e.eventually (S.ht.usc A y _ h)).and self_mem_nhdsWithin).exists
  simp only [Function.comp_apply] at hs
  rw [Scene.ramp, ← b.gen.pack_shift, ← b.gen.pack_dilate,
    ← b.gen.pack_anchor j, ← b.gen.pack_anchor j, ← b.gen.pack_inf,
    ← b.gen.pack_sup, OrderIso.symm_apply_apply, clipZero _ hx hs'] at hs
  exact hs.false

end LMS.Stage.AtlasBridge

namespace WeightMonodromy.Sight.Recorder
open LMS EN Rows

variable {C : Ac.{0}} [Tensor C] [Rows C] {V : Type} {n : V → ℝ}
  {S : Stage C n} {ρ : ℝ} (R : Recorder S ρ) (Ω : Type) [Finite Ω] [Nonempty Ω]

local notation "A" => Lab.ofFinite Ω

abbrev back : Row C := R.reg.row A

local notation "P" => (R.back Ω)
local notation "j" => Row.blockFrame P rfl
local notation "B" => (S.link (Row.grade P))
local notation "T" => (S.table (Row.grade P))
local notation "g" => Scene.indicators (Atlas.gen T)

def permGate (e : Equiv.Perm Ω) : Lab.Gate A A :=
  ⟨e, trivial⟩

def rowIso (e : Equiv.Perm Ω) : Row.Iso P P :=
  R.reg.iso (permGate Ω e.symm)

def blockIso (e : Equiv.Perm Ω) : IsoA ((P).block rfl) ((P).block rfl) :=
  let f := R.rowIso Ω e
  ⟨f.hom, f.inv, f.hom_inv, f.inv_hom⟩

theorem mapIso_blockIso (e : Equiv.Perm Ω) :
    (j).mapIso j (R.blockIso Ω e) = R.rowIso Ω e :=
  Row.Iso.ext ((P).blockFrame_map P rfl rfl (R.blockIso Ω e).hom)

theorem dim_back : (P).dim = 1 := R.lift.dim A

variable [AtlasTheory] [AtlasTheorem] [RecognitionAPI.{0}]

/-- The arithmetic register in the grade block. -/
@[implicit_reducible]
def register : AR.Register (R := (T).ar) Ω ((P).block rfl) where
  unit := ((g).len_gen _).trans <| ((B).gen.mass j).trans <| R.dim_back Ω
  book := {
    rate := ρ
    rate_nonneg := R.rate_nonneg
    toFun z := (B).asScore g j (R.lift.map (R.gen.page A z))
    pairing_point' p x y := by
      rw [Score2.pairing_eq, (B).pair_asScore, R.dim_back, one_mul, pairing,
          ← R.lift.map_zero A, R.isometric, R.isometric, R.isometric]
      exact R.gen.pairing_page_point ρ R.rate («A» := A) p x y
  }
  law p x := by
    change ((B).asScore g j _).law = p.gauss ρ x
    rw [(B).law_asScore, R.dim_back, R.gaussian, ENNReal.ofReal_one, one_smul,
      ← pairing_self, R.gen.pairing_page_point ρ R.rate]
    rfl
  d_zero z t := by
    exact (B).deg_asScore_ge g j _ (R.lift.d_map_page R.degree_anchor A z) t
  gate := R.blockIso Ω
  gate_one := IsoA.ext (congrArg (fun f => f.hom) (R.reg.iso_id A))
  gate_mul e f := IsoA.ext (congrArg (fun z => z.hom)
    (R.reg.iso_seq (permGate Ω e.symm) (permGate Ω f.symm)))
  gate_book e z t := by
    have h := R.gen.page_comap («A» := A) z (permGate Ω e)
    change _ = ((B).asScore g j
      (R.lift.map (R.gen.page A (z.comap (permGate Ω e).toEquiv)))).ge t
    rw [h, R.lift.map_push]
    change _ = ((B).asScore g j (S.G.act (R.rowIso Ω e) _)).ge t
    rw [(B).asScore_apply, ← R.mapIso_blockIso, (B).gen.pack_act, (g).pack_tr]
    rfl

theorem mapIso_gate (e : Equiv.Perm Ω) :
    (j).mapIso j ((R.register Ω).gate e) = R.rowIso Ω e :=
  R.mapIso_blockIso Ω e

end WeightMonodromy.Sight.Recorder
end OAI.NumberTheory.Langlands
