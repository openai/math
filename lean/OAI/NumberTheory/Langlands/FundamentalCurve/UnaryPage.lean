module

public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryTape
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ledger.Page.PageBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SpecializationAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetFullAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.BoundedCore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.UnaryConst

/-!
# Pages from tape jets
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections in
class WindowCore : Prop extends
    HaveUnaryTape, LevelSourceAPI, KernelAPI, Arith.HaveTiltTrick,
    Jet.SpecializationAPI, JetLevelAPI

namespace Tower.Level.IsTape

-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal

open ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
    {X Y : B.R.N} {w u : NNReal}

@[instance_reducible]
def ledger : Ledger L.unary where
  T := hl.wire
  rad := hl.rad
  uses := t.uses
  mult := t.mult
  sections w := hl.sections w
  H := L.constants
  lower {X} x := Jet.SlopeLower (B.R.ofN X) (L.D.sub.incl x)

@[instance_reducible]
def page (f : Profile L.K) : hl.ledger.Page where
  K w := hl.kernel w f
  jet w := hl.jet w f

abbrev genericMap (u : Mor X Y) := (B.R.ofN X).map (B.R.ofN Y) u

theorem generic_left (X : B.R.N) {Y Z} (u : Mor Y Z) :
    genericMap (X ◁ₐ u) = (B.R.ofN X).gen ◁ₐ genericMap u :=
  (Bundle.map_tensor (B.R.ofN X) (B.R.ofN Y) _ (B.R.ofN Z) (aid _) u).trans (by
    rw [Bundle.map_aid])

theorem generic_right (u : Mor X Y) (Z) :
    genericMap (u ▷ₐ Z) = genericMap u ▷ₐ (B.R.ofN Z).gen :=
  (Bundle.map_tensor (B.R.ofN X) (B.R.ofN Z) (B.R.ofN Y) _ u (aid _)).trans (by
    rw [Bundle.map_aid])

theorem inclMap (u : Mor X Y) (x : L.unary.pred X) :
    L.D.sub.incl (L.unary.map u x) = (genericMap u).push (L.D.sub.incl x) := rfl

theorem inclPre (u : Mor X Y) (x : L.unary.pred Y) :
    L.D.sub.incl (L.unary.pre u x) = (genericMap u).pull (L.D.sub.incl x) := rfl

variable [WindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]


theorem wire_core (x : L.unary.pred X) :
    L.sample.Core (B.R.ofN X) (L.D.sub.incl x) :=
  (L.mem_iff_core _).mp x.property

theorem lower_code {x : L.unary.pred X} {k} (hx : hl.ledger.lower x k) :
    L.sample.Code (B.R.ofN X) (L.D.sub.incl x) :=
  ⟨wire_core x, Jet.SlopeLower.rational hx⟩

include hl

omit [B.R.NeutralTensor] in
theorem generic : Jet.GenericLaws l L.sample :=
  hl.jetSetup.genericLaws

omit [B.R.NeutralTensor] in
theorem specLaws : Jet.SpecializationLaws l L.sample :=
  hl.jetSetup.specializationLaws hl.full

theorem ledgerOK : hl.ledger.OK where
  pos := hl.tape.mult_pos
  mass w := ((len B.R.G).sb_top _).trans (hl.tape.rank w.property)
  mono w _ := by
    intro x y hxy
    change hl.sections _ _ ≤ hl.sections _ _
    rw [← L.D.sub.incl.app_le_app, hl.onWires.incl_sections, hl.onWires.incl_sections]
    exact hl.source_good.sectionLaws.sections_mono w.property (wire_core x) (wire_core y) hxy
  sections_mem := hl.onWires.sections_const
  clear w X x hx := by
    apply L.D.sub.incl.injective
    change L.D.sub.incl (hl.sections _ _) = _
    rw [hl.onWires.incl_sections, WireSys.Emb.app_cyl, B.R.wires_cyl]
    exact hl.source_good.sectionLaws.sections_clear w.property X.property ((L.const_iff x).mp hx)
  zero {X x} hx := Jet.SlopeLower.clear X.property ((L.const_iff x).mp hx)
  dense x := by
    obtain ⟨y, hy, gy⟩ := hl.generic.dense (wire_core x)
    refine ⟨fun n => ⟨y n, (L.mem_iff_core _).mpr (gy n).1.core⟩,
      ?_, fun n => (gy n).2.2⟩
    erw [tendsto_iff_dist_tendsto_zero] at hy ⊢
    exact hy

open Jet (Port)

variable {f : Profile L.K}

omit [B.R.NeutralTensor] in
theorem lift (hf : f.mass ≤ w) : Jet.LiftLaws l L.sample .tape w f :=
  hl.generic.lift hf

theorem inclPageJet (hf : f.mass ≤ w) (x : L.unary.pred X) :
    L.D.sub.incl ((hl.page f).jet w x) =
    Jet.jet l L.sample .tape w f (B.R.ofN X) (L.D.sub.incl x) :=
  hl.onWires.incl_jet hf x

theorem inclDen (w) (f) (X) :
    L.D.sub.incl ((hl.page f).den w X) = Port.tape.D l w f (B.R.ofN X) := by
  change L.D.sub.incl (L.unary.ten.lcyl X (hl.kernel w f)) = _
  rw [WireSys.Emb.app_lcyl, hl.onWires.incl_kernel, B.R.wires_lcyl]; rfl

theorem inclBase (w) (f) (x : L.unary.pred X) :
    L.D.sub.incl (hl.ledger.sections w x ⊔ (hl.page f).den w X) =
    Jet.baseImage l L.sample .tape w f (B.R.ofN X) (L.D.sub.incl x) := by
  have ev : Port.tape.evG t w = aid (t.T w).gen := by exact Bundle.map_aid _
  rw [Jet.baseImage, ev, tMap_aid, Mor.aid_push, L.D.sub.incl.app_sup, inclDen]
  exact congrArg₂ (· ⊔ ·) (hl.onWires.incl_sections w x) rfl

theorem travels_page (f) {p} (hp : p ∈ t.uses) : (hl.page f).Travels f.mass id p := by
  intro w u hw hu X x
  simp only [id_eq]
  apply L.D.sub.incl.injective
  rw [inclPre, hl.inclPageJet hw, hl.inclPageJet (hw.trans hu), generic_left]
  exact (hl.lift hw).rad (wire_core x) hp hu

theorem holds_page (f) : (hl.page f).Holds f.mass where
  toOK := hl.ledgerOK
  nonneg := f.mass_nonneg
  rk_K {w} hw := by
    change rk (hl.kernel w f) = t.mult * _
    rw [← L.D.sub.incl.rk_app, hl.onWires.incl_kernel, mul_sub, ← hl.tape.rank (show 0 ≤ (w:ℝ) from w.property)]
    exact hl.generic.packet.rank (P₀ := .tape) hw
  bot {w} hw X := by
    apply L.D.sub.incl.injective
    rw [hl.inclPageJet hw, inclDen]
    refine (eq_of_le_of_rk_ge ((hl.lift hw).den_le (wire_core _)) ?_).symm
    rw [(hl.lift hw).rank (wire_core _), L.D.sub.incl.rk_app, L.unary.rk_bot, mul_zero, add_zero]
  rank hw _ x := by
    rw [← L.D.sub.incl.rk_app ((hl.page f).jet _ _),
      ← L.D.sub.incl.rk_app ((hl.page f).den _ _), ← L.D.sub.incl.rk_app x,
      hl.inclPageJet hw, inclDen, add_comm]
    exact (hl.lift hw).rank (wire_core x)
  inc hw X Y u x y h := by
    rw [← L.D.sub.incl.app_le_app, inclMap, hl.inclPageJet hw, hl.inclPageJet hw, generic_right]
    have k := hl.generic.mono (port := .tape) hw
      (wire_core (L.unary.map u x)) (wire_core y) h
    have eq := hl.generic.push (port := .tape) hw (wire_core x) Y.property
      (Bundle.integral_map (B.R.ofN X) (B.R.ofN Y) u)
    exact le_sup_left.trans (eq.ge.trans k)
  lcyl {w} hw Y X x := by
    have e : genericMap (tAssoc Y X (hl.ledger.T w)).hom =
        (tAssoc (B.R.ofN Y).gen (B.R.ofN X).gen (t.T w).gen).hom :=
      Bundle.map_tAssoc_hom (B.R.ofN Y) (B.R.ofN X) (t.T w)
    apply L.D.sub.incl.injective
    rw [inclMap, hl.inclPageJet hw, WireSys.Emb.app_lcyl, B.R.wires_lcyl,
      WireSys.Emb.app_lcyl, hl.inclPageJet hw, B.R.wires_lcyl, e]
    have k := hl.generic.cyl (port := .tape) hw (wire_core x) Y.property
    exact (congrArg (Mor.push _) k).trans ((tAssoc ..).hom_epic.push_pull _)
  carry hw hu _ hp _ x :=
    L.unary.map_le_iff.mpr (hl.travels_page f hp hw hu x).ge
  sections_le {w} hw X x := by
    apply le_sup_left (b := (hl.page f).den w X) |>.trans
    rw [← L.D.sub.incl.app_le_app, hl.inclBase, hl.inclPageJet hw]
    exact (hl.lift hw).image_le (wire_core x) w.property
  generated := by
    intro w hw X x k hx hk
    simp only [id_eq]
    apply L.D.sub.incl.injective
    rw [hl.inclBase, hl.inclPageJet hw]
    exact ((hl.lift hw).image_eq (hl.lower_code hx) hx w.property hk).symm

theorem page_restrict {g} (hle : g ≤ f) (hf : f.mass ≤ w) (x : L.unary.pred X) :
    (hl.page f).jet w x ⊔ (hl.page g).den w X = (hl.page g).jet w x := by
  apply L.D.sub.incl.injective
  rw [L.D.sub.incl.app_sup, inclDen, hl.inclPageJet hf,
    hl.inclPageJet ((Profile.mass_le_mass hle).trans hf)]
  exact (hl.lift hf).restrict (wire_core x) hle

end Tower.Level.IsTape
end OAI.NumberTheory.Langlands.FundamentalCurve
