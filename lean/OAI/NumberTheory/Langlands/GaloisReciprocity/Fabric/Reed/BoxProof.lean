module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Match
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagActual
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.DL
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Woven
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PanelTail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slab
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Diagonal.DiagMark
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.PatternSight

/-!
# Diagonal computation from actual box trials
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  (r : Reed A) {X : B.R.N}

open TimeGroup _root_.MeasureTheory

omit [B.R.NeutralTensor] in
theorem exists_layer (p : Profile T.K) :
    ∃ (U : Profile.Cell T.K), 0 < U.size ∧ ∃ d : ℝ, 0 < d ∧ p ≤ U.layer d := by
  obtain ⟨b,hb,d,hd,h⟩ := exists_slab p
  refine ⟨⟨rect (-b) b Set.univ, measurableSet_rect .univ, isCompact_closure_rect⟩,
    ?_,d,hd,h⟩
  change 0 < (kappa _).real (rect (-b) b Set.univ)
  rw [kappa_real_rect]
  simp
  linarith

theorem kernel_box (U : Profile.Cell T.K) (hU : 0 < U.size) {d : ℝ} (hd : 0 ≤ d) (X) :
    ((r.L.box U hU).cutTail d (r.M.bundle X).obj).ker = (r.slot (U.layer d) X).sb := by
  rw [(r.L.box U hU).ker_cutTail hd, ← Arith.Bundle.Panel.shadow_form,
    Lines.form_slot]
  rw [Arith.Form.shift, r.L.negative_box U hU hd]

variable (U : Profile.Cell T.K) (hU : 0 < U.size) {d : ℝ} (hd : 0 ≤ d)

section
variable [r.M.R.IsDense] [r.M.R.FormComplete]
include hU hd

theorem kernel_box_le {m : Motif T X} (hs : m.extent ≤ U.layer d) :
    ((r.L.box U hU).cutTail d (r.M.bundle X).obj).ker ≤ (r.pan m).sb := by
  rw [r.kernel_box U hU hd, Arith.Bundle.Panel.sb_le_sb]
  exact ((r.fits_pan m).mono hs).le

theorem colen_box {m : Motif T X} (hs : m.extent ≤ U.layer d) :
    (r.pan m).colen = (U.layer d).mass * (duo T).mass X -
      r.M.R.deg ((r.L.box U hU).panelTail d (r.pan m)).obj := by
  rw [← (r.L.box U hU).panelTail_colen (r.kernel_box_le U hU hd hs),
    Arith.Place.deg_reduce, Arith.rk_sb,
    U.mass_layer hd, r.L.weight_box, Arith.width, zero_sub, neg_neg,
    max_eq_left hd, r.M.mass_bundle, Arith.Bundle.rank_eq_rk]
  rfl

end

variable [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

include hd in
theorem integral_sight_layer (m : Motif T X) :
    (∫ z, rk (r.sight z (U.layer d z) m) ∂(kappa T.K)) =
      ∫ z in (U : Set T.Z), rk (r.sight z d m) ∂(kappa T.K) := by
  rw [← integral_indicator U.measurableSet_coe]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ (U : Set T.Z)
  · rw [Set.indicator_of_mem hz, U.layer_mem' hz hd]
  · rw [Set.indicator_of_notMem hz, U.layer_notMem hz]
    refine le_antisymm ((rk_mono le_top).trans ?_) ((r.diag z 0).rk_nonneg _)
    rw [diag_rk_top, max_self, zero_mul]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  (r : Reed A) {X : B.R.N}

open TimeGroup _root_.MeasureTheory Arith

variable (U : Profile.Cell T.K) (hU : 0 < U.size) {d : ℝ} (hd : 0 ≤ d)
variable [HaveCanSpec] [r.e.R.Full] [r.e.R.FormComplete]

include hd in
private theorem tail_encode {I : Type} (age : I → Profile T.K)
    (m : Stencil I ((duo T).pred X)) (hs : (m.map age id).extent ≤ U.layer d) :
    (r.L.box U hU).panelTail d (r.pan (m.map age id)) =
      r.d.boxTrial r.x r.ne U hU d m.encode (fun x => x) age := by
  unfold Tower.Active.Diagonal.boxTrial
  rw [Stencil.read_encode]
  induction m with
  | red i x =>
    change age i ≤ _ at hs
    have le := r.L.slot_anti (r.M.bundle X) hs
    have ker : ((r.L.box U hU).cutTail d _).ker ≤ (r.slot (age i) X).sb := by
      rw [r.kernel_box U hU hd]
      exact le
    exact (r.L.box U hU).panelTail_widen (r.L.box U hU).canSpec ker
      (r.L.bound_slot ..) (r.M.cut x)
  | join m n i j =>
    obtain ⟨hm,hn⟩ := sup_le_iff.mp hs
    rw [Stencil.map, pan_join, Place.panelTail_sup, i hm, j hn]
    rfl
  | meet m n i j =>
    obtain ⟨hm,hn⟩ := sup_le_iff.mp hs
    rw [Stencil.map, pan_meet, Place.panelTail_inf _ _ (r.kernel_box_le U hU hd hn),
      i hm, j hn]
    rfl

variable [HaveDiagActual] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  [r.e.Valid] [r.d.Good] [r.e.R.TraceKit]

include hU hd in
private theorem degree_box (m : Motif T X) (hs : m.extent ≤ U.layer d) :
    (r.pan m).colen = (U.layer d).mass * (duo T).mass X -
      ∫ z, rk (r.sight z (U.layer d z) m) ∂(kappa T.K) := by
  rw [r.colen_box U hU hd hs, r.integral_sight_layer U hd]
  obtain ⟨I, hI, age, m, _, rfl⟩ := Stencil.finite_marks m ((m.extent_le _).mp hs)
  rw [r.tail_encode U hU hd age m hs]
  congr 1
  refine (r.d.deg_boxTrial r.x r.ne U hU d m.encode (fun x => x) age).trans
    (integral_congr_ae (.of_forall fun z => congrArg rk
      (r.trial_encode z d m age (fun x => x))))

public theorem match_of_actual [A.Valid] [A.Unit] : r.Match := by
  refine r.match_of_boxes (fun m => ?_)
  obtain ⟨U,hU,d,hd,hm⟩ := exists_layer m.extent
  exact ⟨U.layer d, hm, r.degree_box U hU hd.le m hm⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
