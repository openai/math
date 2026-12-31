module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Sky
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Revolve
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FrameLevel
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Image
import OAI.NumberTheory.Langlands.FundamentalCurve.Valor
import OAI.NumberTheory.Langlands.LWireBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.ScopeGraph
import OAI.NumberTheory.Langlands.ArrowBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Pool

/-!
# Paying for a pitch at the unary projection
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open ArithmeticIntersections Arith FundamentalCurve Tower ED Scope Pairing Forms Detection Filter _root_.Topology
open scoped InnerProductSpace
attribute [local instance low] InnerProductSpace.complexToReal

variable {B : Base} [B.R.Compatible] {T : Tower B} {L : T.Level}

private lemma parallax_arr {X Y} (f : (booth L).A X Y) :
    (parallax L).arr f = L.liftArrow f :=
  B.R.view.graph_inj.mp (((parallax L).graph _).symm.trans
    ((L.horiz false).realize.cut_genGraph f))

variable [Division] [Algebra K0 B.k] [SecondCountableTopology T.K]
    [Points B.k] [Points.FramesAPI B.k] [L.CoreScores]
    {H : Harmonic L.ground.K}

structure Prism (m : Metering (kit L H)) (i : H →ₗᵢ[ℂ] L.height) : Prop where
  valid : m.Valid
  skew : B.heightScalar.skew.Fits (upward i) H.quat
  stable : L.frame.WireStable (L.score.meter B.k)
  proj (C : CommAlgCat.{0} B.k) (τ : C →ₐ[B.k] B.model.R) (p : Phi C) (v : H) :
    ⟪v,m.vmap τ p⟫_ℝ =
      (⟪L.toSt (i v), (L.score.meter B.k).v B.model τ p⟫_ℂ).re

variable [L.HasToSt]

private lemma visible (v : L.height) (w : B.heightScalar.H)
    (hw : L.engine.Visible B.heightScalar w) :
    ⟪L.toSt v, L.engine.toSt B.heightScalar L.frame (L.score.meter B.k) w⟫_ℂ =
      ⟪v.val, w⟫_ℂ := by
  let t := L.engine.toSt B.heightScalar L.frame (L.score.meter B.k)
  let E := L.engine.visible B.heightScalar
  let g : E →ₗᵢ[ℂ] _ := ⟨t.toLinearMap.comp E.subtype, fun x =>
    L.engine_toSt.norm_eq x.val x.property⟩
  exact g.inner_map_map ⟨_,L.echoes.le_visible v.property⟩ ⟨_,L.engine.visible_mem _ hw⟩

variable {m : Metering (kit L H)} {i : H →ₗᵢ[ℂ] L.height} {d : ℕ}

omit [L.HasToSt] [L.CoreScores] [Points B.k] [Points.FramesAPI B.k] in
private def dent (i : H →ₗᵢ[ℂ] L.height) (s : Pitch L (Stamp d)) (r : Stamp d)
    (v : H) : ℝ :=
  let x := Plates.rowC r
  (gram s.A x x).re + ‖v‖ ^ 2 -
    2 * (⟪upward i v, B.heightScalar.vec (L.realDiagram s.A) x⟫_ℂ).re

variable [Points.HeightAPI B.k] [L.Running] [L.Outlook] [L.Supply] (p : Prism m i)
include p

private lemma strike {s : Pitch L (Stamp d)} (h : s.Rings (-1))
    {z : Stamp d → H} {δ} (hz : ∀ r, dent i s r (z r) ≤ δ)
    (w : Finset B.pool.I) :
    ∃ t : Cart (studio L H) s.shot,
      t.Runs (parallax L) m (fun b j => z (some (b,j))) δ ∧ t.row ∉ w := by
  have hx : 0 < L.wires.size s.X := by rw [L.size_wire,h.mass]; norm_num
  obtain ⟨a,y,no⟩ := B.pool.fresh_finset w ⟨s.X,hx⟩
  let u := B.pool.single _ _ y
  let τ := (L.liftEnd s.X).comp s.f
  have ht : (L.wires.meter s.X).Rational τ := fun b =>
    (L.rat_liftEnd _).mpr (h.rat b)
  have r := L.read_of_strict (p := s.p) h.horiz hx ht h.strict fun f =>
    (congrArg L.liftArrow (h.reads f)).trans (L.hom_liftEnd _).symm
  have : L.score.Play (W := L.wires.Live) B.model := Level.CoreScores.play (L := L)
  have c := L.frame_good.place_embeds u
  let g := L.frame_good.toSound
  refine ⟨⟨hx,a,y,(g.place u).comp τ⟩,⟨fun b => c.rat.mpr (ht b),fun b => ?_,?_⟩,no⟩
  · erw [parallax_arr]
    change L.frame.put u _ = g.place u (L.liftEnd _ _)
    rw [Wires.Frame.Sound.place_apply,L.hom_liftEnd]
    rfl
  intro b j
  let x : Stamp d := some (b,j)
  let v := z x
  refine le_trans ?_ (hz x)
  change (L.score.meter B.k).q ((g.place u).comp τ) (s.p.phi (stampRow x)) +
    ‖v‖ ^ 2 - 2 * ⟪m.vmap ((g.place u).comp τ) (s.p.phi (stampRow x)), v⟫_ℝ ≤ _
  have : (L.score.meter B.k).Regular := p.valid.regular
  have : (L.score.meter B.k).Carries (L.score.meter B.k).height := p.valid.total
  rw [c.q_comp ht,L.engine_calibrated r,real_inner_comm,p.proj,p.stable.place g u ht,
    ← L.engine_toSt.read r,visible _ _ (r.sees _).visible,Level.Outlook.gram_realize h.horiz]
  exact le_rfl

theorem zoom [PencilExtension.{0}] [Concentration] [Division.Laws] [SkewAPI]
    (k : Glaze B) (v : (L.horiz false).Good false) (a : Pitcher L) :
    Zoom L m := by
  intro e b z hb l
  obtain ⟨s,h⟩ := sky a i z
  refine ⟨_,h.focus p.skew k v l,fun {δ} hd => ?_⟩
  have t (x : Stamp e) : Tendsto (fun n => dent i (s n) x (z x)) atTop (𝓝 0) := by
    have hg := h.gram (Plates.rowC x) (Plates.rowC x)
    have hv := h.vec (Plates.rowC x)
    rw [assign_row] at hg hv
    have t := (Complex.continuous_re.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := upward i (z x))).inner hv (𝕜 := ℂ))).const_mul 2
    have u := ((Complex.continuous_re.continuousAt.tendsto.comp hg).add_const (‖z x‖ ^ 2)).sub t
    have r (w : H) : (⟪w,w⟫_ℂ).re = ‖w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    erw [(upward i).inner_map_map,r,← two_mul,sub_self] at u
    exact u
  exact (eventually_all.mpr fun x => (t x).eventually (ge_mem_nhds hd)).mono
    fun n hn => strike p (h.rings n) hn

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
