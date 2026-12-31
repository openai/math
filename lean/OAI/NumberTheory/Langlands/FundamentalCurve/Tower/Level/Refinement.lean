module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Avatar
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Aurora.Aurora
import OAI.NumberTheory.Langlands.ED.Gauge.Transport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Reframe
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain

/-!
# Stable-stage symbols across levels

Transporting evaluating gauges shows compatibility on evaluating symbols, via
compatibility of family marks. Use that and preservation of independent pairings
to get compatibility on all symbols.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ED Forms ArithmeticIntersections Arith

variable [Division] {B : Base} [B.R.NeutralTensor] {T : Tower B} {L M : T.Level}

omit [Division] in
private lemma basedBeam (i : BasedMap (L.horiz false).F (M.horiz false).F) :
    Beam L.scalarHom M.scalarHom i.toAddMap 1 1 0 where
  rp := zero_lt_one
  cp := zero_lt_one
  between := between_of_map (fun a X => by
    erw [show _ = _ from i.cT.map_tScalar _ X.obj, ← TMap.kMap_eq,
      show i.kMap (L.scalarHom a) = _ from L.kMap_scalar M i.toBasedTMap _]
    rfl)
  rank P := by rw [one_mul]; exact i.rank_eq _
  deg X := by simpa using! i.deg_eq X

private lemma postBased {R S : Arith} {d : Type} [Fintype d] {D : Diagram d R.B}
    {X : R.Bundle} {g : Gauge D X} (hg : g.Based) (m : AddMap R S) :
    (g.post m).Based := by
  erw [Gauge.Based, Gauge.lat, ← Form.pole_hom_finite,
    Bundle.form_pole_lt_top_iff] at hg ⊢
  exact m.rat hg

variable [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k] [Points.HeightAPI B.k]
  {v : EchoFn L.scalarHom L.height} {w : EchoFn M.scalarHom M.height}

/-- Any action at one level still gives the same symbol through inclusion. -/
public theorem Avatar.refinement [Signal.Prices L.scalarHom] [Signal.Prices M.scalarHom]
    (hv : L.Avatar v) (hw : M.Avatar w) (rise : T.Aurora) (hp : L.Portraits)
    (i : BasedMap (L.horiz false).F (M.horiz false).F) (hi : L.D.sub.IsInclusion M.D.sub i) :
    ∃ f : Between L.scalarHom M.scalarHom i.toAddMap,
      ∀ {A : CommAlgCat.{0} B.k} {x : Signal L.scalarHom A}, x.Good →
        (x.map i.toAddMap f).Good ∧ ∀ p, (w (x.map i.toAddMap f) p).val = (v x p).val := by
  have h := basedBeam i
  refine ⟨h.between, ?_⟩
  intro A x hx
  refine ⟨hx.map h, fun p => ?_⟩
  -- Show the two vectors have the same distance to every lower-stage vector.
  suffices eq : ∀ u : L.stageHeight false,
      ‖(w (x.map i.toAddMap h.between) p).val - u.val‖ ^ 2 = ‖(v x p).val - u.val‖ ^ 2 by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    simpa using eq ⟨_, rise.extends_stage L false (v x p).property⟩
  intro u
  refine (rise.facts L false).dense.induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) u
  -- Every mark is an evaluating symbol.
  rintro _ ⟨D, hD, rfl⟩
  obtain ⟨g, C, b, ρ, -, hb, -, hg, hy, -, -⟩ := hp hD
  let y : Signal L.scalarHom C := ⟨D 0, ρ⟩
  change y.Good at hy
  let q := b.phi 1
  obtain ⟨hE, he⟩ := rise.refinement L M i hi hD
  have comp : GaussRat.toComplex ∘ (1 : Unit → GaussRat) = 1 :=
    funext fun _ => map_one _
  have eL : (v y q).val = (L.D.sub.hvec B.heightScalar false D 1).val := by
    unfold q
    rw [hv.evaluation hD hy ⟨g, hb, hg⟩, comp]
    exact (L.D.sub.coe_hvec _ _ hD 1).symm
  have eM : (w (y.map i.toAddMap h.between) q).val =
      (L.D.sub.hvec B.heightScalar false D 1).val := by
    unfold q
    rw [hw.evaluation hE (hy.map h) ⟨_, postBased hb _, ?_⟩, comp, he 1]
    · exact (M.D.sub.coe_hvec _ _ hE 1).symm
    · intro _ _ a
      erw [Gauge.op_post, hg]
      rfl
  -- Compare distances using symbol pairings at each level.
  conv_lhs => rw [← eM]
  conv_rhs => rw [← eL]
  change ‖w _ p - w _ q‖ ^ 2 = ‖v x p - v y q‖ ^ 2
  rw [hw.kernel.norm_sub_sq (hx.map h) (hy.map h), hv.kernel.norm_sub_sq hx hy,
    hx.cross_map hx i.toTMap h, hx.cross_map hy i.toTMap h, hy.cross_map hy i.toTMap h]
  simp

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
