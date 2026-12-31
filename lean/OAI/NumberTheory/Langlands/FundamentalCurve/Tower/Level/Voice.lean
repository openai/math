module

public import OAI.NumberTheory.Langlands.Viz
public import OAI.NumberTheory.Langlands.FundamentalCurve.HavePricing
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.LevelSt
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Word
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.WirePlug

/-!
# Dictionary: word operators to horizontal signals
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ED ArithmeticIntersections Forms _root_.CategoryTheory

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
  {L : T.Level} [L.CoreScores] [L.Running]
  [Division] [Algebra K0 B.k] [Points B.k] [Points.HeightAPI B.k] [L.Stable]
  [Points.FramesAPI B.k] [L.opMeter.Regular] [L.opMeter.Carries L.opMeter.height]
  [Uncountable B.k] [HavePricing]

/-- On a word, physical q and stable projection are those for the corresponding
horizontal action on that product wire. -/
public theorem voice {v} (hv : L.vViz v)
    (w : B.pool.Word)
    {A : CommAlgCat.{0} B.k} {ρ : A →ₐ[B.k] B.model.R} (hr : L.opMeter.Rational ρ)
    (mem : ∀ a, ρ a ∈ B.model.onWord w.rows) :
    ∃ f : A →ₐ[B.k] L.wireEnd w.baseObj,
      let x : Arith.Signal L.scalarHom A := ⟨L.wire w.baseObj, f⟩
      (L.frame_good.toSound.place w).comp ((L.liftEnd w.baseObj).comp f) = ρ ∧ x.Good ∧
      (∀ p, L.opMeter.q ρ p = x.q p) ∧
      (∀ p, L.opMeter.v B.model ρ p = L.toSt (v x p)) := by
  let g := L.frame_good
  let j := g.toSound.place w
  have := CoreScores.play (L := L)
  have e := g.place_embeds w
  obtain ⟨z, rfl⟩ := g.toSound.factor_place ρ w mem
  have hz : (L.wires.meter w.baseObj).Rational z := fun a => e.rat.mp (hr a)
  obtain ⟨f, rfl⟩ := L.plug_lift _ hz
  let x : Arith.Signal L.scalarHom A := ⟨_, f⟩
  have good : x.Good :=
    Port.good_of_out ⟨_, f⟩ (Wires.word_pos (W := L.wires) w) hz
  have eq : L.liftEnd w.baseObj = L.plug w.baseObj :=
    AlgHom.ext fun _ => KEnd.hom.injective ((L.hom_liftEnd _).trans (L.plug_hom _).symm)
  refine ⟨f, by rw [eq], good, ?_, ?_⟩
  · have prices := HavePricing.priced (L.wire w.baseObj).form L.scalarHom
    let m := (L.wire w.baseObj).meter L.scalarHom
    have : m.Regular := prices.regular
    have : m.Carries m.height := prices.carries
    have t : m.Through L.opMeter 1 (j.comp (L.plug w.baseObj)) := {
      nonneg := zero_le_one
      one := map_one _
      mul := fun _ _ => map_mul _ _ _
      rat h := e.rat.mpr ((L.plug_rat _).mpr h)
      bound := ⟨0, fun a h => by
        rw [one_mul, abs_nonpos_iff, sub_eq_zero]
        exact (e.height ((L.plug_rat _).mpr h)).trans (L.plug_height h)⟩ }
    intro p
    exact (t.q good.rat (fun _ => rfl) p).trans (one_mul _)
  · intro p
    rw [hv f good p, eq]
    exact L.wireStable.place _ _ hz p

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
