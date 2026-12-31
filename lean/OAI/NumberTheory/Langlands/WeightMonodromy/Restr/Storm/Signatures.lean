module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Foundry

/-!
# Composition checks for Wild ancestry review

Two short checks for using signatures at the layer of `Ancestral`.
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm

open Thick Packet EN Arrows Filter

variable [EmAtlasTheorem] [AtlasTheorem] [Win.RoomAPI] {K P : GField}
    {r : Request K P} {S : Stock P} {L : Loom (weights P)}
    {m : S.Limit L} {ds : S.JetSeq} {layer : Layer r L}
    {v : FinPlace P} {J : Band K.G} {w t D : ℝ}

/-- From tests with the literal at tile width D. -/
public theorem slot_solar (h : layer.Agrees m ds) (hw : 0 < w) (ht : 0 < t)
    (hf : (r.phase v).cost (J.profile w) ≤ D) :
    let b := tile K r.anchor D
    let E := Em (L.world.loc v) b.label
    let φ := (L.windows v).readLocal (L.rooms v b.row)
    let passes := {x : E |
      ∃ qs : ∀ j, State (S.loc v j) (b.seq j).lab,
        (m.loc v).Rep qs x.state ∧
        ∀ᶠ j in U.f, LowAll (qs j) 0 ∧
          ((S.slots ds r.le v j).ramp J Set.univ (steps w j) (t * N j)).Reads
            (qs j) (literal K r.anchor D j)}
    (∀ x y : E, dist x.state y.state = dist (φ x) (φ y)) ∧
      (∀ x y : E, φ x ≤ φ y ↔ x ≤ y) ∧
      (∀ x : E, rk (φ x) = lon x.state) ∧
      ∃ x, IsLeast passes x ∧ (∀ z, IsLeast passes z → x = z) ∧
        φ x = (layer.press.prism D v).send
          ((layer.press.ink.cue D (J.profile w)).scale t) := by
  intro b E φ passes
  have e := (L.windows v).isometry_readLocal (L.rooms v b.row)
  refine ⟨fun x y => (e.dist_eq x y).symm, ?_, ?_, ?_⟩
  · exact fun _ _ => (L.windows v).readLocal_le_readLocal (L.rooms v b.row)
  · exact (L.windows v).rk_readLocal (L.rooms v b.row)
  obtain ⟨C, hc, hk⟩ := h v
  have q := hc.candidate _ _ _ _ hw ht hf
  have a : IsLeast passes (C.ramp D J w t) := ⟨q.tests, fun _ h => q.le h⟩
  exact ⟨_, a, fun _ => a.unique, hk _ _ _ _ hw ht hf⟩

/-- Digit containment via emission to a unit-temperature anchor on the residue.
Pair with castRead_reps in `../../Thick/Cast`. -/
public theorem contains_digit (layer : Layer r L) (q : Nat.Primes) (b : ℝ)
    (U : Sb (layer.press.R.gen (tile K r.anchor D).row)) :
    layer.press.desk.digit K r.anchor D q b ≤ U ↔
      Low (tile K q b).label (castRead K r.anchor D (tile K q b) (fun _ => 1)).toMap
        (L.lamp _ U).state 1 := by
  let X := (tile K r.anchor D).row
  let Y := (tile K q b).row
  let f := castRead K r.anchor D (tile K q b) (fun _ => 1)
  have iff := L.indicators.lens.test (plan.dual X Y f) ⊤ U
  rw [L.indicators.lens.read_top] at iff
  exact iff.trans (emScene.arr_dual _ _ L.ratesOK (X := X) (Y := Y) f
    (L.lamp X U) (Em.c _ _ 1))

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm
