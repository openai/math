module

public import OAI.NumberTheory.Langlands.LatticeModifications.Third.Statement
public import OAI.NumberTheory.Langlands.LatticeModifications.Third.Saturation
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.API
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Studio
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Take
import OAI.NumberTheory.Langlands.LatticeModifications.Third.AnchorCharts.Between
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Run.Tour.OnTour
import OAI.NumberTheory.Langlands.LatticeModifications.Frac
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittBox

/-!
# Return to actual pressure
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Third

open ArithmeticIntersections Arith PressureRoots Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {w : Word l} {I : Type}

private lemma price (w : Word l) : w.volume = w.s.wage w.x ⊤ w.a := by
  have hp j : w.pigment j = w.s.dab w.x ⊤ (w.a.atSlot j) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show (⊤ : Reserve) b = ⊤ from rfl, WorkerSet.width_top, mul_one]
  simp only [Word.volume, hp, Schedule.wage]

-- Compatibility with changing limiting schedules as in `../PressureRoots/Tour`.

private lemma shifted {r : Run I w} {d : Shift w} {q : Filter I} {U : UFrame I}
    {P : AnchorCharts l w.shape w.a}
    (cv : Converges r q) (le : U.f ≤ q) (hv : (r.atShift d).Valid U.f)
    (hp : P.Valid w.v) : P.Valid d.word.v := by
  intro z k
  have eq : d.word.v.tag z = w.v.tag z := by
    funext j
    apply Tag.ext
    apply sub_eq_zero.mp
    apply Tags.completeDepth_integralDepth.sep
    intro s _
    obtain ⟨i, hi, hi'⟩ :=
      ((hv.depth z z.prop j s).and ((cv z z.prop j s).filter_mono le)).exists
    rw [← sub_sub_sub_cancel_left _ _ ((r.v i).tag z j).α]
    exact sub_mem hi' hi
  rw [eq]
  exact hp z k

private lemma tier (P : AnchorCharts l w.shape w.a) (r : Run I w) (d : Shift w) :
    P.tier (r.atShift d).station = P.tier r.station := by
  ext n x
  exact ⟨fun h => ⟨⟨h.1.tier, h.1.inside⟩, h.2⟩, fun h => ⟨⟨h.1.tier, h.1.inside⟩, h.2⟩⟩

variable [HaveSys] [GenericKit.{0}] [VelocityKit.{0}]
  {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G] [SlopeTensor B.R] [NeutralTensor B.R] [Complete B.R]
  [(B.prime p).Central] {f : Festival B T R}

public theorem actual
    {ok : l.Quake → Prop}
    (sat : Saturation (f.fleet p) l ok)
    (fit : ∀ q, Gallery q → ok q)
    (enc : Encore (B.prime p))
    (bridge : ∀ {I : Type} {U : UFrame I} {y} {r : Station I l y} {a},
      r.Valid U a → Duration.Bridge f r a U) :
    Supplement (studio S f p) l := by
  have := enc.nonempty_single f
  have saturated {I : Type} {w : Word l} (hw : w.Unary) {U : UFrame I}
      {P : AnchorCharts l w.shape w.a} (hp : P.Valid w.v)
      {r : Run I w} (hr : r.Valid U.f) (v : Viewport U) (one : ∀ i, v.width i = 1) :
      Saturated (P.program r.station (f.fleet p) v) w.volume := by
    have := hr.ci
    rw [price]
    exact sat _ hr.station (fun z hz => fit _ (w.gallery z hz)) rfl hw one
      (AnchorCharts.bounds hr.station hp)
  have sampled {I : Type} {w : Word l} (hw : w.Unary) {U : UFrame I}
      {P : AnchorCharts l w.shape w.a} (hp : P.Valid w.v)
      {r : Run I w} (hr : r.Valid U.f) :
      (studio S f p).Sampled r.station w.a (P.tier r.station) U.f w.volume := by
    have := hr.ci
    refine Relay.sampled _ _ (fun _ => rfl)
      (saturated hw hp hr (.one U) (fun _ => rfl)).growing (fun _ hs => ?_)
    obtain ⟨v, rel⟩ := relay_studio hs (bridge hr.station) enc (P.mono _) (fun _ _ h => h.1)
    exact ⟨v, _, rel⟩
  intro w hw P hp
  constructor
  · intro I U r s hr hs
    obtain ⟨v, rel⟩ := relay_studio hs (bridge hr.station) enc (P.mono _) (fun _ _ h => h.1)
    have z := saturated hw hp hr v rel.width
    exact ⟨rel.sound,
      fun _ _ => rel.regular (Relay.const_top _ _) (z.regular ..),
      fun _ => rel.saturates (z.saturation _)⟩
  · intro I q _ r hr
    exact Lab.sampled_of_ultrafilter (P.mono _) fun _ le =>
      ⟨(hr.mono le).ci, sampled hw hp (hr.mono le)⟩
  · intro I q _ r tour cv
    apply tour.recoveryWith (P.mono _)
    intro U le d hv
    rw [← tier P r d]
    exact sampled (w := d.word) hw (shifted cv le hv hp) hv

end OAI.NumberTheory.Langlands.LatticeModifications.Third
