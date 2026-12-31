module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalParadeLiftAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Parade.ParadeStageFacts
import OAI.NumberTheory.Langlands.FundamentalCurve.Pennant.MapLift
import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.LiftArrows
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.ReflectMover
import OAI.NumberTheory.Langlands.ED.Family
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedMover

/-!
# Lifted pencils by reflection
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections ED

variable [Division]

section

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {d : Type} [Fintype d]
variable {F : Parade P L G d} (close : Bool)

local notation "S" => m.D.sub.stage close

omit [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] in
theorem refl_pencil {U : Set (Width d)}
    {A : Diagram d (S).H.B} {B : Diagram d R.B}
    (hs : s.Valid) (hb : IsPencil s.target U B)
    (e : (A.post (S).realize.bundleAF).IsoOn B U) :
    IsPencil (m.scalar s close).target U A := by
  apply (hb.iso hs.effective e.symm).reflect hs.effective
  apply Arith.AddMap.reflects _ _ (S).faithful
  exact fun a => (S).realize.valid_mover.wire_scalar (s a)

private theorem kit (hs : s.Valid) (hf : F.Valid l m s)
    (h : ∀ W, (F W).LiftKit l m close) : F.LiftKit m close l s := by
  have hr : ∀ {f}, l.SlotOK 0 f → ∀ W, (F W).Ready S l f :=
    fun {_} hg W => (h W).ready hg
  exact {
    pennant := h
    slot := fun w {f} hg =>
      let n := hf.badge.slotCmp_natural w (hr hg)
      let i := fun W => (hr hg W).cmp_iso w
      let r := fun z => hr ((h 0).slotOK_right hg z)
      { pencil := refl_pencil close hs (hf.slot w hg) (n.isoOn fun W _ => i W)
        cmp_natural := n
        cmp_iso := i
        translate_natural := fun z => hf.badge.slotMove_natural w (hr hg) (r z)
          (fun W => (h W).translate hg z)
        translate_iso := fun z W => (hr hg W).move_iso (r z W) ((h W).translate hg z) w }
    eval := fun w {_} hg => hf.badge.evalH_natural w (hr hg)
    covers_eval := fun _ {_} hg {W} => hf.badge.covers_eval (hr hg W)
    res := fun w {_ _} hg hi => hf.badge.resH_natural w (hr hg) (hr hi)
    rad := fun hp huw hg => hf.badge.radH_natural hp huw (hr hg)
    tape := fun {w} hw => refl_pencil close hs (hf.tape hw)
      ((hf.badge.TCmp_natural w).isoOn fun _ hu => hf.badge.TCmp_isIso hu)
    tape_natural := hf.badge.TCmp_natural
    tape_iso := hf.badge.TCmp_isIso
  }

end

theorem ParadeLiftAPI.of_pennant [PennantLiftAPI] : ParadeLiftAPI where
  liftKit h hs _ hf close :=
    kit close hs hf fun W => PennantLiftAPI.liftKit h (hf.obj W) close

end OAI.NumberTheory.Langlands.FundamentalCurve
