module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Live
public import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Frobenius
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.DualTape
public import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Embers
import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Slots

/-!
# Inertia via either orientation

Use any dual spindle: we just need to compute tangent on **one** witnessing tape.
See also `Base.Spindle`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Molten

open ArithmeticIntersections Arith Jet Mixed

def Focus : Prop :=
  ∀ (B : Base) [B.Valid] (v u : B.R.Place), u.SectorOf v →
    ∀ (e : v.Eval), e.Picks u →
      ∀ (s : Specialization u) [s.Good] (a b : ℝ) (A : B.R.Bundle) (X Y : A.Cut),
        e.gap ⊤ (v.canSpec.sp a b A X ⊔ v.canSpec.sp a b A Y) =
          (e.part u).gap ⊤ (s.sp a b A X ⊔ s.sp a b A Y)

variable [HaveGroupingKit] [HaveTiltTrick] [HaveCanSpec] [EvalRank]
variable {B : Base} {F : GField} {p : Nat.Primes} {e : B.P.Eval p}

private theorem live (focus : Focus) {d : DualSpindle B} (hd : d.Good) (hl : d.Laws) :
    Live (d.label F) e := by
  intro w hw
  let := hd.primal
  let := hd.emitter
  let v := B.sector p e F
  have hp : v.p = p := B.p_sector ..
  have active := (hd.spindle.holds hw).active (F := F) (Set.mem_univ _)
  have apex := active.apex v
  rw [hp] at apex
  refine ⟨_,apex,?_⟩
  intro t ht f g hf hx
  have h := hd.dual.place F (.finite v)
  let s := (d.E.place F (.finite v)).canSpec
  erw [contact_gap, Tape.Label.spKernel, Tape.Label.spKernel,
    focus B _ _ (B.subsector_prime hp) _ (B.picks_sector ..) (h.spec s),
    hl.kernel F hw, hl.kernel F hw]
  apply embers h s ht _ _ hx
  simpa [min_eq_right hf] using active.slot_rank f

theorem ignite [B.Valid] [HaveSpindle] [Base.HaveDual] [DualSpindleAPI] [Tape.Label.ArtinAPI]
    [SpCylAPI] [SetupAPI] [MotionAPI] [CoreAPI] (th : Theorem) (focus : Focus) :
    Inertia B F p e := by
  obtain ⟨d,hd⟩ := exists_dualSpindle B
  have art := hd.laws.artin F
  have hp : p ∈ d.tape.uses := art.uses ▸ Set.mem_univ _
  exact inertia_of_pitch th (th.cosets art.phase art.full p hp e).1
    (first_pitch art.phase art.full hp (live focus hd hd.laws))

end OAI.NumberTheory.Langlands.FundamentalCurve.Molten
