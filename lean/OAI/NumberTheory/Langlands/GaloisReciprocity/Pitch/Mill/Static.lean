module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Mill
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Source
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Mill.Valid.Send
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Extend
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Frames
import OAI.NumberTheory.Langlands.SatTensor

/-!
Static cuts have cost-zero ambient lifts.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections

variable {R : Arith} {E : Base} {g : Geo} {κ : Skyview g} {j : ℕ}
    {A : Alphabet} {w : ℝ} {X : Pitch.Box} {W : Window}

namespace Mill

open OrderDual

def st (o : Mill R E g κ j) (w) (d : g.S.Cut A) : (o.view A).Cut w :=
  o.Q.dry A (octave j * w) (o.k.st _ _ (toDual (o.M.trait d)))

namespace Valid

variable [R.Coherent] {C : ℝ} {o : Mill R E g κ j} (s : o.Valid C)
include s

lemma rank_st (hw : 0 ≤ w) (d : g.S.Cut A) :
    (o.view A).c * rk (o.st w d) = rk d * w := by
  have k := s.mount.rk_trait (⊥ : g.S.Cut A)
  rw [s.mount.bot, Sb.rk_top, rk_bot, sub_zero] at k
  have ha := mul_nonneg (octave_pos j).le hw
  rw [st,s.spools.dry_rk A ha, Seat.st, Seat.rk_dual_left,
      ofDual_toDual, Seat.rk_dual, k, s.mount.rk_trait]
  change (octave j)⁻¹ * ((o.k.t.T _).rank * _) = _
  rw [s.seat.phase.tape.rank ha,s.seat.mult]
  field_simp [(octave_pos j).ne']; ring

omit s [R.Coherent] in
private lemma clean {B C : R.Bundle} (h : B.Neutral) (x : C.Cut) (hx : C.Clear x) :
    - (B.tensor C).d ((tLeft B.gen).sub x) = 0 := by
  have hy : C.Rational x := Arith.Bundle.d_ne_bot.mp (by rw [hx]; simp)
  rw [← Sb.top_tensor, Arith.Bundle.d_tensor B.rational_top hy,
    hx,Arith.Bundle.d_top,h.deg]
  simp

lemma cost_st (hw : 0 ≤ w) (d : g.S.Cut A) :
    (o.view A).cost w (o.st w d) = 0 := by
  have a := mul_nonneg (octave_pos j).le hw
  unfold Gr.View.cost
  rw [show -((o.view A).T w).d (o.st w d) = 0 from
    (s.spools.dry_ht A a _).trans
      (clean (s.seat.phase.tape.neutral a) _ (s.mount.clear d)), mul_zero]

lemma rad_st (p) {v} (hv : 0 ≤ v) (vw : v ≤ w) (d : g.S.Cut A) :
    ((o.view A).radG p v w).push (o.st w d) ≤ o.st v d :=
  have a := mul_nonneg (octave_pos j).le hv
  (s.spools.dry_rad A a (mul_le_mul_of_nonneg_left vw (octave_pos j).le) p _).symm.trans_le
    ((s.spools.dry_le A a _ _).mpr (o.k.rad_st_le ..))

lemma dry_st (hw : X.mass < w) (d : g.S.Cut A) :
    o.dry w X ((day g j X).st d) ≤ o.st w d :=
  (s.spools.dry_le A (plus hw) _ _).mpr
    ((s.deck.read_st (fits g j hw) d).trans_le inf_le_right)

lemma sp_mono (hw : 0 ≤ w) (A) (W : Window) :
    Monotone ((o.view A).sp w W.p W.a W.b) := by
  have a := mul_nonneg (octave_pos j).le hw
  intro x y h
  obtain ⟨x,rfl⟩ := (s.spools.dry_bij A a).surjective x
  obtain ⟨y,rfl⟩ := (s.spools.dry_bij A a).surjective y
  refine (s.spools.wet_sp A a W.p W.a W.b x).symm.trans_le
    (LE.le.trans_eq ?_ (s.spools.wet_sp A a W.p W.a W.b y))
  rw [s.spools.wet_le A a]
  exact (s.seat.station_used (s.use W.p)).sp_mono _ _ _ _ ((s.spools.dry_le A a _ _).mp h)

lemma wet_st (hw : X.mass < w) (hp : g.K.good W.p) (d : g.S.Cut A) :
    o.wet w X W ((night κ j X W).st d) ≤ (o.view A).sp w W.p W.a W.b (o.st w d) := by
  rw [← (κ W (physical j X)).beam.cut_st, s.wet_beam hw hp]
  exact s.sp_mono (X.mass_pos.trans hw).le A W (s.dry_st hw d)

end Valid
end Mill
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
