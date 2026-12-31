module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Surface
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.Tracks.Comparison
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.EquivExact

/-!
# Twisting and refining (det:axis (1))

Statements for all vertical categories (including versions with diagonal
lines). For the untwisted vertical category take `Mode.bare`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Roof

open ArithmeticIntersections Arith FundamentalCurve Tower Vertical
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {D : Family T}
  {J : Type} [Finite J] {y : J} {L : T.Level} {m : Mode}

/-- Refinement step. Existence in any good family by `Family.Good.lifts`
with identity move. -/
structure Step (D : Family T) (y : J) (m : Mode) (L M : T.Level)
    extends BasedMap (D.cat y L m).F (D.cat y M m).F where
  le : L ≤ M
  tracks : (D.cat y L m).Tracks (D.cat y M m) le le_rfl .id toBasedTMap
  strong : toMap.Strong

theorem Step.exists_step (d : D.Good) {M} (h : L ≤ M) :
    Nonempty (Step D y m L M) := by
  obtain ⟨f,hf,-,hf'⟩ := (d.lifts h (le_refl m) (Move.id (x := y))).strong rfl
  exact ⟨f,h,hf,hf'⟩

variable (f : Step D y m L .full)

/-- Witness for refining through a Lie level. -/
structure Joint where
  q : LieQuotient T.K
  a : Step D y m L (.lie q)
  b : Step D y m (.lie q) .full
  i : (a.seq b.toBasedMap).Iso f.toBasedTMap

variable {X : (D.cat y L m).R.G}

/-- Forward image from a Lie stage. -/
def Joint.send {f : Step D y m L .full} (j : Joint f) (p : Sb (j.a.g X)) : Sb (f.g X) :=
  (j.i.g.app X).hom.push (j.b.g.sub p)

/-- The cuts coming from Lie stages. -/
def Sewn (p : Sb (f.g X)) : Prop :=
  ∃ j : Joint f, ∃ u, j.send u = p

/-- The refinement-and-motion conclusions, in addition to `Family.Good`. -/
structure Refinement (D : Family T) : Prop where
  motion {J : Type} [Finite J] (y : J) (L : T.Level) (m : Mode) (u : J → T.Z)
    {g : BasedTMap (D.cat y L m).F (D.cat y L m).F}
    (hg : (D.cat y L m).Tracks (D.cat y L m) le_rfl le_rfl (.motion u) g)
    (A : (D.cat y L m).R.Bundle) (p : A.Cut) :
    (g.bundle A).d (g.g.sub p) = (TimeGroup.scale (u y) : EReal) * A.d p
  approx {J : Type} [Finite J] (y : J) (m : Mode) (q : LieQuotient T.K)
    (f : Step D y m (.lie q) .full)
    (A : (D.cat y (.lie q) m).R.Bundle) (p : (f.bundle A).Cut)
    (hp : (f.bundle A).Rational p) {ε : ℝ} (hε : 0 < ε) :
    ∃ j : Joint f, ∃ p' : (j.a.bundle A).Cut,
      (j.a.bundle A).Rational p' ∧
      dist p (j.send p') < ε ∧
      (j.a.bundle A).d p' = (f.bundle A).d (j.send p') ∧
      (j.a.bundle A).d p' ∈ Set.Ioo ((f.bundle A).d p - ε) ((f.bundle A).d p + ε)

/-! ## Motion assertion -/

theorem scale_d_of_equiv {R S : Arith} (g : AddMap R S) (he : g.IsEquiv)
    {r : ℝ} (hr : 0 < r) (hd : ∀ X, S.deg (g.c X) = r * R.deg X)
    (A : R.Bundle) (p : A.Cut) :
    (g.bundle A).d (g.g.sub p) = (r : EReal) * A.d p := by
  by_cases hp : A.Rational p
  · have : IsBundle (A.sat p).quot := hp.isSat.2
    have hs : (g.bundle A).IsSat (g.g.sub p) (g.c.sub (A.sat p)) :=
      ⟨by rw [g.fiber_sub, hp.fiber_sat],
        IsBundle.of_iso (g.exactC.rightExact.quotComp_isIso _).iso⟩
    rw [hp.d_eq, hs.d_eq, S.deg_iso (g.exactC.leftExact.objComp_isIso _).iso.symm, hd,
      EReal.coe_mul]
  rw [Bundle.d_eq_bot.mpr hp, EReal.mul_bot_of_pos (by simpa using hr), Bundle.d_eq_bot]
  rintro ⟨U,hU⟩
  obtain ⟨U,rfl⟩ := he.c.sub_surjective U
  rw [g.fiber_sub] at hU
  exact hp ⟨U, he.g.faithful.sub_injective hU⟩

variable (d : D.Good)
include d

theorem motion_equiv (u : J → T.Z) {g : BasedTMap (D.cat y L m).F (D.cat y L m).F}
    (hg : (D.cat y L m).Tracks (D.cat y L m) le_rfl le_rfl (.motion u) g) : g.IsEquiv := by
  obtain ⟨k,hk⟩ := (d.lifts (le_refl L) (le_refl m) (Move.motion (x := y) u⁻¹)).map
  obtain ⟨s⟩ := hg.motion_inverse hk (d.scene ..).rigid (mul_inv_cancel u)
  obtain ⟨t⟩ := hk.motion_inverse hg (d.scene ..).rigid (inv_mul_cancel u)
  exact ⟨.of_inverse (G := k.c) s.c.toAI.symm t.c.toAI, .of_inverse (G := k.g)
    s.g.toAI.symm t.g.toAI⟩

theorem scale_motion_d (u : J → T.Z) {g : BasedTMap (D.cat y L m).F (D.cat y L m).F}
    (hg : (D.cat y L m).Tracks (D.cat y L m) le_rfl le_rfl (.motion u) g)
    (A : (D.cat y L m).R.Bundle) (p : A.Cut) :
    (g.bundle A).d (g.g.sub p) = (TimeGroup.scale (u y) : EReal) * A.d p :=
  scale_d_of_equiv _ (motion_equiv d _ hg) (TimeGroup.scale_pos _) hg.deg _ _

/-- Restrict a full refinement through any Lie refinement. -/
theorem joint_exists (q : LieQuotient T.K) (h : L ≤ .lie q) : ∃ j : Joint f, j.q = q := by
  obtain ⟨a⟩ : Nonempty (Step D y m L (.lie q)) := Step.exists_step d h
  obtain ⟨b⟩ : Nonempty (Step D y m (.lie q) .full) := Step.exists_step d le_top
  have hab := a.tracks.seq b.tracks
  rw [show Move.seq (.id : Move T y y) .id = .id from
    Move.ext rfl (funext fun _ => one_mul _)] at hab
  obtain ⟨i⟩ := (hab.compare f.tracks (d.scene ..).rigid).1
  exact ⟨⟨q,a,b,i⟩,rfl⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Roof
