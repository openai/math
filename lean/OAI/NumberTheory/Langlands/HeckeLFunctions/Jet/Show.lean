module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Glint
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Splice
public import OAI.NumberTheory.Langlands.LevelRegular
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Rig.Follow
public import OAI.NumberTheory.Langlands.ArithmeticIntersectionsResolutionLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReflectionAPI
import OAI.NumberTheory.Langlands.LScalar
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.BoothCabinet
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Reel
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Shift.ShiftMore
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.RankLaws

/-!
# The booth test lit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac
open ED ArithmeticIntersections Arith Scope FundamentalCurve Tower

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)

private lemma exact_shift {C : Ac.{0}} [Tensor C] [Abel C]
    {U S : Scope C} (j : U.Shift S) (h : U.F.Exact) : S.F.Exact := by
  have mass X : len S.D (S.F X) = len U.D (U.F X) := by
    rw [← S.mass, ← U.mass, j.e.mass_eq]
  have rank {X Y} (f : Mor X Y) :
      (len S.D).rk (S.F.map f) = (len U.D).rk (U.F.map f) := by
    change S.rank (S.i.map f) = _
    rw [← j.arr_map, j.rank]
    rfl
  intro X Y Z i p e
  have d := h e
  exact {
    monic := (len_faithful _).monic_of_rk (by rw [rank, mass, (len U.D).rk_monic d.monic])
    epic := (len_faithful _).epic_of_rk (by rw [rank, mass, (len U.D).rk_epic d.epic])
    exact := (len_faithful _).exact_iff.mpr
      ⟨by rw [← AF.map_seq, e.exact.seq_eq_zero, AF.map_zero],
        by rw [rank, rank, mass, (len U.D).rk_add d.exact]⟩
  }

lemma booth_mass (X) : (booth L).sys.mass X = len B.R.N X := by
  rw [(booth L).mass]
  exact L.wire_rank X

lemma booth_exact : (booth L).F.Exact :=
  ((tint_exact L).seq L.H.exact).of_iso (L.H.genericIso.pre _)

variable [HorizontalAPI] [ReflectionAPI] [B.Valid] [T.Valid]

lemma booth_compatible : L.H.Compatible := by
  have h := L.horiz_good false
  let := h.coherent
  exact ReflectionAPI.compatible (S := B.R) h.strong

open Forms

theorem show_glows [Division] [Serre.Available.{0}] [ActiveAPI] [SpliceAPI]
    [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k] [Points.HeightAPI B.k]
    (A : T.Atlas) [A.Valid] [A.Unit] [BasedUniqueAPI] [BasedLifts]
    (r : Vertical.SurfaceTheorem T) (s : Vertical.Simultaneous T)
    (ready : ∀ D : Rig A, D.Ready) (g : Glaze B) (l : Light B.R.N) : Glows T := by
  obtain ⟨D⟩ := Rig.exists_rig (A := A) r s
  intro n M i j e
  obtain ⟨x,y,a,b,d,r,t⟩ := lofts M (ready D) r i j e
  let := x.coherent
  let := y.coherent
  let := booth_compatible (apex T)
  exact ⟨x,y, fun {_} => SpliceAPI.flashes l (lacquer _ g) (booth_mass _)
    (exact_shift x.x.j (booth_exact _)) a b d r t (x.side y e)⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
