module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Mosaic
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Fan
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Generic
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Studio.Venue
public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductSecants
public import OAI.NumberTheory.Langlands.WireSys.UL.ULSub
public import OAI.NumberTheory.Langlands.RankQuot
import OAI.NumberTheory.Langlands.WireSys.ULExist

/-!
# Docking a unary studio to a tower
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open ArithmeticIntersections Arith FundamentalCurve Tower Scope TimeGroup WireSys
open scoped Ac ENNReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {n : ℕ}

/-- A simultaneous family of secants over the one ultraproduct. -/
structure Fan.Chart (T : Tower B) (n : ℕ) where
  S : WireSys B.R.N
  Q : UL UFrame.omega (fun _ => B.R.wires) S
  s : Fin n → (T.prod (Fin n)).Emb (Q.sub (fun _ => T.D.sub)).sys
  sec i : T.IsSecant (Fan.pose T.K i) (Q.subUL _) (s i)
  inhabited : Nonempty (Fin n)

namespace Fan.Chart

theorem exists_chart [RankQuotients.{0}] [T.SecantLaws] (hn : 0 < n) :
    Nonempty (Chart T n) := by
  obtain ⟨S, ⟨Q⟩⟩ := (bdd_const UFrame.omega B.R.wires).exists_ul
  have he (i : Fin n) : T.Escapes (pose T.K i) UFrame.omega.f := fun _ _ h =>
    (gap _ _ h).mono_left UFrame.omega_le_atTop
  choose s hs using fun i => ((he i).secant (Q.subUL (fun _ => T.D.sub))).exists
  exact ⟨⟨S,Q,s,hs,⟨⟨0,hn⟩⟩⟩⟩

variable (C : Chart T n) {X : B.R.N}

abbrev sub := C.Q.sub (fun _ => T.D.sub)
abbrev incl (i) := C.sub.incl.comp (C.s i)

theorem axis (i j : Fin n) (p : T.unary.pred X) :
    C.incl i (T.axis j p) =
      C.Q.cls fun m => (T.D.action.act (pose T.K i m j) p).val :=
  congrArg (fun q => C.sub.incl q) (C.sec i j p)

end Fan.Chart

/-- The interface with a tower for unary reasoning at a level.
Only pure-time translations are needed here. -/
structure Dock (T : Tower B) (k : Type) [Field k] where
  U : Studio B.R.view k
  k₀ : Scalars B.R.N k

namespace Dock

variable {k : Type} [Field k] (D : Dock T k)

structure Valid : Prop where
  studio : D.U.Valid
  scalar (a X) : D.U.W.scalar a (B.R.view.i X) = B.R.view.i.map (tScalar (D.k₀ a) X)
  horizontal {X Y} {f : B.R.view.A X Y} :
    D.U.W.rat f → T.D.sub.mem (B.R.view.graph f)
  height {X Y} {f : B.R.view.A X Y} :
    D.U.W.rat f → B.R.wireDeg (B.R.view.graph f) = - (D.U.W.height f : EReal)
  tr {X Y} {f : B.R.view.A X Y} (t) :
    D.U.W.rat f → T.D.eval (t,1) (B.R.view.graph f) = B.R.view.graph (D.U.W.tr (t,1) f)

variable (M : Mosaic T n) (C : Fan.Chart T n)

abbrev pano : Panorama M.S B.R.view (Fin n) (D.U.Pose n) where
  U := UFrame.omega
  system := C.S
  Q := C.Q
  z := D.U.pose
  e i := (C.incl i).comp M.out
  inhabited := C.inhabited

abbrev venue : D.U.Venue M.S n where
  P := D.pano M C
  k₀ := D.k₀
  r := M.colors

end Dock

end OAI.NumberTheory.Langlands.HeckeLFunctions
