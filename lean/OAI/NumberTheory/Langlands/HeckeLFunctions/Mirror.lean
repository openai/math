module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Dock
public import OAI.NumberTheory.Langlands.FundamentalCurve.Insertion
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Truncation.Pulse

/-!
# Inserting a pulse
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open ArithmeticIntersections Arith FundamentalCurve Tower Scope TimeGroup WireSys
open scoped Ac ENNReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {n : ℕ}

/-- An insertion for the active axis, through a fan. -/
structure Fan.Mirror (T : Tower B) (i : Fin n) where
  e : T.Active i
  r : Base.Relay UFrame.omega (fun _ => B) e.base
  d : Diagonal r.p e.m
  [valid : e.Valid]
  [dense : r.p.T.IsDense]
  reads : e.Reads (Fan.pose T.K i) d

namespace Fan.Mirror

attribute [instance] valid dense

omit [B.R.NeutralTensor] in
theorem early (i : Fin n) : T.Early (Fan.pose T.K i) UFrame.omega.f (some i) where
  escapes _ _ h := (gap _ _ h).mono_left UFrame.omega_le_atTop
  tendsto _ h :=
    (Fan.early _ _ (fun e => h (congrArg some e.symm))).mono_left UFrame.omega_le_atTop
  here _ h _ := by cases h; exact Fan.here ..

theorem exists_mirror [B.Valid] [T.Valid] [InsertionAPI] (i : Fin n) :
    Nonempty (Mirror T i) := by
  obtain ⟨e,r,d,h₁,h₂,h₃⟩ := (early (T := T) i).active
  exact ⟨⟨e,r,d,h₃⟩⟩

end Fan.Mirror

namespace Dock
variable {k : Type} [Field k] (D : Dock T k) {X Y X' Y' : B.R.N}

abbrev uloss (f : B.R.view.A X Y) :=
  ((B.R.ofN X).domain (B.R.ofN Y) (B.R.ng.map f)).quot

structure Ready : Prop extends D.Valid where
  strict {n : ℕ} {X Y : B.R.N} {f : D.U.Pose n → B.R.view.A X Y} :
    D.U.Back f → ∀ z, D.U.W.Strict (f z)
  square {n : ℕ} {X : B.R.N} {f : D.U.Pose n → B.R.view.A X X} :
    D.U.Back f → D.U.Back (fun z => f z ≫ₐ f z)
  apart {X Y X' Y' : B.R.N} {f : B.R.view.A X Y} {g : B.R.view.A X' Y'} :
    D.U.W.Strict f → D.U.W.Strict g → IsZeroA (uloss f ⊗ₒ uloss g)

abbrev pulse (M : Mosaic T n) {i : Fin n} (m : Fan.Mirror T i)
    (f : M.S.A X Y) (g : D.U.Pose n → B.R.view.A X Y) : Truncation.Pulse m.r.p where
  X _ := B.R.ofN X
  Y _ := B.R.ofN Y
  A := (M.paint m.e).bundle X
  B := (M.paint m.e).bundle Y
  x := m.d.bridge _
  y := m.d.bridge _
  f l := B.R.ng.map (g (D.U.pose i l))
  g := (M.paint m.e).arr f

end Dock

namespace Mosaic
variable (M : Mosaic T n) {X Y : B.R.N} {i : Fin n} (e : T.Active i)

abbrev loss (f : M.S.A X Y) :=
  (((M.paint e).bundle X).domain ((M.paint e).bundle Y) ((M.paint e).arr f)).quot

end Mosaic

end OAI.NumberTheory.Langlands.HeckeLFunctions
