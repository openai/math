module

public import OAI.NumberTheory.Langlands.WireSys.WireBasic
public import OAI.NumberTheory.Langlands.PP.Mark
public import OAI.NumberTheory.Langlands.Trial

/-!
# Readings of a window

Packages a target (often a chamber) and a reading there of predicates
and depth markers. The trial length is the numerical observable of
the reading.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac

variable {C : Ac.{0}} [Tensor C]

/-- Window reading, without specifying window parameters. -/
structure WinRead (S : WireSys C) extends RankPP C where
  ten : TensorPP toRawPP
  sp : ∀ {X}, S.pred X → toRankPP.pred X
  mark : ℝ → toPP.Mark

namespace WinRead

variable {S : WireSys C} (p : WinRead S)

/-- Basic laws at duration d (clamped to nonnegative). -/
structure Good (d : ℝ) : Prop where
  sp_top {X} : p.sp (⊤ : S.pred X) = ⊤
  inc {X Y} (f : Mor X Y) {x y} : S.map f x ≤ y → p.map f (p.sp x) ≤ p.sp y
  rk_sp {X} (x : S.pred X) : rk (p.sp x) = max d 0 * rk x
  sp_cyl (Y) {X} (x : S.pred X) :
    p.sp (S.ten.cyl Y x) = p.ten.cyl Y (p.sp x)
  rk_cyl (Y) {X} (x : p.pred X) : rk (p.ten.cyl Y x) = rk x * S.mass Y
  cyl_mark (t : ℝ) (X Y) : p.ten.cyl Y (p.mark t X) = p.mark t (X ⊗ₒ Y)
  anti : Antitone p.mark
  rk_mark (t : ℝ) (X) :
    rk (p.mark t X) = max (max d 0 - max t 0) 0 * S.mass X

universe u w

variable {V : C → Type u} {I : Type w} {X : C}

/-- Run a PP trial. -/
def trial (t : PPTrial V I X) (x : ∀ {Y}, V Y → S.pred Y)
    (a : I → ℝ) : p.pred X :=
  t.read (fun j => p.sp (x j)) (fun j => p.mark (a j) _)

def val (t : PPTrial V I X) (x : ∀ {Y}, V Y → S.pred Y)
    (a : I → ℝ) : ℝ :=
  rk (p.trial t x a)

/-- Agreement on all trials (Type 0 suffices). -/
def Same (q : WinRead S) : Prop :=
  ∀ {V : C → Type} {I : Type} {X : C}
    (t : PPTrial V I X) (x : ∀ {Y}, V Y → S.pred Y) (a : I → ℝ),
    p.val t x a = q.val t x a

end WinRead
end OAI.NumberTheory.Langlands.FundamentalCurve
