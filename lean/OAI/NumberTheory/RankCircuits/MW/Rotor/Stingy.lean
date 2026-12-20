/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Rotor.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Rotor

open NSA Growth HX HX.Obj Square Cabinet
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} (R : Rotor C S)

/-- Restate via `Scale.v` for triggering. -/
theorem client
    (R : Rotor C S) : R.b.v ≼ₐ[S.r.v] 1 ∧ R.b < S.r := by trop only [R.below]
namespace Hints
attribute [scoped trop_trigger Scale.v] client
end Hints
open scoped Hints

variable (x : C.Loop)

/-- Leakage tiny at a prescribed size. -/
structure Stingy (F : S.V.Flag) (size : C.G.R) : Prop where
  one : 1 ≤ size
  mod : size ≼ₐ[S.D.r] 1
  rest : C.Rest S.s F S.r S.k.f
  tiny (b : Bool) : size * C.fee S.s F (C.basic x b) ≺ₐ[R.B] 1

theorem pulse_eq (b : Bool) (F : S.V.Flag) :
    R.pulse x b F = R.p * C.fee S.s F (C.basic x b) := rfl

variable {R x} {F : S.V.Flag} {c : ℝˢ} {w : C.G.R}

theorem Ready.stingy (h : R.Ready x F) (f : F.box c) (k : R.Cap c)
    (o : 1 ≤ w) (e : w ≺ₐ[R.B] R.p) : R.Stingy x F w where
  one := o
  mod := by rtrop only [e,R.high]
  rest := rest S k.1 (by trop only [k.2,R.below]) f (by rtrop only [h.height])
  tiny b := by
    have p := h.pulse b
    rw [pulse_eq] at p
    trop -triggers only [p,e]


theorem Ready.still (h : R.Ready x F) (f : F.box c) (k : R.Cap c) : R.Stingy x F 1 :=
  h.stingy f k le_rfl R.high.2.1

theorem Stingy.move (h : R.Stingy x F w) {u : C.Line} (a : C.Works u) :
    R.Stingy x ((C.play S.s u).move F) w where
  one := h.one
  mod := h.mod
  rest := h.rest.move a
  tiny b := by rw [fee_move S.live a (C.quiet_basic _ _ _)]; exact h.tiny b

theorem Stingy.fee (h : R.Stingy x F w) (b : Bool) :
    C.fee S.s F (C.basic x b) ≺ₐ[R.B] 1 := by trop -triggers only [h.tiny b,h.one]

theorem Stingy.pulse (h : R.Stingy x F w) (b : Bool) :
    R.pulse x b F ≺ₐ[R.B] R.p := by
  rw [pulse_eq]; trop -triggers only [h.fee b,R.pos]

/-- Given hyperdegrees use `w.val` in hypothesis for convenient `rtrop`. -/
theorem Stingy.unary (h : R.Stingy x F w)
    {n : ℕˢ} {u} (a : C.Unary x n u) (q : C.Quiet S.k.f u)
    (d : (n:ℝˢ) ≼ₐ[R.b.v] w.val) :
    C.fee S.s F u ≺ₐ[R.B] 1 := by

  have m : S.r.Mod n := by rtrop only [d,h.mod,h.one,R.below]
  rtrop only [C.nn S.s F u,h.rest.unary m a q,h.tiny false,h.one,h.fee true,d,m]

theorem Stingy.compare (h : R.Stingy x F w)
    {a b : Card C.E} {n n' : ℕˢ} {z}
    (ra : Ratio n z a) (rb : Ratio n' z b)
    (pa : C.Quiet S.k.f (C.draw x a)) (pb : C.Quiet S.k.f (C.draw x b))
    (d : (n:ℝˢ) ≼ₐ[R.b.v] w.val) (e : (n':ℝˢ) ≼ₐ[R.b.v] w.val) :
    ((C.play S.s (C.draw x a)).move F).d₁ ((C.play S.s (C.draw x b)).move F) /
      S.V.dim ≺ₐ[R.B] 1 := by
  rw [fee_div S.live ⟨pa.mono h.rest.gap.2,ra.bright _⟩ ⟨pb.mono h.rest.gap.2,rb.bright _⟩]
  have r := ra.div rb
  rw [show z-z=0 by standardize; simp] at r
  have u := r.unary (n:=n+n') (by standardize; norm_num; omega) x
  rw [show C.draw x (a/b) = C.draw x a / C.draw x b by standardize; rfl] at u
  have c : ((n+n':ℕˢ):ℝˢ) = (n:ℝˢ) + n' := by standardize; simp
  have f := h.unary u (pa.div pb) (by trop -triggers only [d,e,c])
  trop -triggers only [f]
