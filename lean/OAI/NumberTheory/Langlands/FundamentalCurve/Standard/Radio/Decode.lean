module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio.Thread
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio.Color
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio.Clear

/-!
# The recipe
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio

open CategoryTheory Sites Shape

open Forms Monitor
open scoped ComplexConjugate

variable {k : Type} [Field k] {T : Type} [Fintype T] [DecidableEq T]
variable {i : Type} [Fintype i] [DecidableEq i] {D : Clock k} {I J : Cof}

/-- Recover markings and decorations on an open of the complete curve,
using the same numbering as in the standard-curve construction. -/
abbrev script (D : Clock k) (I) : Deco.Family (D.clear I).site :=
  (D.marks I I.enumerate).native True

/-- First input after the curve-with-flow itself: identification of the
field cover at I. This gives its unique time lift too. As throughout, no
need to transport the field labels unless they are being used; e.g. in
continuity, just the time-linearized bundle is used. -/
abbrev Port (D : Clock k) (I) (T) := Sheet (D.clear I).floor T

abbrev shift (d : Earlier J I) (P : Port D I T) : Port D J T := P.view (D.step d).below

/-- The only additional finite-cover data needed: the polarity on a pointed
fiber above the field sheet, read by the Galois marking. -/
abbrev Ink (F : Type) [Field F] (P : Port D I T) :=
  ∀ J, ∀ d : Earlier J I, Color F (D.clear J) (shift d P)

/-- Read the continuity and eigenmeasure from the linearized field bundle
on the open curve. No sign or pointing data yet. -/
abbrev listen [Points k] {P : Port D I T} (B : SheetBundle P i) (c : Prop) (a : ℝ → ℕ) :=
  Sample (D.clear I).deck (script D I) B.flat c a

variable [Points k] {F : Type} [Field F] [NumberField F] {P : Port D I T}
variable (B : SheetBundle P i)

abbrev wrap (d : Earlier J I) (A : Tint (shift d P)) : SheetBundle (shift d P) i :=
  Canvas.lamp (transport (D.step d).below B) A.line

/-- Choose any further deletion J and polarized double cover with the requested
sign on the pointed fiber, and its lift of time. Use this second input too
for the numerical decoding: the bundle on the pulled field cover obtained by
pullback and tensoring with the resulting odd line. -/
def Reads (μ : Ink F P) (v : FinPlace F) (roots : Multiset ℂ) : Prop :=
  (∃ J d A, Flash (μ J d) (Reading.sign v) A) ∧
  ∃ c a, listen B c a ∧ ∀ J d A, Flash (μ J d) (Reading.sign v) A →
    ∃ c b, listen (wrap B d A) c b ∧ (Reading.decode v a b).map conj = roots

theorem Reads.unique {μ : Ink F P} {v} {r s : Multiset ℂ}
    (h : Reads B μ v r) (g : Reads B μ v s) : r = s := by
  obtain ⟨⟨J,d,A,l⟩,c,a,p,t⟩ := h
  obtain ⟨-,c',a',p',t'⟩ := g
  obtain ⟨_,_,q,rfl⟩ := t _ _ _ l
  obtain ⟨_,_,q',rfl⟩ := t' _ _ _ l
  rw [(p.unique p').2,(q.unique q').2]

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio
