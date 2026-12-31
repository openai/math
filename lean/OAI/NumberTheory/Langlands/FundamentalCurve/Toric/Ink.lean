module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Press
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSCallFn
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Fair

/-!
# Gaussian reading API at finite precision
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link Real
open scoped Ac Reg

variable {R : Arith} [Coherent R] [NeutralTensor R] {T : Press R}
section
variable {X : Reg R}

structure Pen where
  cap : ℝ
  mesh : ℝ
  pos : 0 < cap
  fine : 0 < mesh

/-- Simple free centered. -/
structure BS.Clean (F : BS X) : Prop where
  free : F.Free
  simple : F.Simple
  mean : F.mean = 0

def BS.Capped (F : BS X) (a : ℝ) : Prop := F.s.InRange (-a) a

end

/-- Error relative to ideal infinitary readout, and finite precision readings. -/
structure Ink (T : Press R) where
  w : ℝ
  err {A B : Type} {X} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    (p : Leaf T A X) (f : A → B) (F : BS X) : ℝ
  scan {A B : Type} {X} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    (p : Leaf T A X) (f : A → B) (pen : Pen) : BS X

namespace Ink
variable (i : Ink T)

/-- Finite Gaussian behavior and naturality. -/
class Good : Prop where
  pos : 0 < i.w
  clean_scan {A B X} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    (p : Leaf T A X) (f : A → B) (pen) : (i.scan p f pen).Clean
  capped_scan {A B X} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    (p : Leaf T A X) (f : A → B) (pen) : (i.scan p f pen).Capped pen.cap
  mv_scan {A B C X Y} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    [Finite C] [Nonempty C] (p : Leaf T A X) (q : Leaf T B Y) (f : A → C)
    (pen) (e : A ≃ B) :
    (i.scan p f pen).mv (p.go q e) = i.scan q (fun b => f (e.symm b)) pen
  scan_tensor_zero {A B C X Y} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    [Finite C] [Nonempty C] (p : Leaf T A X) (q : Leaf T B Y) (f : A → C)
    (pen) :
    i.scan p f pen ⊗ₛ 0 = i.scan (p ⊗ₚ q) (fun a => f a.1) pen
  opposite_scan {A B X} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    (p : Leaf T A X) (f : A → B) (pen) :
    ∃ F : BS X, F.Clean ∧ i.scan p f pen + F = 0
  err_zero {A B X} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    (p : Leaf T A X) {f : A → B} :
    Fair f → i.err p f 0 = √(volumeRate i.w B)
  err_triangle {A B X} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    (p : Leaf T A X) (f : A → B) (F G : BS X) :
    i.err p f F ≤ i.err p f G + G.d F
  err_mv {A B C X Y} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    [Finite C] [Nonempty C] (p : Leaf T A X) (q : Leaf T B Y) (f : B → C) (F)
    (e : A ≃ B) :
    i.err q f (BS.mv F (p.go q e)) = i.err p (fun a => f (e a)) F
  err_tensor {A B C D X Y} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    [Finite C] [Nonempty C] [Finite D] [Nonempty D]
    (p : Leaf T A X) (q : Leaf T B Y) {f : A → C} {g : B → D} (F G) :
    Fair f → Fair g →
    i.err (p ⊗ₚ q) (Prod.map f g) (F ⊗ₛ G) ≤ i.err p f F + i.err q g G
  d_le_err {A B C X} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    [Finite C] [Nonempty C] (p : Leaf T A X) {f : A → B} {g : A → C} (F G : BS X) :
    Fair f → Fair g →
    F.d G ≤ fuzz i.w f g + (i.err p f F + i.err p g G)
  err_scan {A B X} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    (p : Leaf T A X) (f : A → B) (pen : Pen) {a : ℝ} :
    0 < a → volumeRate i.w B * a ≤ pen.cap →
    i.err p f (i.scan p f pen) ≤ pen.mesh + (4/a)*exp (-a*pen.cap/4)
  call_scan {A B C X} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    [Finite C] [Nonempty C] (p : Leaf T A X) {f : A → B} {g : A → C} (pen : Pen)
    (a : ℝ) {t : ℝ} :
    Fair f → Fair g →
    1 ≤ a → 4*pen.mesh ≤ t → (fuzz i.w f g)^2 * a ≤ t/2 →
    (i.scan p f pen).call (i.scan p g pen) t ≤ exp (-a*t/4)

export Good (pos clean_scan capped_scan mv_scan scan_tensor_zero opposite_scan
  err_zero err_triangle err_mv err_tensor d_le_err err_scan call_scan)

end Ink

def Writers (R : Arith) [Coherent R] [NeutralTensor R] :=
  ∀ w : ℝ, 0 < w → ∃ (T : Press R) (i : Ink T), i.Good ∧ i.w = w
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
