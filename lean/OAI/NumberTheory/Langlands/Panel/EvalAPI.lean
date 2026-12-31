module

public import OAI.NumberTheory.Langlands.EvalDefs
public import OAI.NumberTheory.Langlands.Panel.PanelBook
public import OAI.NumberTheory.Langlands.Grading.Grade

/-!
# Finite-stage evaluation API
-/

@[expose] public section
noncomputable section

/-!
## Finite evaluation rules

Basic interface for using `P.eval L x` with layouts of small defect. Error parameter
`η` paid for defects at most `η⁴`, cf. `Layout.Fine`.

Use `[Panel.EvalAPI]` and dot notation, e.g.
`P.evalSpec.refines hL hM hr hx`. Other modules for the prefix rule,
isos and grading, ultralimits.
-/

namespace OAI.NumberTheory.Langlands.Panel

variable {Ω : Type}
variable {C D : Ac.{0}} [Abel C] [Measured C] [LengthComplete C] [Abel D] [Measured D]
  [LengthComplete D]

variable [Finite Ω] [Nonempty Ω]

structure EvalSpec (P : Panel Ω C D) : Prop where
  map {X : C} {ι κ : Type} [Finite ι] [Finite κ]
      (L : Layout X ι) (f : ι → κ) (x : κ → BookPoint Ω) :
      P.eval (L.map f) x = P.eval L (x ∘ f)
  split_const {X : C} {ι : Type} [Finite ι] (S : Split X ι) (x : BookPoint Ω) :
      P.eval S.layout (fun _ => x) = P.book X x
  zero {X : C} {ι : Type} [Finite ι] (L : Layout X ι)
      {x : ι → BookPoint Ω} (h : ∀ i, P.book (L.split.block i).obj (x i) = 0) :
      P.eval L x = 0
  dilate_eq {X : C} {ι : Type} [Finite ι] (L : Layout X ι)
      {x y : ι → BookPoint Ω} {t : ℝ}
      (h : ∀ i, dilate t (P.book (L.split.block i).obj (x i)) =
        P.book (L.split.block i).obj (y i)) :
      dilate t (P.eval L x) = P.eval L y

  mix_ge {X : C} {ι : Type} [Finite ι] (S : Split X ι) (x : ι → BookPoint Ω) (t : ℝ) :
      (P.mix S x).ge t = ⨆ i, P.J.sub (S.block i) ⊓ P.slice X (x i) t
  split {X : C} {ι : Type} [Finite ι] (S : Split X ι) (x : ι → BookPoint Ω) :
      P.eval S.layout x = P.mix S x
  mix_dist_add {X : C} {ι : Type} [Fintype ι] (S : Split X ι)
      (x y z w : ι → BookPoint Ω) :
      dist (coneAdd (P.mix S x) (P.mix S y)) (coneAdd (P.mix S z) (P.mix S w)) ^ 2 =
        ∑ i, dist (coneAdd (P.book (S.block i).obj (x i)) (P.book (S.block i).obj (y i)))
          (coneAdd (P.book (S.block i).obj (z i)) (P.book (S.block i).obj (w i))) ^ 2
  mix_pair {X : C} {ι : Type} [Fintype ι] (S : Split X ι)
      (x y : ι → BookPoint Ω) :
      pairing (P.mix S x) (P.mix S y) =
        ∑ i, pairing (P.book (S.block i).obj (x i)) (P.book (S.block i).obj (y i))
  ge_eval {X : C} {ι : Type} [Finite ι] (L : Layout X ι) (x : ι → BookPoint Ω) (t : ℝ) :
      let K := (P.mix L.split x).thickness / (L.defect (len C)).sqrt.sqrt
      let slice := (P.J.relMap L.pack).push ((P.mix L.split x).ge t)
      (P.eval L x).ge t = if L.defect (len C) = 0 then slice
        else if t ≤ -K then ⊤ else if t ≤ K then slice else ⊥
  thin {X : C} {ι : Type} [Finite ι] {η : ℝ} {L : Layout X ι}
      (hL : L.Fine η) {A : ℝ} {x : ι → BookPoint Ω} (hx : P.Calm x A) :
      (P.eval L x).Thin (1000 * A)
  refines {X : C} {ι : Type} [Finite ι] {η : ℝ} {L : Layout X ι}
      {κ : Type} [Finite κ] {M : Layout X κ} {f : ι → κ}
      (hL : L.Fine η) (hM : M.Fine η) (hr : L.Refines (len C) M f (η ^ 4))
      {A : ℝ} {x : κ → BookPoint Ω} (hx : P.Calm x A) :
      dist (P.eval L (x ∘ f)) (P.eval M x) ≤ evalConst * η * A
  dist_error {X : C} {ι : Type} [Fintype ι] {η : ℝ} {L : Layout X ι}
      (hL : L.Fine η) {A : ℝ} {x y : ι → BookPoint Ω} (hx : P.Calm x A) (hy : P.Calm y A) :
      |dist (P.eval L x) (P.eval L y)
        - Real.sqrt (∑ i, dist (P.book (L.split.block i).obj (x i))
          (P.book (L.split.block i).obj (y i)) ^ 2)| ≤ evalConst * η * A
  pair_error {X : C} {ι : Type} [Fintype ι] {η : ℝ} {L : Layout X ι}
      (hL : L.Fine η) {A B : ℝ} {x y : ι → BookPoint Ω} (hx : P.Calm x A) (hy : P.Calm y B) :
      |pairing (P.eval L x) (P.eval L y)
        - ∑ i, pairing (P.book (L.split.block i).obj (x i))
            (P.book (L.split.block i).obj (y i))| ≤ evalConst * η * A * B
  add_error {X : C} {ι : Type} [Fintype ι] {η : ℝ} {L : Layout X ι}
      (hL : L.Fine η) {A : ℝ} {x y z : ι → BookPoint Ω}
      (hx : P.Calm x A) (hy : P.Calm y A) (hz : P.Calm z A) :
      |dist (coneAdd (P.eval L x) (P.eval L y)) (P.eval L z)
        - Real.sqrt (∑ i, dist (coneAdd (P.book (L.split.block i).obj (x i))
            (P.book (L.split.block i).obj (y i)))
          (P.book (L.split.block i).obj (z i)) ^ 2)| ≤ evalConst * η * A

class EvalAPI : Prop where
  spec {Ω : Type} [Finite Ω] [Nonempty Ω] {C D : Ac.{0}}
    [Abel C] [Measured C] [LengthComplete C] [Abel D] [Measured D] [LengthComplete D]
    (P : Panel Ω C D) : P.EvalSpec

theorem evalSpec [EvalAPI] (P : Panel Ω C D) : P.EvalSpec :=
  EvalAPI.spec P

end OAI.NumberTheory.Langlands.Panel

/-!
## Prefix estimate for evaluations on differing layouts

`x i` is a family of book points on layout `M i`; common reference points `r i`
on shared pages `p` (layout `L`). Hypotheses:
* after adding some common steep points `u`, locally `x i + u ≈ r i + u`;
* `y = ∑ i, r i` satisfies `y ≈ β•u`, β nonnegative;
* layouts of small defect, refining the layout of the reference pages.

Conclusion: on pairing with anything, the sum for `x i` is at most the pairing
for `y` plus a fee. **Independent** of the norm of the steep points; note zero
target is allowed.

This lemma is used to replace some prefix gradings and equality arguments in P7.
-/

namespace OAI.NumberTheory.Langlands.Panel

class PrefixAPI : Prop where
  support {Ω : Type} [Finite Ω] [Nonempty Ω] {C D : Ac.{0}}
    [Abel C] [Measured C] [LengthComplete C] [Abel D] [Measured D] [LengthComplete D] {X : C}
    (P : Panel Ω C D) {η A δ : ℝ}
    {ι ι₀ : Type} [Fintype ι] [Finite ι₀] {κ : ι → Type} [∀ i, Finite (κ i)]
    {σ : ι₀ → Type} [∀ j, Fintype (σ j)]
    {L : Layout X ι₀} {M : ∀ i, Layout X (κ i)} {f : ∀ i, κ i → ι₀}
    (p : ∀ j, Page Ω (σ j))
    (y : ∀ j, σ j → ℝ)
    (r : ι → ∀ j, σ j → ℝ)
    (u : ∀ j, σ j → ℝ)
    {x : ∀ i, κ i → BookPoint Ω}
    {β : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ) (hβ : 0 ≤ β)
    (hL : L.Fine (η ^ 2))
    (hM : ∀ i, (M i).Fine (η ^ 2))
    (href : ∀ i, (M i).Refines (len C) L (f i) (η ^ 8))
    (hy : P.Calm (fun j => (p j).point (y j)) A)
    (hr : ∀ i, P.Calm (fun j => (p j).point (r i j)) A)
    (hx : ∀ i, P.Calm (x i) A)
    (hsum : ∀ j, ∑ i, r i j = y j)
    (hu : ∀ j, P.amp ((p j).point (y j - β • u j)) ≤ δ)
    (hadd : ∀ i (a : κ i) (X' : C),
      dist (coneAdd (P.book X' (x i a))
        (P.book X' ((p (f i a)).point (u (f i a)))))
        (P.book X' ((p (f i a)).point (r i (f i a) + u (f i a))))
        ≤ δ * Real.sqrt (len C X'))
    (z : Score2 (Sb (P.J X))) :
    ∑ i, pairing (P.eval (M i) (x i)) z ≤
      pairing (P.eval L (fun j => (p j).point (y j))) z +
        evalConst * (Fintype.card ι + 1 : ℝ) * (δ + η * A) * dist z 0

end OAI.NumberTheory.Langlands.Panel


namespace OAI.NumberTheory.Langlands.Panel

/-- Central flags transport under copied layouts.

Here `hz` says precisely that z is the image score by `P.exactJ.gradingMap G`:
the displayed sup is the associated-graded cut. -/
class CopyAPI : Prop where
  error {Ω : Type} [Finite Ω] [Nonempty Ω] {C D : Ac.{0}}
    [Abel C] [Measured C] [LengthComplete C] [Abel D] [Measured D] [LengthComplete D]
    {X Y : C} (P : Panel Ω C D)
    {ι κ : Type} [Finite ι] [Fintype κ] [LinearOrder κ]
    (G : Grading X Y κ)
    {η A : ℝ} {L : Layout X ι} {M : Layout Y ι} {x : ι → BookPoint Ω}
    (hL : L.Fine η) (hM : M.Fine η) (hc : G.Copies (len C) L M (η ^ 4))
    (hx : P.Calm x A)
    {z : Score2 (Sb (P.J Y))}
    (hz : ∀ t, z.ge t = Finset.univ.sup fun i =>
      (P.J.relMap (G.cut i)).push ((P.eval L x).ge t)) :
    dist z (P.eval M x) ≤ evalConst * η * A

end OAI.NumberTheory.Langlands.Panel
