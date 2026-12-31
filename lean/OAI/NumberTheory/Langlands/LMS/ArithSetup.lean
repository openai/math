module

public import OAI.NumberTheory.Langlands.BTBasic
public import OAI.NumberTheory.Langlands.LMS.Solar.Sun
public import OAI.NumberTheory.Langlands.EN.CostDefs

/-!
# Arithmetic minimization on rows

The points here are *ambient*, e.g. on an arithmetic bundle the full cone
of generic flags. We work in probability units.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

open EN (RefSite RefSpec)

/-- Data for minimization on a family of rows, with place index `V`.
Good-height properties assumed only on designated neutral rows. -/
structure ArithSetup (C : Ac.{0}) [Tensor C] [Rows C] (V : Type) where
  G : LMS C
  L : V → LMS C
  sun (v : V) : Solar G (L v)
  wt : V → ℝ
  height {A : Row C} : G A → EReal
  Neutral : Row C → Prop

namespace ArithSetup

variable {C : Ac} [Tensor C] [Rows C] {V : Type} (D : ArithSetup C V)

abbrev system : RefSite V → LMS C
  | .gen => D.G
  | .loc v => D.L v

def sunAt : (s : RefSite V) → Solar D.G (D.system s)
  | .gen => .refl D.G
  | .loc v => D.sun v

def sunMap (A : Row C) (s : RefSite V) : EN.SunMap (D.G A) (D.system s A) :=
  (D.sunAt s).sunMap A

variable {A B : Row C}

abbrev Refs (S : RefSpec V) (A : Row C) := (i : S.ι) → D.system (S.site i) A

def cost (S : RefSpec V) (z : D.Refs S A) : D.G A → EReal :=
  EN.augCost D.height (D.sunMap A) S z

def minimizer (S : RefSpec V) (z : D.Refs S A) : D.G A :=
  EN.hn (D.cost S z)

/-- The standard height package on all neutral rows. -/
structure Good : Prop where
  cone : Cone D.G
  pure : Pure D.G
  neutral_mul {A B : Row C} : D.Neutral A → D.Neutral B → D.Neutral (A * B)
  goodHeight {A : Row C} : D.Neutral A → EN.GoodHeight D.wt D.height (D.sunMap A)
  height_act {A B : Row C} : D.Neutral A → D.Neutral B → ∀ (e : A.Iso B) (x : D.G A),
    D.height (D.G.act e x) = D.height x
  height_shift {A : Row C} : D.Neutral A → ∀ (x : D.G A) (t : ℝ),
    D.height (shift x t) = D.height x
  height_mul {A B : Row C} : D.Neutral A → D.Neutral B → ∀ (x : D.G A) (y : D.G B),
    D.height (D.G.mul x y) = D.height x + D.height y

/-- Theorems about minimization used by selection. -/
structure Theory : Prop extends Good D where
  rk_minimizer {A : Row C} : D.Neutral A → ∀ {S : RefSpec V}, S.Valid D.wt →
    ∀ (z : D.Refs S A), rk (D.minimizer S z) = ∑ i, S.w i * rk (z i)
  minimizer_act {A B : Row C} : D.Neutral A → D.Neutral B →
    ∀ (e : A.Iso B) {S : RefSpec V}, S.Valid D.wt → ∀ (z : D.Refs S A),
    D.minimizer S (fun i => (D.system _).act e (z i)) =
      D.G.act e (D.minimizer S z)
  minimizer_mul {A B : Row C} : D.Neutral A → D.Neutral B →
    ∀ {S : RefSpec V}, S.Valid D.wt → ∀ (z : D.Refs S A) (z' : D.Refs S B),
    (∀ i, rk (z i) = 0) → (∀ i, rk (z' i) = 0) →
    D.minimizer S (fun i => (D.system _).mul (z i) (z' i)) =
      D.G.mul (D.minimizer S z) (D.minimizer S z')
  minimizer_tail {A : Row C} : D.Neutral A → ∀ {S : RefSpec V}, S.Valid D.wt →
    ∀ (z : D.Refs S A) {s t : ℝ}, 0 ≤ s → s * ∑ i, S.w i ≤ t →
    dist (D.minimizer S z) (chop 0 (D.minimizer S z) t) ≤
      2 * ∑ i, S.w i * dist (z i) (chop 0 (z i) s)

end ArithSetup
end OAI.NumberTheory.Langlands.LMS
