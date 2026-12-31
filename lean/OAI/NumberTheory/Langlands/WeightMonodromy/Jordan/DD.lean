module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Board
public import OAI.NumberTheory.Langlands.Grading.Grade

/-!
# Two-scale incidence output

Layout formulation of P7 Jordan FS:entropy:DD, keeping only features for
the Jordan estimates and two-place comparison. In particular we do not
require block *masses*, just the refinement and support condition.
Finite-stage version with error budgets.

`DD`:
* arenas X0 → X1 → X2 → X3 → X3, arrows grading, the last horizontal;
* basic incidence at arena 0;
* high-vertex layouts to arena 1 (small scale) or 2 (large);
* critical orbit matching there;
* later orbit layouts further to arena 3;
* later orbit matching there;
* low vertex agreement across scales at arena 0;
* horizontal copying at arena 3.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

variable {C : Ac} [Abel C]

/-- A grading with unspecified index type. -/
structure Move (X Y : C) where
  ι : Type
  [fintype : Fintype ι]
  [order : LinearOrder ι]
  gr : Grading X Y ι

attribute [instance] Move.fintype Move.order

/-- A batch of high vertex layouts. -/
structure Highs (ℓ : Length C ℝ) (X : C) (b : Board) (ε : ℝ) where
  high (h) : Layout X (b.H h)
  defect (h) : (high h).defect ℓ ≤ ε

/-- A batch of later orbit layouts. -/
structure Lates (ℓ : Length C ℝ) (X : C) (b : Board) (ε : ℝ) where
  orbit (h) : b.Late h → Layout X (b.O h)
  defect (h) (hh : b.Late h) : (orbit h hh).defect ℓ ≤ ε

/-- Basic incidence. -/
structure Scene (ℓ : Length C ℝ) (X : C) (b : Board) (ε : ℝ) extends Highs ℓ X b ε where
  low (l) : Layout X (b.L l)
  defect_low (l) : (low l).defect ℓ ≤ ε
  edge (l h) : Layout X (b.Edges l h)
  defect_edge (l h) : (edge l h).defect ℓ ≤ ε
  left (l h) : (edge l h).Refines ℓ (low l) (fun p => p.1.1) ε
  right (l h) : (edge l h).Refines ℓ (high h) (fun p => p.1.2) ε

variable {ℓ : Length C ℝ} {b s : Board} {X Y : C} {ε : ℝ}

def Highs.group (a : Highs ℓ X b ε) (h : b.High) : Layout X (b.O h) :=
  (a.high h).map (b.orb h)

def Highs.lates (a : Highs ℓ X b ε) : Lates ℓ X b ε where
  orbit h _ := a.group h
  defect h _ := a.defect h

def Highs.Matched (a : Highs ℓ X b ε) : Prop :=
  ∀ (h h') (_ : ¬ b.Late h) (_ : ¬ b.Late h') (f), b.Match h h' f →
    (a.group h).Refines ℓ (a.group h') f ε

def Lates.Matched (a : Lates ℓ X b ε) : Prop :=
  ∀ (h h') (hh : b.Late h) (hh' : b.Late h') (f), b.Match h h' f →
    (a.orbit h hh).Refines ℓ (a.orbit h' hh') f ε

def Move.OnHighs (m : Move X Y) (a : Highs ℓ X b ε) (a' : Highs ℓ Y b ε) : Prop :=
  ∀ h, m.gr.Copies ℓ (a.high h) (a'.high h) ε

def Move.OnLates (m : Move X Y) (a : Lates ℓ X b ε) (a' : Lates ℓ Y b ε) : Prop :=
  ∀ (h) (hh : b.Late h), m.gr.Copies ℓ (a.orbit h hh) (a'.orbit h hh) ε

structure DD (ℓ : Length C ℝ) (link : Link s b) (εs εb : ℝ) where
  X0 : C
  X1 : C
  X2 : C
  X3 : C
  g1 : Move X0 X1
  g2 : Move X1 X2
  g3 : Move X2 X3
  gh : Move X3 X3
  len0 : ℓ X0 = 1
  len1 : ℓ X1 = 1
  len2 : ℓ X2 = 1
  len3 : ℓ X3 = 1
  s0 : Scene ℓ X0 s εs
  s1 : Highs ℓ X1 s εs
  s2 : Lates ℓ X2 s εs
  s3 : Lates ℓ X3 s εs
  copy_s1 : g1.OnHighs s0.toHighs s1
  match_s1 : s1.Matched
  copy_s2 : g2.OnLates s1.lates s2
  copy_s3 : g3.OnLates s2 s3
  match_s3 : s3.Matched
  copy_sh : gh.OnLates s3 s3
  b0 : Scene ℓ X0 b εb
  b1 : Highs ℓ X1 b εb
  b2 : Highs ℓ X2 b εb
  b3 : Lates ℓ X3 b εb
  copy_b1 : g1.OnHighs b0.toHighs b1
  copy_b2 : g2.OnHighs b1 b2
  match_b2 : b2.Matched
  copy_b3 : g3.OnLates b2.lates b3
  match_b3 : b3.Matched
  common_low (l l') (f) : link.MatchLow l l' f → (b0.low l).Refines ℓ (s0.low l') f εs
  horizontal (h h') (hh : b.Late h) (hh' : s.Late h') (f) : link.MatchLate h h' f →
    gh.gr.Copies ℓ ((b3.orbit h hh).map f) (s3.orbit h' hh') εs

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
