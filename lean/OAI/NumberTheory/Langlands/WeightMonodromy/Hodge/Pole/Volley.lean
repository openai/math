module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Movement
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Extraction

/-!
# Firing a volley

Same two-template game for weighted and effectivity.
Column blocks indexed by I carry common scalar widgets W (the substitution
before a final projection). Two shots: analytic denominator and numerator
matrix for each block. The first shot has no defect; the second hits a
single block at center while still on target everywhere else.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands.FF ArithmeticGeometry.Langlands.Sen.CC Filter

variable {p : ℕ} [Fact p.Prime]

def ρ (B : Blocks p) : AbsGal ℚ →* Matrix B.X B.X (AinfC p) :=
  (trialRules p).ι.mapMatrix.toMonoidHom.comp B.ρ

abbrev here (g : Gp p) : AbsGal ℚ := (localPlace p).galMap g

def ρQ (B : Blocks p) : Gp p →* Matrix B.X B.X ℚ_[p] :=
  B.ρQ.comp (localPlace p).galMap.toMonoidHom

abbrev short (s : Stage) (ε : ℝ) (z : AinfC p) : Prop := (trialRules p).short s ε z

def Close (s : Stage) (a : Side) (z z' : AinfC p) : Prop :=
  (trialRules p).tiny s 0 a (z - z')

def Near (s : Stage) (a : Side) {U V : Type} (m n : Matrix U V (AinfC p)) : Prop :=
  ∀ i j, Close s a (m i j) (n i j)

abbrev feeY (s : Stage) := s.b - s.ky

variable {s : Stage} {J : ℕ} {I : Type}

structure Shot (B : Blocks p) (D : Scene p s J)
    (d : ℕ) (W : I → AinfC p) where
  α : AinfC p
  y : D.drift.T.X → AinfC p
  x : D.drift.T.X → I → Matrix B.X B.X (AinfC p)
  err : I → Matrix B.X B.X (AinfC p)
  analyticY : D.drift.T.AinfFn y
  analyticX (i j k) : D.drift.T.AinfFn (fun z => x z i j k)
  terminal (t : D.trial.U) (i : I) :
    Near s .terminal (x t i) ((y t * W i) • ρ B (here (D.trial.gt t)))
  centerY : Close s .center (y D.trial.c) (p ^ feeY s * α)
  centerX (i : I) :
    Near s .center (x D.trial.c i)
      (((p ^ feeY s * α * W i) • ρ B (here D.trial.gc)) +
        (p : AinfC p) ^ (s.b-d) • (err i * ρ B (here D.trial.gc)))

structure Volley (B : Blocks p) (s : Stage) (ε : ℝ)
    (d : ℕ) (W : I → AinfC p) (a : I) (i : B.X) where
  J : ℕ
  scene : Scene p s J
  first : Shot B scene d W
  second : Shot B scene d W
  anchor : short s ε first.α
  clean : ∀ j, first.err j = 0
  hit : ∃ k, short s ε (second.err a i k)
  miss : ∀ j, j ≠ a → second.err j = 0

/-! ## Plan -/

/-- Order n, widget t^r, extra vertical offset v. -/
structure Column where
  n : ℕ
  r : ℕ
  v : ℕ

/-- Widget fee, before any pad. -/
def Column.fee (c : Column) (s : Stage) : ℕ := (c.r+c.v)*s.m

/-- Center-depth contribution per m. -/
def Column.price (c : Column) (J : ℕ) : ℕ := c.r+c.v+c.n*(J-1)

variable [Theory]

def Widget [WittData] (s : Stage) (k : ℕ) (c : Column) (z : AinfC p) : Prop :=
  Rep s .terminal z (p ^ (c.fee s + k) * T p ^ c.r)

/-- Sufficient conditions to hit column a.
Precision Km, suffix lm, saving up to gm. -/
structure Plan {B : Blocks p} {b : Band p} (F : Frame b B.X)
    (K l J : ℕ) (g : ℝ) (C : I → Column) (P R : Template p B.X) (a : I) : Prop where
  speed : 2 ≤ J
  first_weight : P.w.slope ≤ l
  second_weight : R.w.slope ≤ l
  first (i : I) : ∃ N, P.Cancels F (C i).r (C i).n N ∧ K ≤ (N+1)*(J-1)
  second (i : I) : ∃ N, R.Cancels F (C i).r (C i).n N ∧ (C i).n*J ≤ (N+1)*(J-1)
  budget : (C a).price J + l + g ≤ K
  gain (i : I) : R.w.slope + (C i).r + g ≤ (C i).n
  cheapest (i : I) : i ≠ a → (C a).price J + g ≤ (C i).price J

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
