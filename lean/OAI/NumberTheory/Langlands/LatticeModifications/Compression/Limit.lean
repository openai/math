module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Stage.Finite
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Act

/-!
# Real interpolation of compression

Definitions via limits (`comp:grid`, `comp:real`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN Filter

variable {ι B : Type}

/-- Coordinates normalized to blur units. -/
def scaled (σ : ι → ℝ) (x : V ι) : V ι := fun i => x i / σ i

/-- A linear map is close to the identity in scaled axes. Sup-to-sup norm. -/
def NearId [Fintype ι] (σ : ι → ℝ) (L : V ι → V ι) (ε : ℝ) : Prop :=
  ∀ x, ‖scaled σ (L x - x)‖ ≤ ε * ‖scaled σ x‖

/-- Small box error. -/
def Box.Good (b : Box ι) (ε : ℝ) : Prop :=
  ∀ i, 1 ≤ ε * (b i).bins.val ∧ 1 ≤ ε * (b i).depth.val

/-- Approximation data. -/
structure Trial (ι B : Type) (M : Lab finiteKit) where
  change : V ι ≃ₗ[ℝ] V ι
  coord : M → G ι B
  stage : Stage ι B

variable [Fintype ι] [AddCommGroup B] {M : Lab finiteKit} {D : ALab finiteKit}
variable {H : Geo finiteKit}


namespace Trial

def msg (t : Trial ι B M) (w : Msg ι B M) : Msg ι B M :=
  { w with m := t.coord }

def mark (t : Trial ι B M) (J : Mark ι B D) : Mark ι B D :=
  J.push t.change (.refl B)

structure Good (t : Trial ι B M) (w : Msg ι B M) (J : Mark ι B D) (ε : ℝ) : Prop where
  change : NearId w.σ t.change ε
  coord (v : M) : ‖scaled w.σ ((t.coord v).1 - t.change (w.m v).1)‖ ≤ ε
  tag (v : M) : (t.coord v).2 = (w.m v).2
  valid : t.stage.Valid (t.msg w) (t.mark J)
  box : t.stage.b.Good ε

def input (t : Trial ι B M) (w : Msg ι B M) (J : Mark ι B D)
    (T : ℝ) (x : State H D.lab) :=
  t.stage.input (t.msg w) (t.mark J) T x

end Trial

/-- Approximation filter (not requiring full boxes). -/
def trials (w : Msg ι B M) (J : Mark ι B D) : Filter (Trial ι B M) :=
  ⨅ ε : ℝ, ⨅ (_ : 0 < ε), principal {t | t.Good w J ε}

/-- Compressed row output. Digit state x needs caps [0,T]. -/
def compress (w : Msg ι B M) (J : Mark ι B D) (T : ℝ)
    (x : State H D.lab) : State H M :=
  limUnder (trials w J) fun t => extract T (t.input w J T x)


/-- Activation deficit of the row. Absolute length units
(so at repetition rate w₀, divide by w₀ T for the relative deficit δ). -/
def cost (w : Msg ι B M) (J : Mark ι B D) (T : ℝ) (x : State H D.lab) : ℝ :=
  limUnder (trials w J) fun t => deficit T (t.input w J T x)

/-- Reduced coordinate of the row. Absolute metric units (√w₀ T R). -/
def red (w : Msg ι B M) (J : Mark ι B D) (T : ℝ) (x : State H D.lab) : ℝ :=
  limUnder (trials w J) fun t => reduced T (t.input w J T x)

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
