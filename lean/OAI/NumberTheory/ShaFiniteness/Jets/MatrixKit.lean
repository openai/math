module

public import OAI.NumberTheory.ShaFiniteness.Jets.Pool

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Pas EC

def Layout.safe {u : Param} {M : Type} (l : Layout u M) : Subgroup Gate where
  carrier := {g | ∀ x, l.mark (g x) = l.mark x}
  one_mem' := fun _ ↦ rfl
  mul_mem' hg hh x := (hg _).trans (hh x)
  inv_mem' {g} hg x := by
    rw [← hg (g⁻¹ x), ← Gate.mul_apply, mul_inv_cancel]
    rfl

def Switch.Involved {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]
    {A : Arena E u K} {M : Type} (S : Switch A M) {q : Nat.Primes} (w : FinEmb K q) : Prop :=
  ∃ i σ τ, IsInertia w (σ * τ⁻¹) ∧ S.z i σ ≠ S.z i τ

namespace Jets
section
variable {S A : Obj.{0}} {K : Type} [Field K]

def OnPort (p : HP S A) (X : Op S K Gate) : Prop :=
  ∃ C, Op.inflate p C = X

variable [HIdx S]

/-- Unit even in the bounded-height algebra. -/
def TwoWay (n : ℕˢ) (X : Op S K Gate) : Prop :=
  IsUnit X ∧ X.Rat n ∧ (Ring.inverse X).Rat n

/-- Invertibility for flag action, support on a safe set of gates. -/
structure Eligible (n : ℕˢ) (safe : Subgroup Gate) (X : Op S K Gate) : Prop where
  unit : IsUnit X
  rat : X.Rat n
  supp : X.Supported safe
  inv_supp : (Ring.inverse X).Supported safe
  factor : ∃ L C R : Op S K Gate, TwoWay n L ∧ TwoWay n R ∧
    C.Rat n ∧ C.Pure ∧ IsUnit C ∧ X = L * C * R

/-- Invertibility locally (to be used with `Eligible`). -/
def At {q : Nat.Primes} (v : FinEmb K q) (X : Op S K Gate) : Prop :=
  X.Local v ∧ (Ring.inverse X).Local v

/-- Clearing by a nonzero algebraic integer. -/
def Clears (n : ℕˢ) (c : ℝ) (X : Op S K Gate) : Prop :=
  ∃ x : Hy K, x ≠ 0 ∧
    let Y : Op S K Gate := Op.scalar x
    Y.Good n ∧ Y.cost n ≤ c ∧ (Y * X).Good n ∧ (Y * X).cost n ≤ c

/-- Rank error at most `ε` on actions. -/
def Low (n : ℕˢ) (ε : ℝ) (X : Op S K Gate) : Prop :=
  ∃ L F R : Op S K Gate, L.Rat n ∧ F.Rat n ∧ R.Rat n ∧
    F.Pure ∧ F.rank ≤ ε ∧ X = L * F * R

/-- Invertible pure operator on given factors. -/
structure Plain (n : ℕˢ) (p : HP S A) (X : Op S K Gate) : Prop where
  onPort : OnPort p X
  pure : X.Pure
  rat : X.Rat n
  unit : IsUnit X

end

variable {E : Geo} {u : Param} {M : Type}

/-- Permute y by the action of σ. -/
def perm (D : ActData E u) (l : Layout u M) (σ : D.script.Br) : Gate :=
  l.perm (D.arena.action σ).toEquiv

/-- Rank tolerance. -/
@[money_unfold] def tiny (u : Param) : ℝ :=
  1 / u.P ^ (20 * Param.A)

variable {D : ActData E u} {s : ℝ} (W : Workshop D s)

/-- Upper triangularity in probe column. -/
def Tri (X : D.script.R) : Prop :=
  ∀ x y g, X.coeff x y g ≠ 0 → hval (W.probe x) ≤ hval (W.probe y)

/-- Total degree (probe series degree + Fekete jet degree) is nondecreasing. -/
def Total (X : D.script.R) : Prop :=
  ∀ x y g, X.coeff x y g ≠ 0 →
    hval (W.fl y) + hval (W.probe x) ≤ hval (W.fl x) + hval (W.probe y)

/-- Output total degree at least j_F plus input probe series degree. -/
def Overflow (X : D.script.R) : Prop :=
  ∀ x y g, X.coeff x y g ≠ 0 →
    u.j D.n s none + hval (W.probe x) ≤ hval (W.fl x) + hval (W.probe y)

/-- Surrounding operator for ordinary comparisons:
pure, upper triangular on probe, block-diagonal on Fekete jet. -/
structure Side (X : D.script.R) : Prop extends Plain D.n W.port X where
  tri : Tri W X
  diag : ∀ x y g, X.coeff x y g ≠ 0 → W.fl x = W.fl y

variable (J : ArchKit D.arena) (l : Layout u M) (S : Switch D.arena M)

/-- One-step path certificate. The two cases are ordinary term
(pole replacement), Fekete term (jet substitution; this also covers
a trivial step). -/
def Step (X Y : D.script.R) : Prop :=
  (∃ (i : Fin u.cap), ∃ P Q, Side W P ∧ Side W Q ∧
    Low D.n (tiny u) (Y - (P * W.testO J l i (S.β (some i)) * Q) * X)) ∨
  (∃ Q : D.script.R, OnPort W.port Q ∧ Q.Pure ∧ Q.Rat D.n ∧
    Tri W Q ∧ Total W Q ∧ Overflow W (Y - Q * X))

/-- Path certificate for approximate invariance. -/
structure Close (A B : D.script.R) : Prop where
  finalEligible : Eligible D.n l.safe B
  via : ∃ X : ℕ → D.script.R, X 0 = A ∧ X (u.cap + 1) = B ∧
    (∀ i, Eligible D.n l.safe (X i) ∧ Tri W (X i)) ∧
    (∀ i, i ≤ u.cap → Step W J l S (X i) (X (i+1)))

/-- Inertia comparison via the Pascal gauge. -/
def GaugeBridge (B : D.script.Bop) {q : Nat.Primes} (w : FinEmb D.K q) : Prop :=
  ∃ X : D.script.Bop,
    (∀ σ, Close W J l S (B σ) (X σ)) ∧
    (∀ σ, At (D.script.emb w σ) (X σ)) ∧
    (¬ S.Involved w → X = B) ∧
    ∃ C : ℕ → D.script.Bop, (∀ r, (C r).Local w ∧ (C r).BlockConst w) ∧
      (∑ r ∈ Finset.range (Module.finrank ℚ D.K + 1), C r * W.gauge.G r) * X = W.gauge.G 0

/-- Center at torsion arguments. -/
structure Endpoint (σ : D.script.Br) (t : u.Index → u.Γ) (X : D.script.R) : Prop where
  eligible : Eligible D.n l.safe X
  onPool : OnPort W.pool X
  approx : ∃ P Q, Plain D.n W.pool P ∧ Plain D.n W.pool Q ∧
    Low D.n (tiny u)
      (X * Op.gate (perm D l σ) * Op.gate (l.shift (fun m ↦ -(∑ i, S.β i m • t i))) -
        P * (Op.gate (l.shift (fun m ↦ -(S.β none m • t none))) *
          W.testF J l (S.β none) (t none)) * Q)

/-- Translation band. -/
@[internal] def band (n : ℕˢ) (s : ℝ) : ℕˢ :=
  hnceil (20 * std s * n)

/-- Probe translation by p. Band-limited modulo high precision. -/
structure Translate (v : FinEmb D.K D.arena.p) (V : D.script.R) :
    Prop extends Plain D.n W.probe V where
  inv_pure : (Ring.inverse V).Pure
  here : At v V
  narrow : ∃ Q : D.script.R, Q.Local v ∧ Q.Pure ∧ (V - Q).DivAt D.n v (10*s*u.P) ∧
    ∀ x y g, Q.coeff x y g ≠ 0 → hval (W.probe x) ≤ hval (W.probe y) + band D.n s

@[internal] def lowRows {A : Obj.{0}} {k : ℕˢ} (p : HP A (HFin k)) (h : ℕˢ) : IPred A :=
  ★(fun x ↦ h ≤ (p.get x).val)

/-- Re-expansion certificate. `X` is the center operator for torsion
arguments, `Y` and `Z` for the paths at the two centers, `V` the
translation. -/
def PBridge (B : D.script.R) (v : FinEmb D.K D.arena.p) (σ : D.script.Br)
    (t : u.Index → u.Γ) : Prop :=
  ∃ X Y Z V : D.script.R,
    Endpoint W J l S σ t X ∧ At v X ∧
    Close W J l S B Y ∧ At v Y ∧
    Close W J l S X Z ∧ At v Z ∧
    Translate W v V ∧
    (Op.mask (lowRows W.probe (band D.n s)) * (V * Y - Z * V)).DivAt D.n v (10*s*u.P)

/-- Forward operator specifications. -/
structure Specs (B : D.script.Bop) : Prop where
  eligible (σ) : Eligible D.n l.safe (B σ)
  onPool (σ) : OnPort W.pool (B σ)
  clears (σ) : Clears D.n (s * u.X ^ 39) (B σ)
  idle : S.z = 0 → ∀ σ, B σ = Op.gate ((perm D l σ)⁻¹)
  ram : ∀ q, D.arena.Hot q → ∀ w : FinEmb D.K q, GaugeBridge W J l S B w
  atP (σ) (v : FinEmb D.K D.arena.p) : At v (B σ)
  bridge : ∀ w σ t, S.Hit w σ t →
    PBridge W J l S (B σ) (D.script.emb w σ) σ t

/-- Common family of archimedean tests, allowing simultaneous switching
(the operator is chosen without reference to a particular event). -/
structure MatrixKit (D : ActData E u) where
  arch : ArchKit D.arena
  idle (M : Type) : ∃ S : Switch D.arena M, S.z = 0
  switch {s : ℝ} (W : Workshop D s) {M : Type} (l : Layout u M) (S : Switch D.arena M) :
    ∃ B, Specs W arch l S B

end Jets
end OAI.NumberTheory.ShaFiniteness
