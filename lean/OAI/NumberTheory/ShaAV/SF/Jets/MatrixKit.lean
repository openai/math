module

public import OAI.NumberTheory.ShaAV.SF.Jets.Pool
public import OAI.NumberTheory.ShaAV.SF.Dummy
public import OAI.NumberTheory.ShaFiniteness.Jets.MatrixKit

/- Modified from ShaFiniteness.Jets.MatrixKit; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Pas EC

def LayoutV.safe {u : ParamV} {M : Type} (l : LayoutV u M) : Subgroup Gate where
  carrier := {g | ∀ x, l.mark (g x) = l.mark x}
  one_mem' := fun _ ↦ rfl
  mul_mem' hg hh x := (hg _).trans (hh x)
  inv_mem' {g} hg x := by
    rw [← hg (g⁻¹ x), ← Gate.mul_apply, mul_inv_cancel]
    rfl

def SwitchV.Involved {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]
    {A : ArenaV u K} {M : Type} (S : SwitchV A M) {q : Nat.Primes} (w : FinEmb K q) : Prop :=
  ∃ i σ τ, IsInertia w (σ * τ⁻¹) ∧ S.z i σ ≠ S.z i τ

namespace Jets

variable {u : ParamV} {M : Type}

open Classical in
/-- Permute y by the action of σ; on inactive branches exchange with dummy. -/
def permV (D : ActDataV u) (l : LayoutV u M) (σ : D.script.Br) : Gate :=
  if σ ∈ D.arena.active then l.perm (D.arena.action σ).toEquiv else l.dummyGate

/-- Rank tolerance. -/
@[money_unfold] def tinyV (u : ParamV) : ℝ :=
  1 / u.P ^ (20 * ParamV.A)

variable {D : ActDataV u} {s : ℝ} (W : WorkshopV D s)

/-- Upper triangularity in probe column. -/
def TriV (X : D.script.R) : Prop :=
  ∀ x y g, X.coeff x y g ≠ 0 → hval (W.probe x) ≤ hval (W.probe y)

/-- Total degree (probe series degree + Fekete jet degree) is nondecreasing. -/
def TotalV (X : D.script.R) : Prop :=
  ∀ x y g, X.coeff x y g ≠ 0 →
    hval (W.fl y) + hval (W.probe x) ≤ hval (W.fl x) + hval (W.probe y)

/-- Output total degree at least j_F plus input probe series degree. -/
def OverflowV (X : D.script.R) : Prop :=
  ∀ x y g, X.coeff x y g ≠ 0 →
    u.j D.n s none + hval (W.probe x) ≤ hval (W.fl x) + hval (W.probe y)

/-- Surrounding operator for ordinary comparisons:
pure, upper triangular on probe, block-diagonal on Fekete jet. -/
structure SideV (X : D.script.R) : Prop extends Plain D.n W.port X where
  tri : TriV W X
  diag : ∀ x y g, X.coeff x y g ≠ 0 → W.fl x = W.fl y

variable (J : ArchKitV D.arena) (l : LayoutV u M) (S : SwitchV D.arena M)

/-- One-step path certificate. The two cases are ordinary term
(rank-cost comparison), Fekete term (jet substitution; this also covers
a trivial step). -/
def StepV (X Y : D.script.R) : Prop :=
  (∃ (i : Fin u.cap) (e : Fin u.dim), ∃ P Q, SideV W P ∧ SideV W Q ∧
    Low D.n (tinyV u) (Y - (P * W.testO J l i (S.β (some i)) e * Q) * X)) ∨
  (∃ Q : D.script.R, OnPort W.port Q ∧ Q.Pure ∧ Q.Rat D.n ∧
    TriV W Q ∧ TotalV W Q ∧ OverflowV W (Y - Q * X))

/-- Path certificate for approximate invariance. -/
structure CloseV (A B : D.script.R) : Prop where
  finalEligible : Eligible D.n l.safe B
  via : ∃ X : ℕ → D.script.R, X 0 = A ∧ X (2*u.dim*(u.cap+1)) = B ∧
    (∀ i, Eligible D.n l.safe (X i) ∧ TriV W (X i)) ∧
    (∀ i, i < 2*u.dim*(u.cap+1) → StepV W J l S (X i) (X (i+1)))

/-- Inertia comparison via the Pascal gauge. -/
def GaugeBridgeV (B : D.script.Bop) {q : Nat.Primes} (w : FinEmb D.K q) : Prop :=
  ∃ X : D.script.Bop,
    (∀ σ, CloseV W J l S (B σ) (X σ)) ∧
    (∀ σ, At (D.script.emb w σ) (X σ)) ∧
    (¬ S.Involved w → X = B) ∧
    ∃ C : ℕ → D.script.Bop, (∀ r, (C r).Local w ∧ (C r).BlockConst w) ∧
      (∑ r ∈ Finset.range (Module.finrank ℚ D.K + 1), C r * W.gauge.G r) * X = W.gauge.G 0

/-- Center at torsion arguments. -/
structure EndpointV (σ : D.script.Br) (t : u.Index → u.Γ) (X : D.script.R) : Prop where
  eligible : Eligible D.n l.safe X
  onPool : OnPort W.pool X
  approx : ∃ P Q, Plain D.n W.pool P ∧ Plain D.n W.pool Q ∧
    Low D.n (tinyV u)
      (X * Op.gate (permV D l σ) * Op.gate (l.shift (fun m ↦ -(∑ i, S.β i m • t i))) -
        P * (Op.gate (l.shift (fun m ↦ -(S.β none m • t none))) *
          W.testF J l (S.β none) (t none)) * Q)

/-- Probe translation by p. Band-limited modulo high precision. -/
structure TranslateV (v : FinEmb D.K D.arena.p) (V : D.script.R) :
    Prop extends Plain D.n W.probe V where
  inv_pure : (Ring.inverse V).Pure
  here : At v V
  narrow : ∃ Q : D.script.R, Q.Local v ∧ Q.Pure ∧ (V - Q).DivAt D.n v (10*s*u.P) ∧
    ∀ x y g, Q.coeff x y g ≠ 0 → hval (W.probe x) ≤ hval (W.probe y) + band D.n s

/-- Re-expansion certificate. `X` is the center operator for torsion
arguments, `Y` and `Z` for the paths at the two centers, `V` the
translation. -/
def PBridgeV (B : D.script.R) (v : FinEmb D.K D.arena.p) (σ : D.script.Br)
    (t : u.Index → u.Γ) : Prop :=
  ∃ X Y Z V : D.script.R,
    EndpointV W J l S σ t X ∧ At v X ∧
    CloseV W J l S B Y ∧ At v Y ∧
    CloseV W J l S X Z ∧ At v Z ∧
    TranslateV W v V ∧
    (Op.mask (lowRows W.probe (band D.n s)) * (V * Y - Z * V)).DivAt D.n v (10*s*u.P)

/-- Forward operator specifications. -/
structure SpecsV (B : D.script.Bop) : Prop where
  eligible (σ) : Eligible D.n l.safe (B σ)
  onPool (σ) : OnPort W.pool (B σ)
  clears (σ) : Clears D.n (s * u.X ^ 39) (B σ)
  idle : S.z = 0 → ∀ σ, B σ = Op.gate ((permV D l σ)⁻¹)
  inactive : ∀ σ, σ ∉ D.arena.active → B σ = Op.gate ((permV D l σ)⁻¹)
  ram : ∀ q, D.arena.Hot q → ∀ w : FinEmb D.K q, GaugeBridgeV W J l S B w
  atP (σ) (v : FinEmb D.K D.arena.p) : At v (B σ)
  bridge : ∀ w σ t, S.Hit w σ t →
    PBridgeV W J l S (B σ) (D.script.emb w σ) σ t

/-- Common family of archimedean tests, allowing simultaneous switching
(the operator is chosen without reference to a particular event). -/
structure MatrixKitV (D : ActDataV u) where
  arch : ArchKitV D.arena
  idle (M : Type) : ∃ S : SwitchV D.arena M, S.z = 0
  switch {s : ℝ} (W : WorkshopV D s) {M : Type} (l : LayoutV u M) (S : SwitchV D.arena M) :
    ∃ B, SpecsV W arch l S B

end Jets
end OAI.NumberTheory.ShaFiniteness
