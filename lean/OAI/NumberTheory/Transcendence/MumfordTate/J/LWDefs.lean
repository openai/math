module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.PDeriv


@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.J.LW

open MvPolynomial

variable {ι K : Type} [Field K]

/-- Variables xᵢ and y (none). -/
abbrev Var (d : ℕ) := Option (Fin d)

abbrev Poly (d : ℕ) (K : Type) [Field K] := MvPolynomial (Var d) K

abbrev Base (d : ℕ) (K : Type) [Field K] := MvPolynomial (Fin d) K

abbrev Rect (k r : ℕ) := Fin k × Fin r

variable {d : ℕ}

def xproj (x : Var d → K) : Fin d → K :=
  fun i => x (some i)

def ratSmall (b : ℕ) (x : K) : Prop :=
  ∃ i ≤ b, ∃ j ≤ b, ∃ k ≤ b, x = (i - (j : K)) / k

section Projection
variable [Fintype ι]

def project (a : Var d → ι → K) (z : ι → K) : Var d → K :=
  fun i => ∑ j, a i j * z j

def Good (a : Var d → ι → K) (exc : Base d K) (z : ι → K) : Prop :=
  eval (xproj (project a z)) exc ≠ 0

def SmallFibres (Y : Set (ι → K)) (a : Var d → ι → K) (b : ℕ) : Prop :=
  ∀ x, ∃ u : Fin b → (ι → K), ∀ z, z ∈ Y → xproj (project a z) = x → ∃ i, u i = z

def Separates (Y : Set (ι → K)) (a : Var d → ι → K) (exc : Base d K) : Prop :=
  ∀ z z', z ∈ Y → z' ∈ Y → Good a exc z →
    project a z = project a z' → z = z'

end Projection

/-- Monic relation in y with base coefficients fᵢ. -/
def relPoly {r : ℕ} (f : Fin r → Base d K) : Poly d K :=
  X none ^ r - ∑ i : Fin r, rename some (f i) * X none ^ i.val

/-- Low-degree monomial. -/
def vmon {k r : ℕ} (t : Fin d) (j : Rect k r) : Poly d K :=
  X (some t) ^ j.1.val * X none ^ j.2.val

/-- Vector field along the slice. -/
def vf (t : Fin d) (dt dy : Poly d K) : Derivation K (Poly d K) (Poly d K) :=
  dt • pderiv (some t) + dy • pderiv none

def vfIt (t : Fin d) (dt dy : Poly d K) (i : ℕ) (g : Poly d K) : Poly d K :=
  (vf t dt dy)^[i] g

def pairing {k r : ℕ} (t : Fin d) (dt dy : Poly d K) (c : Rect k r → Poly d K)
    (i : ℕ) : Poly d K :=
  ∑ j, vmon t j * vfIt t dt dy i (c j)

def JetPoint {k r : ℕ} (t : Fin d) (dt dy : Poly d K) (f : Fin r → Base d K)
    (c : Rect k r → Poly d K) (m N : ℕ) (x : Var d → K) : Prop :=
  eval x dt ≠ 0 ∧
  (∀ i < N, eval x (vfIt t dt dy i (relPoly f)) = 0) ∧
  (∀ i < m, eval x (pairing t dt dy c i) = 0) ∧
  eval x (pairing t dt dy c m) ≠ 0

/-- Required slope inequality after e blocks of m jets each.
In the application m+1 = k*r and both k and e can be taken large. -/
def slope (D r k m e : ℕ) : ℕ :=
  e * (k + r*D + 1) + m + (D + 2)

def Sized (D r k m e : ℕ) : Prop :=
  0 < D ∧ 0 < r ∧ 0 < m ∧ 0 < e ∧ 200 * r * slope D r k m e ≤ 201 * (e * m)

variable [Fintype ι]

def JetData (D r k m e b : ℕ) (Y : Set (ι → K)) (a : Var d → ι → K)
    (exc : Base d K) : Prop :=
  ∃ t : Fin d,
  ∃ dt : Poly d K, dt.totalDegree ≤ b ∧
  ∃ dy : Poly d K, dy.totalDegree ≤ b ∧
  ∃ f : Fin r → Base d K, (∀ i, (f i).totalDegree ≤ D) ∧
  ∃ c : Rect k r → Poly d K, (∀ j, (c j).totalDegree ≤ b) ∧
  ∀ z, z ∈ Y → Good a exc z → JetPoint t dt dy f c m (e*m) (project a z)

def Data (d D r k m e b : ℕ) (Y : Set (ι → K)) : Prop :=
  ∃ a : Var d → ι → K,
    (∀ i j, ratSmall b (a i j)) ∧ SmallFibres Y a b ∧
    ∃ exc : Base d K, exc.totalDegree ≤ b ∧ exc ≠ 0 ∧ Separates Y a exc ∧
      JetData D r k m e b Y a exc

def threshold (D m e b : ℕ) : ℕ :=
  200 * b * b + D * b + e * m

def Cert (d h : ℕ) (Y : Set (ι → K)) : Prop :=
  (∀ z z', z ∈ Y → z' ∈ Y → z = z') ∨
  ∃ D ≤ h, ∃ r ≤ h, ∃ k ≤ h, ∃ m ≤ h, ∃ e ≤ h, ∃ b ≤ h,
    threshold D m e b ≤ h ∧ Sized D r k m e ∧ Data d D r k m e b Y

theorem Cert.mono {h h' : ℕ} {Y : Set (ι → K)} (c : Cert d h Y) (hle : h ≤ h') :
    Cert d h' Y := by
  rcases c with c|⟨D,hD,r,hr,k,hk,m,hm,e,he,b,hb,hQ,hs,hd⟩
  · exact Or.inl c
  · exact Or.inr ⟨D,hD.trans hle,r,hr.trans hle,k,hk.trans hle,m,hm.trans hle,e,he.trans hle,
      b,hb.trans hle,hQ.trans hle,hs,hd⟩

end OAI.NumberTheory.Transcendence.MumfordTate.J.LW
