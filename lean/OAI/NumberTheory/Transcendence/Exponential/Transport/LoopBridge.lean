module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.LoopWire
import OAI.NumberTheory.Transcendence.MatrixApprox.Tensor

/-!
# Crossing the bridge

Given a left wire A and bridge wires U (forward), V (backward), the
right wire is U*A*V, relabeled by disk matching at σ (pointing from
left sheets to right sheets). This performs enactment through the
right basepoint.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport.Loop

open Curves MatrixApprox
open scoped Classical Kronecker

namespace Race

variable {p : ℕ} [Fact p.Prime] {G : Ground p}
  {J : Type} [DecidableEq J] [Fintype J]
  {L : Levels} {s : ℕ} {x y : G.V}
  (R : Race G J L s)
  (T : Track G J)
  {σ : qbar →+* ℂ_[p]}

def move (h : G.FinitePlace σ) (x y) : R.State x ≃ R.State y :=
  .prodCongr (.prodCongr (R.diskEquiv h x y) (.refl _)) (.refl _)

abbrev diskAction (x y : G.V) : Matrix R.Y R.Y ℂ_[p] :=
  R.amp.rep (T.B x y)

lemma diskIdeal_forward (h : G.FinitePlace σ) (x y : G.V) :
    (R.diskIdeal T h x y).submatrix (R.move h x y) id =
      acts _ _ (R.diskAction T x y) := by
  ext ⟨⟨i,j⟩,k⟩ ⟨⟨u,v⟩,l⟩
  simp [diskIdeal, acts, permMat_apply, move, diskAction, Matrix.one_apply, eq_comm]

lemma diskIdeal_backward (h : G.FinitePlace σ) (x y : G.V) :
    (R.diskIdeal T h y x).submatrix id (R.move h x y) =
      acts _ _ (R.diskAction T y x) := by
  ext ⟨⟨i,j⟩,k⟩ ⟨⟨u,v⟩,l⟩
  rw [diskIdeal, ← diskEquiv_symm]
  simp [acts, permMat_apply, move, diskAction, Matrix.one_apply, eq_comm]

/-- Closing conditions: inverse disk change; the requested gauge agrees
with disk change for conjugating register actions; norms. -/
structure Gauge (x y : G.V) (σ : qbar →+* ℂ_[p]) (a : ℝ) (D D' : Matrix R.Y R.Y ℂ_[p]) :
    Prop where
  inv : D' * D = 1
  back : R.diskAction T x y * R.diskAction T y x = 1
  central : R.Central T σ (D' * R.diskAction T x y)
  small : MatSmall (a * L.u s) D
  small' : MatSmall (a * L.u s) D'

variable {R T} {a : ℝ}

private lemma linked_acts (x : G.V) (ha : 0 ≤ a) {M : Matrix R.Y R.Y ℂ_[p]}
    (hs : MatSmall (a * L.u s) M) (w : ℝ) :
    R.Linked (x := x) (y := x) a w (acts _ _ M) (acts _ _ M) :=
  Link.refl (((MatSmall.one.kronecker hs).kronecker MatSmall.one).mono (by simp))
    (mul_nonneg ha R.count_nonneg) _

variable {γ : πpath (G.z x) (G.z x)}
    {δ : πpath (G.z x) (G.z y)} {δ' : πpath (G.z y) (G.z x)}
    {A : R.Mat x x} {U : R.Mat x y} {V : R.Mat y x}

lemma ok_bridge (hs : 1 ≤ s) (hsla : R.Slack a)
    (hu : R.Good T 4 a δ U) (hv : R.Good T 4 a δ' V)
    (ha : R.Good T 0 a γ A) :
    R.OK T 4 (5*a) (U*A*V) := by
  rw [show 5*a = a+a+a+a+a by ring]
  exact (hu.toOK.mul (ha.toOK.raise hsla.1 hs (by decide)) hs hsla).mul hv.toOK hs hsla

/-- Compare the right wire in the new labeling. -/
lemma linked_bridge (hsla : R.Slack a)
    (hu : R.Good T 4 a δ U) (hv : R.Good T 4 a δ' V)
    (ha : R.Good T 0 a γ A)
    (h : G.FinitePlace σ)
    {D D'} (gau : R.Gauge T x y σ a D D') :
    R.Linked (10*a) (L.acc s 4)
      (acts _ _ D' * ((U*A*V).map σ).submatrix (R.move h x y) (R.move h x y) * acts _ _ D)
      (A.map σ) := by
  let e := R.move h x y
  let W := R.diskAction T x y
  let W' := R.diskAction T y x
  let b := L.acc s 4
  have hb := L.acc_nonneg s 4
  have lu : R.Linked a b ((U.map σ).submatrix e id) (acts _ _ W) := by
    rw [← diskIdeal_forward R T h]
    exact Link.submatrix (hu.disk h) e id
  have lv : R.Linked a b ((V.map σ).submatrix id e) (acts _ _ W') := by
    rw [← diskIdeal_backward R T h]
    exact Link.submatrix (hv.disk h) id e
  have la := (ha.disk h).diag (L.acc_nonneg ..) hsla b
  have ll := ((linked_acts x hsla.1 gau.small' b).mul lu hb hsla).mul la hb hsla
  have rr := lv.mul (linked_acts x hsla.1 gau.small b) hb hsla
  have z := ll.mul rr hb hsla
  have comm := ha.central gau.central
  change acts _ _ (D' * W) * _ = _ * acts _ _ (D' * W) at comm
  rw [← acts_mul, ← acts_mul, comm, Matrix.mul_assoc (A.map σ),
    ← acts_mul, Matrix.mul_assoc D', ← Matrix.mul_assoc W, gau.back,
    Matrix.one_mul, gau.inv, acts_one, Matrix.mul_one] at z
  have he : ((U*A*V).map σ).submatrix e e =
      (U.map σ).submatrix e id * A.map σ * (V.map σ).submatrix id e := by
    rw [Matrix.map_mul, Matrix.map_mul]
    rfl
  rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (acts _ _ D)]
  exact z.mono (by linarith only)

end Race

end OAI.NumberTheory.Transcendence.Exponential.Transport.Loop
