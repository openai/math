module

public import OAI.NumberTheory.Transcendence.Curves.Integrals.Line
public import OAI.NumberTheory.Transcendence.Curves.Paths.GalMatrix
public import OAI.NumberTheory.Transcendence.Exponential.Transport.LoopHol
public import OAI.NumberTheory.Transcendence.Exponential.Transport.Pair

/-!
# Loop letter pairs (EP, transport)

We take a punctured affine line with ordinary left/right basepoints `a`, `b`,
comparing
* Betti: in Magnus coordinates from any path basis (can be independent on
  left/right), a path loop has class `betti` in the truncated ring on
  symbols corresponding to (generator − 1);
* de Rham: truncated words in dlog letters (`poleDlog`).

Columns in word coordinates; path traversal `p.trans q` contributes a
product with the p term on the right.

Assume the points are integral and lie in a common open unit disk
free of punctures. Our de Rham transport matrix is conjugation
by the Taylor solution from `a` to `b`. Our étale transport matrix uses a
disk path from `a` to `b`, i.e. a profinite path inducing disk matching on
fibers. It suffices here to test on covers defined over K: in particular
those include covers realizing Magnus labels from a base point at all
ℓ-power levels. We will show:

* Disk paths exist (the guard succeeds).
* Étale transport at ℓ ≠ p is independent of the disk path and realizes
  disk basepoint change (conjugation); thus our convention of also fixing
  a matrix at p has no bearing. Recall `CanMove` concerns all sufficiently
  large ℓ and uses only the ℓ entry.

See `Loop.Facts` and supporting results.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport

open Curves Matrix

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  {p : ℕ} [Fact p.Prime]

namespace Loop

local notation "inc" => algebraMap K ℂ

/-- Letter data over one number field (width indexed by α). -/
structure Letter (K : IntermediateField ℚ ℂ) (α : Type) [Finite α] where
  c : α ↪ K
  a : Sol (RingHom.id K) (poleLine c).R
  b : Sol (RingHom.id K) (poleLine c).R
  l : PathBasis (Sol (algebraMap K ℂ) (poleLine c).R) α
  r : PathBasis (Sol (algebraMap K ℂ) (poleLine c).R) α

/-- Conjugation in the truncated ring. -/
def adjoint {R α : Type} [CommRing R] [Finite α] [DecidableEq α] {n : ℕ}
    (u : (TWords R α n)ˣ) : GL (Word α n) R :=
  Series.toGL ((Units.mulLeftLinearEquiv R _ u).trans (Units.mulRightLinearEquiv R (u⁻¹)))

namespace Letter

variable {α : Type} [Finite α] (d : Letter K α) (ρ : qbar →+* ℂ_[p])

abbrev L := poleLine d.c

abbrev z := d.L.t

abbrev x := d.a.extend inc

abbrev y := d.b.extend inc

abbrev qa : qbar := inclQbar K (d.a d.z)

abbrev qb : qbar := inclQbar K (d.b d.z)

abbrev qc (i : α) : qbar := inclQbar K (d.c i)

def Admissible : Prop :=
  ‖ρ d.qa‖ ≤ 1 ∧ Safe (ρ ∘ d.qc) (ρ d.qa) ∧ ‖ρ d.qb - ρ d.qa‖ < 1

open PowerSeries

def OnSheet (B : FinEt K d.L.R) (u : B.Fiber d.x) (v : B.Fiber d.y) : Prop :=
  ∃ s : B →+* PowerSeries ℂ_[p],
    (∀ t : K, s (algebraMap K B t) = C (ρ (inclQbar K t))) ∧
    s (algebraMap d.L.R B d.z) = X + C (ρ d.qa) ∧
    (∀ f : B, ∃ q : qbar, u f = q ∧ constantCoeff (s f) = ρ q) ∧
    (∀ f : B, ∃ q : qbar, v f = q ∧
      HasSum (fun i => coeff i (s f) * (ρ d.qb - ρ d.qa)^i) (ρ q))
/-- Path effecting disk base-point change.

On every finite étale cover defined over K, it matches sheets which are
the evaluations of a common analytic sheet (power series in z−a,
converging also at b). -/
def IsDiskPath (w : ProPath d.x d.y) : Prop :=
  ∀ B u v, d.OnSheet ρ B u v → B.tr w u = v

/-- Disk holonomy from left point to right, as a unit. -/
def U (n : ℕ) : (TWords ℂ_[p] α n)ˣ :=
  (Series.isUnit_of_aug_one (aug_disk n (ρ ∘ d.qc) (ρ d.qa) (ρ d.qb))).unit

variable [DecidableEq α]

/-- Betti base-point change by a profinite path. -/
def etale (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [TotallyDisconnectedSpace R]
    (n : ℕ) (w : ProPath d.x d.y) : GL (Word α n) R :=
  adjoint (d.r.isUnit_proBetti w).unit * d.l.transportGL R n d.r d.x (.refl d.x)

/-- Loop letter pair in the sense of EP. -/
def pair (n : ℕ) : Pair K p (Word α n) where
  left := ⟨d.l.compGL (poleDlog d.c) n d.x d.x, d.l.gal n d.a d.a⟩
  right := ⟨d.r.compGL (poleDlog d.c) n d.y d.y, d.r.gal n d.b d.b⟩
  tr := adjoint (d.U ρ n)
  tt ℓ := by
    classical
    exact if h : ∃ w, d.IsDiskPath ρ w then d.etale ℤ_[ℓ.1] n h.choose else 1

end Letter
end Loop

/-- Paired loop letter at embedding ρ. -/
inductive Pair.Looped : ∀ {ι : Type} [DecidableEq ι] [Fintype ι],
    Pair K p ι → (qbar →+* ℂ_[p]) → Prop
  | mk {α : Type} [Finite α] [DecidableEq α]
      (d : Loop.Letter K α) {ρ} (h : d.Admissible ρ) (n : ℕ) :
      Pair.Looped (d.pair ρ n) ρ

namespace Loop

variable {α : Type} [Finite α] [DecidableEq α]
local notation "inc" => algebraMap K ℂ

/-- Period and Galois matrices use actual paths. -/
structure Verifies (c : α ↪ K) (x : Sol inc (poleLine c).R)
    (b : PathBasis (Sol inc (poleLine c).R) α)
    (n : ℕ) (V : Drive.Vertex K (Word α n)) : Prop where
  comparison (g : πpath x x) :
    V.P.val *ᵥ (b.betti ℂ n g).coeff =
      (regularHolonomy (poleDlog c) (.fin n) g).coeff
  galois (τ : GK K) (σ : Gal(ℂ/ℚ)) (e : galRes σ = τ) (g : ProPath x x) :
    ∃ g' : ProPath x x, ProPath.GalRel σ g g' ∧
      (V.gal τ).val *ᵥ (b.proBetti ZHat n g).coeff = (b.proBetti ZHat n g').coeff

structure Letter.Correct (d : Letter K α) (ρ : qbar →+* ℂ_[p]) (n : ℕ) : Prop where
  l : Verifies d.c d.x d.l n (d.pair ρ n).left
  r : Verifies d.c d.y d.r n (d.pair ρ n).right
  disk (l : List α) :
    HasSum (fun i => PowerSeries.coeff i (frame n (ρ ∘ d.qc) (ρ d.qa) l) *
      (ρ d.qb - ρ d.qa)^i) ((d.U ρ n).val l)
  finite (l : List α) :
    IsAlgebraic ℚ_[p] ((d.U ρ n).val l)
  path : ∃ w, d.IsDiskPath ρ w
  tt (ℓ : Nat.Primes) (h : ℓ.val ≠ p)
      (w : ProPath d.x d.y) (hw : d.IsDiskPath ρ w) (g : ProPath d.x d.x) :
    ((d.pair ρ n).tt ℓ).val *ᵥ (d.l.proBetti ℤ_[ℓ.1] n g).coeff =
      (d.r.proBetti ℤ_[ℓ.1] n ((w.symm.trans g).trans w)).coeff
  /-- Covers realizing finite loop labels, with disk matching. -/
  sheets (ℓ : Nat.Primes) (h : ℓ.val ≠ p) (k : ℕ) :
    ∃ B : FinEt K d.L.R,
      (∃ u, ∀ g : ProPath d.x d.x,
        B.tr g u = u ↔ d.l.proBetti (ZMod (ℓ.val^k)) n g = 1) ∧
      ∀ u : B.Fiber d.x, ∃ v, d.OnSheet ρ B u v

/-- Supporting statement: path bases available and comparisons realized. -/
def Facts : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    (α : Type) [Finite α] [DecidableEq α],
    (∀ c : α ↪ K, IsFormBasis (poleDlog c) ∧
      Nonempty (PathBasis (Sol (algebraMap K ℂ) (poleLine c).R) α)) ∧
    ∀ (p : ℕ) [Fact p.Prime] (ρ : qbar →+* ℂ_[p]) (d : Letter K α),
      d.Admissible ρ → ∀ n, d.Correct ρ n

end Loop
end OAI.NumberTheory.Transcendence.Exponential.Transport
