module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Measure
public import OAI.NumberTheory.Transcendence.Deep.Vertical.Coordinate
public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketTate
public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketCancellation
public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketStamp

/-!
# The measurement suffix for §B

Étale packet service and vertical comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B
open Matrix
open Deep MeasureET Curves L Arith.Local

variable {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
    {C : Core T F} {ρ : GQ →* GL T ZHat} (R : TraceRep C ρ) (p : Nat.Primes)

abbrev Event := R.Arrow (.gauss _ p)

abbrev Reader := Event R p → F ⊕ T → ℤ_[p]

variable {R p}

def address (r : Reader R p) : Address R p where
  y := .gauss _ p
  ev s := algebraMap (PX.K p) (PX.C p) (PX.eval p s)
  decays := PX.Decays p
  read := r

local notation "G" p:arg l:arg => PX.BTGauss p l

variable (R p)
abbrev Table (l : ℕ) :=
  Event R p → PX.XRoot p → Matrix (F ⊕ T) (F ⊕ T) (G p l)

variable {R p} {l : ℕ} [NeZero l]

structure Correct (X : Sys ⊥ T) (r : Reader R p) (P : Table R p l) : Prop where
  pre (g k xs) :
    P (R.pre g k) xs = P g xs * (R.rho k).val.map
      ((algebraMap ℤ_[p] (G p l)).comp (ZHat.proj p))
  bound : ∃ c : ℝ, ∀ g xs i j, ‖P g xs i j‖ ≤ c
  lip : ∃ c : ℝ, ∀ g (xs ys : PX.XRoot p) n, xs.z n = ys.z n →
    ∀ i j, ‖P g xs i j - P g ys i j‖ ≤ c / p.val ^ n
  gal (σ : PX.C p →ₐ[PX.K p] PX.C p) (hσ : Isometry σ) (g) (xs : PX.XRoot p) :
    P (R.changePt (TracePt.gaussEnd _ σ) g) (xs.map σ.toRingHom (σ.commutes (PX.Xk p))) =
      (P g xs).map (BT.map p l (mapInt σ.toRingHom hσ))
  pole : ∃ b : ℕ, ∀ (h : R.Arrow (.generic _)) (xs : Deep.RootsOf p PX.Xd) i j,
    (PX.disc l xs).Pole C.line.d b
      (fun σ => P (R.changePt (TracePt.probe _ σ) h) (σ.roots xs) i j)
  reader (g) (xs : PX.XRoot p) :
    (fun i => xs.eval l (PX.eval p (C.rd i))) ᵥ* P g xs =
      algebraMap ℤ_[p] (G p l) ∘ r g
  detect (d : T → ℚ) (u : T → ℤ) (η : Cyclo p qbar) (n : ℕ) (c : ℚ_[p]) :
    Even n →
    (∀ ι, (algebraMap ℚ ℂ ∘ d) ⬝ᵥ ((X.pp p ι).val *ᵥ (algebraMap ℤ ℂ ∘ u)) =
      pSlot ι c * tSlot η ι ^ n) →
    ∀ g xs, (algebraMap ℚ _ ∘ d) ⬝ᵥ ((P g xs).toBlocks₂₂ *ᵥ (algebraMap ℤ _ ∘ u)) =
      algebraMap ℚ_[p] _ c * (η.map (R.inc g)).t (integers (PX.C p)) l ^ n

def BAppend : M.Append := fun p _ _ _ _ _ _ X C ρ =>
  Decaying p C ∧ ∃ (R : TraceRep C ρ) (r : Reader R p),
    (address r).Valid ∧ ∀ (l : ℕ) [NeZero l], ∃ P : Table R p l, Correct X r P

end OAI.NumberTheory.Transcendence.MumfordTate.B
