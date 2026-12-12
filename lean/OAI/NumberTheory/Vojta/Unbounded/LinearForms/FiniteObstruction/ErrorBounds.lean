module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.TwoStageTransport
public import OAI.NumberTheory.ABC.Cost.TailSplit
import OAI.NumberTheory.Transcendence.MatrixApprox.Basic
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Composition

/-!
# Network: splitting the error

The discrepancy composition law separates two rank estimates.
Errors propagated from the shared first transport have low rank even
stacking vertically over labels. Errors from the second transports have
the much sharper rank estimate, one label at a time.
-/

public section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Cost NumberField HorizontalPacket AlgebraicTransport Filter
open OAI.LinearAlgebra
open OAI.NumberTheory.ABC.Transport (discrepancy discrepancy_mul)
open OAI.NumberTheory.Transcendence.MatrixApprox (LowRank)
open scoped Kronecker

/-- Split the discrepancy of composed transport maps in the residue field. -/
theorem split_of_leaks {ι I G' : Type} [Fintype ι] {p n : ℕ} [Fact p.Prime]
    {lam κ B : ℝ} {P : Packet G' p}
    {x y : ι → G'} {z : I → Fin n → ι → G'}
    {R : Matrix ι ι (ZMod p)} {S : I → Fin n → Matrix ι ι (ZMod p)}
    (h : Leaks P x y R (Real.exp (-lam * B)))
    (k : ∀ i j, Leaks P y (z i j) (S i j) (Real.exp (-κ * B))) :
    HasSplit lam κ B (fun i j => discrepancy (P.F ∘ x) (P.F ∘ z i j) (S i j * R)) := by
  intro j
  let δ := discrepancy (P.F ∘ x) (P.F ∘ y) R
  let δ' (i : I) := discrepancy (P.F ∘ y) (P.F ∘ z i j) (S i j)
  let L (i : I) := S i j ⊗ₖ (1 : Matrix P.V P.V (ZMod p))
  refine ⟨(fun i => L i * δ),
    (fun i => δ' i * (R ⊗ₖ (1 : Matrix P.B P.B (ZMod p)))),
    fun i => discrepancy_mul _ (P.F ∘ y) _ _ _, ?_, ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    change LowRank _ (vcat L * δ)
    exact LowRank.mul_left h _
  · intro i
    rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    exact LowRank.mul_right (k i j) _

variable {d s q : ℕ} [NeZero d] [NeZero s] {K : Type} [Field K] {σ : Scale}
    {H : Fin σ.N → ℝ} {y : Fin σ.N → Fin σ.n → 𝓞 K} {P : Families d s}

/-- Splitting the discrepancy at all sufficiently large primes.
Use first-slot reduction for transport entries and full reduction for masks. -/
theorem Network.split (net : Network σ H y P q) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (red : 𝓞 K →+* W p s (ZMod p)),
      HasSplit σ.lam σ.kappa σ.B
        (fun i j => discrepancy
          ((P p).F ∘ (fun x => Unitriangular.map red (net.start (net.minus x))))
          ((P p).F ∘ (fun x => Unitriangular.map red (net.hub (net.plus x) * central d (y i j))))
          ((net.leg i j * net.via).map (W.base.comp red))) := by
  filter_upwards [net.via_good.eventually_leaks, eventually_all.mpr fun i =>
    eventually_all.mpr fun j => (net.leg_good i j).eventually_leaks] with p hv hl
  intro inst red
  have h := hv red
  have k := fun i j => hl i j red
  simp only [Matrix.map_mul]
  exact split_of_leaks h k

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
