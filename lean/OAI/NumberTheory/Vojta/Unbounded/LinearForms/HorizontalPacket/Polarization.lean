module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.ProbeIdentities
public import OAI.NumberTheory.ABC.Polar.Statement
public import OAI.NumberTheory.ABC.Witt.Eval
public import OAI.NumberTheory.ABC.Witt.WeightsSubst

/-!
# Transfer polarized certificates to a product of orbits

The transfer operator `T` first polarizes (channels encoded by `A`),
then substitutes for each channel the central vector after undoing
the mask (`Orbit.center`). It is linear and preserves constants.
It carries jet vanishing at the input to the degree and order
bounds needed for `readJets`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open OAI.NumberTheory.ABC.Decoder (central inBlocks inBlocks_rename)
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Polar

variable {d n p s q : ℕ} {B : Shape d s} [Fact p.Prime]

local notation "Out" => MvPolynomial (Fin n × Slot B) (ZMod p)
local notation "WC" => W p s (MvPolynomial (Slot B) (ZMod p))

private def combine (θ : Fin n → WC) (i : Fin n) : W p s Out :=
  W.map (rename (Prod.mk i)) (θ i)

private theorem combine_deg (θ : Fin n → WC) (hθ : ∀ i, WDeg (carnot p) d (θ i))
    (f : WP (Fin n) s (ZMod p)) (i : Fin n) {e0 : ℝ}
    (hf : Deg (fun x => if x.1 = i then wt p x else 0) e0 f) :
    Deg (channelWt p i) (d * e0) (waeval (combine θ) f) := by
  refine (hf.scaled (Nat.cast_nonneg d)).aeval ?_
  rintro ⟨j, r⟩
  simp only [combine, W.slot_map, Pi.smul_apply, smul_eq_mul]
  split
  next h =>
    subst i
    exact (hθ j r).rename (by simp [channelWt])
  next h =>
    have hx := (hθ j r).scaled (show (0 : ℝ) ≤ 0 from le_rfl)
    rw [zero_mul] at hx
    rw [mul_zero]
    exact hx.rename (by simp [channelWt, h])

private theorem combine_subst (θ : Fin n → WC)
    (c : Fin n → Slot B → MvPolynomial (Slot B) (ZMod p)) (i : Fin n) :
    W.map (inBlocks c) (combine θ i) =
      combine (fun j => W.map (aeval (c j)) (θ j)) i := by
  apply W.ext; intro r
  simp only [combine, W.slot_map, inBlocks_rename]

variable [NeZero d] [NeZero s]

private theorem combine_high (o : Orbit p B) (g : Fin n → Reduct d s p)
    (θ : Fin n → WC) (y : Fin n → W p s (ZMod p))
    (hθ : ∀ i, W.map (aeval (o.point (g i))) (θ i) = W.map C (y i) + centerVar p B)
    (f : WP (Fin n) s (ZMod p)) {r : ℝ}
    (hf : Jet y r f 0) :
    High (fun x => smallWt p x.2) r
      (inBlocks (fun i => o.point (g i)) (waeval (combine θ) f)) := by
  let center := combine (fun _ : Fin n => centerVar p B)
  have eq : inBlocks (fun i => o.point (g i)) (waeval (combine θ) f) =
      waeval center (shift y f) := by
    rw [algHom_waeval, waeval_shift]
    apply waeval_congr
    intro i
    rw [combine_subst]
    simp only [center, combine, hθ, map_add]
    congr 1
    apply W.ext; intro j
    simp only [W.slot_map, rename_C, MvPolynomial.algebraMap_eq]
  rw [eq]
  rw [Jet, sub_zero] at hf
  refine hf.aeval ?_
  rintro ⟨i, j⟩
  simp only [center, combine, W.slot_map, centerVar, rename_X]
  exact Low.X le_rfl

variable {σ : Type} [Fintype σ] {D : ℝ}

/-- Transfer operator: once the masks are fixed there is a single
constant-preserving linear substitution (not necessarily multiplicative)
for all input tuples. It carries a vanishing jet through any
radius into the corresponding residual condition. -/
theorem exists_transfer
    (o : Orbit p B) (mask : Fin n → Reduct d s p)
    (A : Fin n → σ → ℤ) (pol : Polarization A p s D (s * q * (p : ℝ)^(s-1))) :
    ∃ T : WP σ s (ZMod p) →ₗ[ZMod p] Out, T 1 = 1 ∧
      ∀ (z : σ → W p s (ZMod p)) (r : ℝ) (f),
        Deg (wt p) D f →
        Jet z r f 0 →
        Residual q o
          (fun i => mask i * central d (∑ x, (A i x : W p s (ZMod p)) * z x)) r (T f) := by
  choose θ hdeg hcenter using fun i => o.center (mask i)
  refine ⟨(waeval (combine θ)).toLinearMap.comp pol.T, by simp [pol.one], ?_⟩
  intro z r f hD hf
  change Residual _ _ _ _ (waeval (combine θ) (pol.T f))
  constructor
  · intro i
    refine (combine_deg θ hdeg (pol.T f) i (pol.deg f i)).mono ?_
    rw [← mul_assoc, ← mul_assoc, pow_two]
    gcongr
    exact B.le
  · refine combine_high _ _ θ (fun i => ∑ x, (A i x : W p s (ZMod p)) * z x)
      (fun i => hcenter i _) _ ?_
    simpa using (pol.jet hD Deg.zero hf)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
