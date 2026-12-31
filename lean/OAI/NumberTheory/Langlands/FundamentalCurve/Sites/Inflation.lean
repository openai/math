module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Flat

/-!
# Inflation and change of topology
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}
variable {S T : Type} {G H K J : Type}
  [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Group K] [TopologicalSpace K] [Group J] [TopologicalSpace J]
variable {σ : Sheeting G S} {τ : Sheeting K T} {s : S} {t : T}
variable {i : H →ₜ* G} {k' : J →ₜ* K}
variable {ι j : Type} [Fintype ι] [Fintype j] [DecidableEq ι] [DecidableEq j]

/-- Descent along a quotient map on groups. -/
theorem descends_iff {φ : G →ₜ* H} (q : Topology.IsQuotientMap φ) (ρ : G →ₜ* K) :
    (∃ τ : H →ₜ* K, ρ = τ.comp φ) ↔ ∀ g, φ g = 1 → ρ g = 1 := by
  constructor
  · rintro ⟨τ,rfl⟩ g e; simp [e]
  intro h
  choose r hr using q.surjective
  let f y := ρ (r y)
  have e g : f (φ g) = ρ g := by
    apply mul_inv_eq_one.mp
    unfold f
    rw [← map_inv, ← map_mul]
    exact h _ (by simp [hr])
  let τ : H →ₜ* K := {
    toFun := f
    continuous_toFun := q.continuous_iff.mpr (by
      rw [show f ∘ φ = ρ from funext e]
      exact ρ.continuous)
    map_one' := by simpa using e 1
    map_mul' y z := by
      obtain ⟨a,rfl⟩ := q.surjective y
      obtain ⟨b,rfl⟩ := q.surjective z
      rw [← map_mul, e, map_mul, e, e] }
  exact ⟨τ, DFunLike.ext _ _ (fun g => (e g).symm)⟩

theorem comp_surjective_injective {φ : G →ₜ* H} (surj : Function.Surjective φ) :
    Function.Injective (fun τ : H →ₜ* K => τ.comp φ) := by
  intro a b e
  ext y
  obtain ⟨g,rfl⟩ := surj y
  exact DFunLike.congr_fun e g


namespace FrameRep

/-- Full faithfulness for a surjection. -/
theorem intertwines_comp {φ : G →ₜ* H} (surj : Function.Surjective φ)
    (ρ : FrameRep H ι) (τ : FrameRep H j) (m) :
    Intertwines (ρ.comp φ) (τ.comp φ) m ↔ ρ.Intertwines τ m :=
  (@Function.Surjective.forall _ _ _ surj
    (fun h => m * (ρ h).val = (τ h).val * m)).symm

/-- The strict image is already full on all objects isomorphic to it
(in fact, closed under retracts). In particular applies to changing topology.
Thus strict descent criteria characterize essential image. -/
theorem descends_retract {φ : G →ₜ* H} (surj : Function.Surjective φ)
    (ρ : FrameRep G ι) (τ : FrameRep H j)
    {m} (h : ρ.Intertwines (τ.comp φ) m)
    {n : Matrix ι j ℂ} (e : n * m = 1) :
    ∃ υ : FrameRep H ι, ρ = υ.comp φ := by
  -- Values are determined continuously by τ-values.
  let f x := n * (τ x).val * m
  have hf g : f (φ g) = (ρ g).val := by
    have u : m * (ρ g).val = (τ (φ g)).val * m := h g
    unfold f
    rw [Matrix.mul_assoc, ← u, ← Matrix.mul_assoc, e, Matrix.one_mul]

  have ff x : f x * f x⁻¹ = 1 ∧ f x⁻¹ * f x = 1 := by
    obtain ⟨g,rfl⟩ := surj x
    rw [← map_inv, hf, hf, map_inv]
    exact ⟨Units.mul_inv _, Units.inv_mul _⟩
  let υ : FrameRep H ι := {
    toFun x := ⟨f x, f x⁻¹, (ff x).1, (ff x).2⟩
    map_one' := Units.ext (by change f 1 = 1; simpa using hf 1)
    map_mul' x y := Units.ext (by
      obtain ⟨a,rfl⟩ := surj x
      obtain ⟨b,rfl⟩ := surj y
      change f _ = f _ * f _
      rw [← map_mul, hf, map_mul, hf, hf, Units.val_mul])
    continuous_toFun := Units.continuous_iff.mpr (by
      have c : Continuous (fun u : FrameGL j => n * u.val * m) :=
        (continuous_const.matrix_mul Units.continuous_val).matrix_mul continuous_const
      refine ⟨c.comp τ.continuous, ?_⟩
      change Continuous (fun x => n * (τ x⁻¹).val * m)
      simp only [map_inv]
      exact c.comp τ.continuous.inv) }
  exact ⟨υ, DFunLike.ext _ _ (fun g => Units.ext (hf g).symm)⟩

end FrameRep


/-- Descent among representations continuous in a coarser topology:
once known to descend along ψ, further descent along φ is the kernel criterion. -/
theorem descends_further {φ : G →ₜ* H} (q : Topology.IsQuotientMap φ)
    {ψ : J →ₜ* G} (surj : Function.Surjective ψ)
    {ρ : J →ₜ* K} (h : ∃ τ : G →ₜ* K, ρ = τ.comp ψ) :
    (∃ υ : H →ₜ* K, ρ = υ.comp (φ.comp ψ)) ↔
      ∀ x, φ (ψ x) = 1 → ρ x = 1 := by
  constructor
  · rintro ⟨υ,rfl⟩ x e; simp [e]
  · intro h'
    obtain ⟨τ,rfl⟩ := h
    obtain ⟨υ,rfl⟩ := (descends_iff q τ).mpr (by
      intro g hg
      obtain ⟨x,rfl⟩ := surj g
      exact h' x hg)
    exact ⟨υ,rfl⟩

/-- Sheet counterpart to full faithfulness. -/
theorem SheetEquivariance.comp_iff {φ : G →ₜ* H} (surj : Function.Surjective φ)
    (σ : Sheeting H S) (τ : Sheeting H T) (f) :
    SheetEquivariance (σ.comp φ) (τ.comp φ) f ↔ SheetEquivariance σ τ f :=
  (@Function.Surjective.forall _ _ _ surj (fun h => ∀ s, f (σ h s) = τ h (f s))).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
