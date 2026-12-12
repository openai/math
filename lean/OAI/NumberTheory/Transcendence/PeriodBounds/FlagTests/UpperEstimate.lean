module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.PointwiseBound
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.RationalMatching
import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.EmbeddingLaws
import OAI.NumberTheory.Transcendence.Fields.Automorphism

/-!
# Upper backing

Cf. FlagTests.Matches, PeriodBounds.ExactCosts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open ExactCosts Arith Tensor OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Presentation Filter
attribute [local instance] Arith.primes_fact

lemma exact_mount (h : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPriceExtension) (v : RPlace) : ∃ m : Mount v, m.Exact := by
  cases v with
  | none => exact ⟨_, Mount.std_exact⟩
  | some p =>
    obtain ⟨_,⟨L⟩⟩ := h p.val
    exact ⟨_, Mount.base_exact p L⟩

private lemma skirt_of (z : Tensor.Flat.Profile) (R : Subfield ℂ) (σ : ℂ →+* ℂ) (o : Wheel)
    {F : Type} [Field F] (i : F →+* ℂ) (hi : R ≤ i.fieldRange)
    (v : RPlace) (hv : Here o.fire v)
    (j : F →+* completedAt v)
    (norm : ∀ x, o.v (σ (i x)) = ‖j x‖)
    (upper : ∀ {X : Type} [Fintype X] [Nonempty X]
      (L : Layout Plane X) (u : X → F),
      o.cost L (σ ∘ i ∘ u) ≤ z.ρ L (i ∘ u) * size v (j ∘ u) ^ o.t) :
    Skirt z R σ o := by
  rintro X _ _ L t h
  obtain ⟨u,rfl⟩ : ∃ u, t = i ∘ u := by
    choose u e using (show ∀ x, ∃ y, i y = t x from fun x => hi (h x))
    exact ⟨u, (funext e).symm⟩
  constructor
  · intro arch
    obtain rfl := hv.arch_iff.mp arch
    have e : eu (σ ∘ i ∘ u) = size none (j ∘ u) := by
      change eu _ = eu _
      have n (x) : ‖σ (i x)‖ = ‖j x‖ := by
        rw [← norm, show o.v = ValuationType.arch.v from congrArg ValuationType.v arch]; rfl
      exact le_antisymm (eu_mono fun _ => (n _).le) (eu_mono fun _ => (n _).ge)
    rw [e]
    exact upper ..
  · intro na good
    apply (upper L u).trans
    refine mul_le_of_le_one_right (z.nonneg ..)
      (Real.rpow_le_one (size_nonneg ..) ?_ o.t_pos.le)
    rw [size_norm (hv.arch_iff.not.mp na)]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun x => (norm _).symm.trans_le (good x))

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

lemma ways (B : ConicProfile K) : LocalEmbeddingBounds B where
  -- As Groups.Affine.Locus private conjugate_field, using Fields directly
  -- to keep dependencies modest.
  route ρ := by
    let f := B.incl.toRatAlgHom
    let g := ρ.toRatAlgHom
    have h : Algebra.trdeg ℚ K < Cardinal.aleph0 := by
      rw [trdeg_eq_zero]; exact Cardinal.aleph0_pos
    obtain ⟨σ,e⟩ := Fields.exists_extend (g.comp f.equivFieldRange.symm.toAlgHom)
      (.inl (f.equivFieldRange.trdeg_eq.symm.trans_lt h))
    exact ⟨σ.toAlgHom.toRingHom, fun a => (e (f.equivFieldRange a)).trans
      (congrArg g (f.equivFieldRange.symm_apply_apply a))⟩
  lies := by
    rintro f hf σ _ ⟨x,rfl⟩
    have h : IsAlgebraic ℚ x := Algebra.IsAlgebraic.isAlgebraic x
    exact hf _ (h.isIntegral.map (σ.comp B.incl).toRatAlgHom).isAlgebraic
  skirt := by
    intro v m t Q ρ upper σ h d
    apply skirt_of _ _ _ _ B.incl le_rfl v (Matches.here (m.agrees Q)) ρ
    · intro x
      rw [h]; exact m.norm _
    · intro X _ _ L u
      rw [show σ ∘ B.incl ∘ u = m.emb ∘ ρ ∘ u from funext (fun _ => h _)]
      exact (m.cost Q L _).trans_le (upper L u)

lemma Matches.skirt {S : Set RPlace} (D : Roof K S) {v} (o : Wheel)
    {Q : Warm v o.t} (h : Matches o.fire o.price Q) (cool : Cool D Q) :
    Skirt D.bench.z ⊥ (.id _) o := by
  apply skirt_of _ _ (.id _) _ (Rat.castHom ℂ) bot_le v h.here (Rat.castHom _) h.here
  intro X _ _ L u
  have g := (h L u).trans_le (cool L u)
  unfold ConicProfile.ρ at g
  simp only [Function.comp_def, map_ratCast] at g
  exact g

lemma Ceiling.skirt {S : Set RPlace} {D : Roof K S} {v}
    {ι : Type} {C : PriceSystem ι} (h : Ceiling D v C) :
    ∀ᶠ i in C.U, Skirt D.bench.z ⊥ (.id _) (C.wheel i) :=
  h.mono fun _ ⟨_,cool,e⟩ => e.skirt D _ cool

theorem LocalPriceBounds.of_prerequisites (h : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPriceExtension) : LocalPriceBounds where
  lift := h
  exactMount := exact_mount h
  ways := FlagTests.ways
  rational := Ceiling.skirt

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
