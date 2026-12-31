module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Packet

/-! Any ultralimit of consecutive dictionary blocks is still a basis. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Filter
open scoped InnerProductSpace Topology

lemma norm_v {K : Packet} (hK : K.Valid) {p} (hp : p ∈ K.sig.good) (j : ℤ) :
    ‖K.v p j‖ = 1 := by
  have h := hK.gram hp j j
  rw [inner_self_eq_norm_sq_to_K, sub_self, hK.sigValid.zero p hp] at h
  have : ‖K.v p j‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, Complex.ofReal_one]
    exact h
  nlinarith [norm_nonneg (K.v p j)]

private lemma of_gram {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    {ι : Type} [Fintype ι] {b c : ι → M} (hb : LinearIndependent ℂ b)
    (h : ∀ i j, ⟪b i, b j⟫_ℂ = ⟪c i, c j⟫_ℂ) : LinearIndependent ℂ c := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  apply Fintype.linearIndependent_iff.mp hb
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  have : ⟪∑ i, g i • c i, ∑ i, g i • c i⟫_ℂ = 0 := by simp [hg]
  simpa only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, h] using this

variable {K : Packet} {p : Nat.Primes} {I : Type}

lemma far_basis (u : Ultrafilter I) (h : K.Valid) (hp : p ∈ K.sig.good) (d : I → ℤ) :
    ∃ b : Module.Basis (K.Idx p) ℂ (K.V p),
      ∀ t, Tendsto (fun i => K.v p (d i + t.val)) u (𝓝 (b t)) := by
  have lim (t : K.Idx p) : ∃ y, Tendsto (fun i => K.v p (d i + t.val)) u (𝓝 y) := by
    have hy : ∀ᶠ i in u, K.v p (d i + t.val) ∈ Metric.sphere 0 1 :=
      .of_forall fun i => by simpa [Metric.mem_sphere] using norm_v h hp (d i + t.val)
    obtain ⟨y, -, h⟩ := (isCompact_sphere (0 : K.V p) 1).ultrafilter_le_nhds
      (u.map (fun i => K.v p (d i + t.val))) (le_principal_iff.mpr hy)
    exact ⟨_, h⟩
  choose y hy using lim
  have ind : LinearIndependent ℂ y := by
    refine of_gram (K.basis p 0).linearIndependent fun i j => ?_
    symm
    refine tendsto_nhds_unique ((hy i).inner (hy j)) (tendsto_const_nhds.congr' ?_)
    exact .of_forall fun a => by simp only [h.basis hp, h.gram hp, add_sub_add_left_eq_sub]
  refine ⟨Module.Basis.mk ind (ind.span_eq_top_of_card_eq_finrank' (by simp [Packet.Idx])).ge, fun t => ?_⟩
  rw [Module.Basis.mk_apply]
  exact hy t

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
