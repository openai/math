module
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Accuracy
import OAI.NumberTheory.Langlands.Witt.Adic

/-!
# Polynomial approximation of a Witt coordinate with exact specialization
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

open _root_.OAI.NumberTheory.Langlands.Witt Polynomial Filter
variable {G : Ground} {F : FieldOver G}

private lemma p_mul_mixed {x : F.W} {s : ℝ} {L : ℕ}
    (h : x ∈ mixed F s L) : (G.p : F.W) * x ∈ mixed F s (L+1) := by
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp h
  rw [mul_add]
  refine add_mem (Submodule.mem_sup_left (Ideal.mul_mem_left _ _ hy))
    (Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ?_))
  rw [pow_succ']
  exact mul_dvd_mul_left _ (Ideal.mem_span_singleton.mp hz)

private lemma residue_poly (t x : unitBall F.K) (f : G.k[X])
    (ht : ‖t‖ < 1) (h : ‖x - aeval t f‖ < 1) :
    aeval (0 : G.k) f = F.residue x := by
  have h0 (u : unitBall F.K) (hu : ‖u‖ < 1) : F.residue u = 0 :=
    F.residue_eq.mpr (by rw [map_zero,sub_zero]; exact hu)
  rw [← h0 t ht, aeval_algHom_apply]
  exact (sub_eq_zero.mp ((map_sub ..).symm.trans (h0 _ h))).symm

lemma eventually_approx_witt
    (t : ℕ → unitBall F.K) (small : ∀ i, ‖t i‖ < 1)
    (ha : ∀ x : unitBall F.K, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in atTop, ∃ f : G.k[X], ‖x - aeval (t i) f‖ < ε)
    (s : ℝ) (L : ℕ) (x : F.W) :
    ∀ᶠ i in atTop, ∃ w : WittVector G.p G.k[X],
      WittVector.map (aeval (0 : G.k)).toRingHom w =
        WittVector.map F.residue.toRingHom x ∧
      x - WittVector.map (aeval (t i)).toRingHom w ∈ mixed F s L := by
  induction L generalizing x with
  | zero =>
    apply Eventually.of_forall
    intro _
    refine ⟨WittVector.map C (WittVector.map F.residue.toRingHom x), ?_,
      Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr (by rw [pow_zero]; exact one_dvd _))⟩
    ext
    simp
  | succ L ih =>
    let c := x.coeff 0
    obtain ⟨y,hy⟩ := p_dvd_sub x
    have e : x = G.p * y + WittVector.teichmuller G.p c := (sub_eq_iff_eq_add.mp hy)
    filter_upwards [ih y, ha c (min 1 (Real.exp ((G.p:ℝ)^(L+1) * -s)))
      (lt_min zero_lt_one (Real.exp_pos _))] with i hw hf
    obtain ⟨w,hw,hwm⟩ := hw
    obtain ⟨f,hf⟩ := hf
    obtain ⟨h1,h2⟩ := lt_min_iff.mp hf
    refine ⟨G.p * w + WittVector.teichmuller G.p f, ?_, ?_⟩
    · rw [e]
      simp only [map_add, map_mul, map_natCast, WittVector.map_teichmuller, hw]
      exact congrArg (fun z => _ + WittVector.teichmuller G.p z)
        (residue_poly _ _ _ (small _) h1)
    · rw [e, map_add, map_mul, map_natCast, WittVector.map_teichmuller,
        add_sub_add_comm, ← mul_sub]
      exact add_mem (p_mul_mixed hwm) (teich_accurate _ h2.le)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
