module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Project
import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.NumberTheory.Langlands.WittVector.Unit
import OAI.NumberTheory.Langlands.BallField

/-!
# Final scalar projection for E

Pick a column v which keeps the winning row short under all translates.
By compactness this is only finite avoidance. Use infinitely many residues.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands

open FF Filter

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
local notation "F" => Tilt p (Cp p)

open IntermediateField in
lemma exists_residues : ∃ f : ℕ → unitBall F,
    Pairwise fun i j => ‖f i - f j‖ = 1 := by
  let k := AlgebraicClosure (ZMod p)
  let := ZMod.algebra F p
  let e : k →ₐ[ZMod p] F := IsAlgClosed.lift
  have he (x : k) (hx : x ≠ 0) : ‖e x‖ = 1 := by
    let S := (ZMod p)⟮x⟯
    let y : S := ⟨x, mem_adjoin_simple_self (ZMod p) x⟩
    have : FiniteDimensional (ZMod p) S :=
      adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
    have : Finite S := Module.finite_of_finite (ZMod p)
    let := Fintype.ofFinite S
    have hy : y ≠ 0 := fun h => hx (congrArg Subtype.val h)
    have hn := FiniteField.pow_card_sub_one_eq_one y hy
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one
      (Nat.sub_pos_of_lt (Fintype.one_lt_card (α := S))).ne').mp
    change ‖e (S.val y)‖ ^ _ = _
    rw [← norm_pow, ← map_pow, ← map_pow, hn, map_one, map_one, norm_one, one_pow]
  have bound (x : k) : ‖e x‖ ≤ 1 := by
    by_cases h : x = 0
    · simp [h]
    · exact (he x h).le
  let t := Infinite.natEmbedding k
  refine ⟨fun i => ⟨_, bound (t i)⟩, fun i j h => ?_⟩
  change ‖e (t i) - e (t j)‖ = 1
  rw [← map_sub]
  exact he _ (sub_ne_zero.mpr (t.injective.ne h))

lemma separators : ∃ f : ℕ → A, Pairwise fun i j => IsUnit (f i - f j) := by
  obtain ⟨f,h⟩ := exists_residues (p := p)
  refine ⟨fun i => WittVector.teichmuller p (f i), fun i j hn => ?_⟩
  dsimp only
  rw [WittVector.isUnit_iff_coeff_zero, unitBall.isUnit_iff]
  change ‖WittVector.constantCoeff (WittVector.teichmuller p (f i) - WittVector.teichmuller p (f j))‖ = _
  rw [map_sub]
  simpa using h hn

section

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

lemma avoid_one {f : ℕ → R} (hf : Pairwise fun i j => IsUnit (f i - f j))
    (S : Submodule R M) {x y : M} (h : x ∉ S ∨ y ∉ S) :
    ∀ᶠ i in cofinite, x + f i • y ∉ S := by
  apply Set.Subsingleton.finite
  simp only [Set.Subsingleton, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
  intro i hi j hj
  by_contra hn
  have hz := S.sub_mem hi hj
  rw [add_sub_add_left_eq_sub, ← sub_smul] at hz
  have hy : y ∈ S := by
    obtain ⟨z,hz'⟩ := (hf hn).exists_left_inv
    simpa only [smul_smul, hz', one_smul] using S.smul_mem z hz
  have hx : x ∈ S := by simpa using S.sub_mem hi (S.smul_mem (f i) hy)
  exact h.elim (· hx) (· hy)

lemma avoid {I : Type} {f : ℕ → R} (hf : Pairwise fun i j => IsUnit (f i - f j))
    (S : I → Submodule R M) (h : ∀ i, ∃ x, x ∉ S i)
    (t : Finset I) : ∃ x, ∀ i ∈ t, x ∉ S i := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert i t _ ih =>
    obtain ⟨x,hx⟩ := h i
    obtain ⟨y,hy⟩ := ih
    have : ∀ᶠ j in cofinite, ∀ k ∈ insert i t, x + f j • y ∉ S k := by
      rw [eventually_all_finset]
      intro k hk
      apply avoid_one hf
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact .inl hx
      · exact .inr (hy k hk)
    obtain ⟨_,hj⟩ := this.exists
    exact ⟨_,hj⟩

end

variable [Theory] [WittData]

/-- Ideal complementary to short. -/
def faint (s : Stage) (ε : ℝ) : Ideal A where
  carrier := {x | B.gauss 1 (chip x) < pRad p (ε*s.b)}
  zero_mem' := by simpa [B.gauss_zero] using pRad_pos p (ε*s.b)
  add_mem' {x y} hx hy := by
    simpa only [Set.mem_ofPred, map_add] using
      (B.gauss_add 1 (chip x) (chip y)).trans_lt (max_lt hx hy)
  smul_mem' a x hx := by
    rw [Set.mem_ofPred, smul_eq_mul, map_mul, B.gauss_mul]
    refine (mul_le_of_le_one_left (B.gauss_nonneg ..) ?_).trans_lt hx
    exact B.gauss_ofWitt_le (Region.mem_allPlus.mpr zero_lt_one) _

lemma not_faint (s : Stage) (ε : ℝ) (x : A) : x ∉ faint s ε ↔ short s ε x := by
  rw [short_iff]
  exact not_lt (α := ℝ)

lemma int_mem_faint (s : Stage) (ε : ℝ) (x : ℤ_[p])
    (hx : ‖x‖ < pRad p (ε*s.b)) : (trialRules p).ι x ∈ faint s ε := by
  change B.gauss _ (chip _) < _
  rw [chip_int, B.gauss_algebraMap]
  exact hx

open Topology

lemma direction {B : Blocks p} {s : Stage} {ε : ℝ} {M : Matrix Unit B.X A}
    {k : B.X} (hk : short s ε (M () k)) :
    ∃ v : Matrix B.X Unit A, ∀ g, short s ε ((M * ρ B g * v) () ()) := by
  let I : Ideal A := faint s ε
  let S (g : AbsGal ℚ) : Submodule A (Matrix B.X Unit A) :=
    { carrier := {v | (M * ρ B g * v) () () ∈ I}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        rw [Set.mem_ofPred, Matrix.mul_add, Matrix.add_apply]
        exact I.add_mem hx hy
      smul_mem' := by
        intro r x hx
        rw [Set.mem_ofPred, Matrix.mul_smul, Matrix.smul_apply]
        exact I.smul_mem r hx }
  let U (g : AbsGal ℚ) := {h | ∀ i j, (ρ B g - ρ B h) i j ∈ I}
  have cover (g : AbsGal ℚ) (_ : g ∈ Set.univ) : U g ∈ 𝓝 g := by
    change ∀ᶠ h in 𝓝 g, ∀ i j, (ρ B g - ρ B h) i j ∈ I
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [(B.continuous i j).continuousAt (Metric.ball_mem_nhds _
      (pRad_pos p (ε*s.b)))] with h hh
    change dist (B.ρ h i j) (B.ρ g i j) < _ at hh
    rw [dist_comm, dist_eq_norm_sub] at hh
    simpa only [map_sub] using! int_mem_faint s ε _ hh
  obtain ⟨t,_,ht⟩ := isCompact_univ.elim_nhds_subcover U cover
  obtain ⟨_,hf⟩ := separators (p := p)
  have good (g) : ∃ v, v ∉ S g := by
    obtain ⟨v,hv⟩ := witness hk g
    exact ⟨v,(not_faint ..).mpr hv⟩
  obtain ⟨v,hv⟩ := avoid hf S good t
  refine ⟨v, fun h => (not_faint ..).mp fun hbad => ?_⟩
  obtain ⟨g,hg,hdiff⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ h))
  apply hv g hg
  have hz : (M * (ρ B g - ρ B h) * v) () () ∈ I :=
    I.sum_mem fun _ _ => I.mul_mem_right _ (I.sum_mem fun _ _ => I.mul_mem_left _ (hdiff ..))
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply] at hz
  exact (I.sub_mem_iff_left hbad).mp hz

public theorem challengeE {B : Blocks p} {s : Stage} {ε : ℝ} {i : B.X} {J d : ℕ}
    {W : Fin J → A} (h : ∀ a, Nonempty (Volley B s ε d W a i)) (δ : ℝ) (hle : d ≤ s.b)
    (hd : δ * s.b + B.r * B.s * (s.b - (s.kx : ℝ)) ≤ J * (d : ℝ)) :
    (trialRules p).ChallengeE B s ε J δ := by
  let V (a) := (h a).some
  have good (a) : ∃ v : Matrix B.X Unit A, ∀ g, short s ε (((V a).err * ρ B g * v) () ()) := by
    obtain ⟨k,hk⟩ := (V a).hit
    exact direction (k := k) hk
  choose v hv using good
  refine ⟨i.1, d, substMatrix W (fun a => v a * Matrix.single () a (1 : A)), hle, hd,
    fun a => (V a).can _ _ fun g => ⟨_, hv a g, ?_⟩⟩
  rw [← Matrix.mul_assoc]
  ext ⟨⟩ j
  rw [Matrix.mul_apply, Fintype.sum_unique]
  simp [Matrix.single]

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
