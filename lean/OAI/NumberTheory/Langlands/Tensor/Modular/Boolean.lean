module

public import OAI.NumberTheory.Langlands.Tensor.Modular.Rank

/-!
# Boolean-gates criterion and modular comparison from restrictions
-/

public section

namespace OAI.NumberTheory.Langlands.Tensor.Modular

open Filter

variable {X K α β : Type} [Field K]
  {A : Format X α} {B : Format X β} {t : α → K} {u : β → K}

/-- The high-powers approximation as for Relation, with Boolean gates
and arbitrary scalars. -/
@[expose]
def SoftRate (A : Format X α) (t : α → K) (B : Format X β) (u : β → K) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, SoftRank
      (A.pow n) (tpow t n) (B.pow n) (tpow u n) (-c*n) (ε*n)

variable [NumberField K] [Finite X] [Finite β]

theorem Relation.soft (h : Relation A t B u) :
    SoftRate A t B u := by
  intro c hc ε hε
  obtain ⟨b, hb, e⟩ := h c hc (ε/2) (by positivity)
  filter_upwards [e, Gates.eventually_boolean X K hb.le (half_pos hε)] with n hn dig
  obtain ⟨ι, _, g, hf, hg, hd⟩ := approx_iff.mp hn
  refine ⟨∑ i, (g i).apply (tpow u n), ?_, hd⟩
  rw [show ε*n = ε/2*n + ε/2*n by ring]
  refine Rank.sum_const (fun i => ?_) hf
  obtain ⟨κ, _, g', z, hf', hg', he⟩ := dig (g i) (hg i)
  exact ⟨κ, inferInstance, g', z, hf', hg', he _⟩

/-- Any one gate has asymptotic Boolean rank zero. -/
theorem rank_of_gate (g : Gates B A K) {ε : ℝ} (hε : 0 < ε) [Finite α] :
    ∀ᶠ n : ℕ in atTop, Rank (A.pow n) (tpow (g.apply u) n)
      (B.pow n) (tpow u n) (ε*n) := by
  obtain ⟨g', b, z, hb, hg, he⟩ := g.exists_bounded
  filter_upwards [Gates.eventually_boolean X K hb hε] with n dig
  rw [he u, tpow_smul, ← Gates.power_apply]
  obtain ⟨ι, _, f, y, hr, hf, eq⟩ := dig (g'.power n) (hg.power n)
  exact Rank.smul ⟨ι, inferInstance, f, y, hr, hf, eq _⟩ _

variable [Nonempty X]

private theorem reduce {d r p q b C : ℝ}
    (h : SoftRank A t B u d r)
    (size : Fits β p) (hu : ∀ i, Bits (u i) q)
    (red : ∀ x : K, ∃ y, Bits y b ∧ Error (x-y) C) (hb : 0 ≤ b)
    (enough : r + (C + (p+q)) ≤ d) :
    Approx A t B u (d+1) b r := by
  obtain ⟨_, ⟨ι, _, g, z, hf, hg, rfl⟩, hd⟩ := h
  choose y hy he using fun i => red (z i)
  refine approx_iff.mpr ⟨ι, inferInstance, fun i => (g i).scale (y i),
    hf, fun i => (hg i).scale hb (hy i), fun a => ?_⟩
  simp only [Pi.sub_apply, Gates.scale_apply]
  rw [← sub_add_sub_cancel (t a) ((∑ i, z i • (g i).apply u) a)]
  apply (hd a).add
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib, ← sub_mul]
  exact (Error.sum (cost := fun _ => _)
    (fun i _ => (he i).mul ((hg i).apply_bits size hu a)) (hf.total _)).mono enough

theorem SoftRate.relation (h : SoftRate A t B u)
    (hu : ∀ i, IsIntegral ℤ (u i)) :
    Relation A t B u := by
  intro c hc ε hε
  obtain ⟨p, hp, size⟩ := exists_fits β
  obtain ⟨q, hq, bit⟩ := exists_bits u hu
  obtain ⟨M, hM, red⟩ := exists_reduce K
  let C := c+1+ε+p+q
  have hC : 0 < C := by unfold C; positivity
  refine ⟨M+C, by positivity, ?_⟩
  filter_upwards [h (c+1) (by positivity) ε hε, eventually_ge_atTop 1] with n hn hn'
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn'
  exact (reduce hn (size.pow n) (bits_tpow bit n)
    (red (C*n) (by positivity)) (by positivity) (by unfold C; linarith)).mono
      (by linarith) (by nlinarith) le_rfl

variable [Finite α]

theorem relation_of_gate (g : Gates B A K) :
    Relation A (g.apply u) B u := by
  obtain ⟨d, hd, hint, hu⟩ := Modular.clear u
  apply Relation.of_smul hint
  apply SoftRate.relation _ hu
  intro c hc ε hε
  have eq : (g.scale d⁻¹).apply (d • u) = g.apply u := by
    rw [Gates.scale_apply, Gates.apply_smul, inv_smul_smul₀ hd]
  rw [← eq]
  filter_upwards [rank_of_gate (u := d • u) (g.scale d⁻¹) hε] with n h
  exact h.soft

omit [Finite α] [Finite β] in
theorem of_restricts {x y : Test X K} (h : Test.Restricts .trivial y x) : Modular x y := by
  intro α β _ _ A B t u e e'
  rw [e, e'] at h
  obtain ⟨g, rfl⟩ := h.gates
  exact relation_of_gate g

theorem Relation.modular (h : Relation A t B u)
    (ha : A.IsFull) (hb : B.IsFull) :
    Modular (Test.mk A t) (Test.mk B u) := by
  intro γ δ _ _ C D v w e e'
  exact (((of_restricts (.refl _)) e rfl).trans h ha).trans
    ((of_restricts (.refl _)) rfl e') hb

end OAI.NumberTheory.Langlands.Tensor.Modular
