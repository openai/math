module

public import OAI.NumberTheory.Transcendence.Arith.Local.Action
import OAI.NumberTheory.Transcendence.Arith.Local.Ax

/-!
# Equivariant weights

To measure the ramification cost of an additive character with values in a finite group,
ask for an equivariant family of weights of sum one in Qpbar and bound their norms.
(For instance for a surjective character this amounts to bounding a trace-one element.)
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local.Sen

open IsUltrametricDist

variable {p : ℕ} [Fact p.Prime] {G : OpenSubgroup (GQp p)}
  {A B : Type*} [AddCommGroup A] [AddCommGroup B]

@[expose] public def AdditiveOn (χ : G → A) : Prop :=
  ∀ g h, χ (g * h) = χ g + χ h

private theorem AdditiveOn.reps {χ : G → A} (h : AdditiveOn χ) :
    ∃ s : A → G, ∀ g a, χ (s (a + χ g)) = χ g + χ (s a) := by
  -- Choose an origin on each orbit.
  let orbit (a : A) : Set A := {b | ∃ g, a = b + χ g}
  let base (S : Set A) : A := Classical.epsilon (· ∈ S)
  have hex (a) : ∃ g, a = base (orbit a) + χ g := by
    change base (orbit a) ∈ orbit a
    exact Classical.epsilon_spec ⟨a - χ 1, 1, (sub_add_cancel ..).symm⟩
  choose s hs using hex
  refine ⟨s, fun g a => ?_⟩
  have e : orbit (a + χ g) = orbit a := by
    ext b
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x/g, add_right_cancel (b := χ g) ?_⟩
      rw [hx, add_assoc, ← h, div_mul_cancel]
    · rintro ⟨x, hx⟩
      exact ⟨x*g, by rw [h, ← add_assoc, ← hx]⟩
  have hs1 := hs (a + χ g)
  rw [e] at hs1
  rw [add_comm (χ g) (χ (s a))]
  exact add_left_cancel (show _ = base (orbit a) + _ by rw [← hs1, ← add_assoc, ← hs])

variable [Fintype A] [Fintype B] {χ : G → A} {R : ℝ}

/-- Cost bound for an additive character. -/
@[expose] public def Cost (χ : G → A) (R : ℝ) : Prop :=
  ∃ w : A → Qpbar p, (∑ a, w a) = 1 ∧ (∀ a, ‖w a‖ ≤ R) ∧
    (∀ g : G, ∀ a, g.val (w a) = w (a + χ g))

namespace Cost

public theorem mono {R' : ℝ} (h : Cost χ R) (hle : R ≤ R') : Cost χ R' := by
  obtain ⟨w, hw, hb, he⟩ := h
  exact ⟨w, hw, fun a => (hb a).trans hle, he⟩

public theorem trivial (h : ∀ g, χ g = 0) : Cost χ 1 := by
  classical
  refine ⟨fun a => if a = 0 then 1 else 0, by simp, ?_, ?_⟩
  · intro; dsimp only; split <;> simp
  · intro g a; rw [h, add_zero]; dsimp only; split <;> simp

/-- Combine coordinate bounds. -/
public theorem pi {I : Type*} [Fintype I] [DecidableEq I] {χ : G → I → A}
    (h : ∀ i, Cost (fun g => χ g i) R) :
    Cost χ (R ^ Fintype.card I) := by
  choose w hsum hb he using h
  refine ⟨fun a => ∏ i, w i (a i), ?_, ?_, ?_⟩
  · rw [← Fintype.prod_sum]
    simp [hsum]
  · intro a
    rw [norm_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => hb i (a i))).trans (by simp)
  · simp [map_prod, he]

/-- Descent. Given bounds for a first character and (on its kernel) a second
character, bound the second character on the whole group by averaging. -/
public theorem descend (hχ : AdditiveOn χ) (hw : Cost χ R)
    {H : OpenSubgroup (GQp p)} (hle : H ≤ G) (hker : ∀ g, χ g = 0 → g.val ∈ H)
    {ψ : G → B} (hψ : AdditiveOn ψ)
    {S : ℝ} (hv : Cost (fun g : H => ψ ⟨_, hle g.prop⟩) S) :
    Cost ψ (R * S) := by
  obtain ⟨s, hs⟩ := hχ.reps
  obtain ⟨w, hsum, hb, he⟩ := hw
  obtain ⟨v, hsum', hb', he'⟩ := hv
  have he'' (g : G) (hg : χ g = 0) (b : B) : g.val (v b) = v (b + ψ g) :=
    he' ⟨_, hker g hg⟩ b
  let f (g : G) (b : B) := g.val (v (b - ψ g))
  have hcongr {g g'} (hg : χ g = χ g') (b) : f g b = f g' b := by
    obtain ⟨u, rfl⟩ : ∃ u, g = g' * u := ⟨_, (mul_inv_cancel_left g' g).symm⟩
    rw [hχ, add_eq_left] at hg
    change g'.val (u.val _) = g'.val (v _)
    rw [he'' u hg, hψ, ← sub_sub, sub_add_cancel]
  refine ⟨fun b => ∑ a, w a * f (s a) b, ?_, ?_, ?_⟩
  · have sumf (g : G) : ∑ b, f g b = 1 := by
      unfold f
      rw [← map_sum, show ∑ b, v (b - ψ g) = ∑ b, v b from
        (Equiv.subRight (ψ g)).sum_comp v, hsum', map_one]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sumf, mul_one]
    exact hsum
  · intro b
    refine norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty fun a _ => ?_
    unfold f
    rw [norm_mul, norm_gqp_apply]
    exact mul_le_mul (hb _) (hb' _) (norm_nonneg _) ((norm_nonneg _).trans (hb a))
  · intro g b
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.addRight (χ g)) _ _ fun a => ?_
    rw [map_mul, he, Equiv.coe_addRight,
      hcongr (g := s (a + χ g)) (g' := g * s a) (by rw [hs, hχ])]
    unfold f
    rw [hψ, ← sub_sub, add_sub_cancel_right]
    rfl

end Cost

@[expose] public def axFactor (p : ℕ) : ℝ := (p : ℝ) ^ (p / (p - 1 : ℝ)^2)

public theorem one_le_axFactor : 1 ≤ axFactor p := one_le_ax_factor p

omit [Fintype A] in
private theorem ax_equivariant (hχ : AdditiveOn χ) {ε : ℝ} (hε : 0 < ε)
    (x : A → ℂ_[p]) (hx : ∀ g : G, ∀ a, ‖g.val • x a - x (a + χ g)‖ ≤ ε) :
    ∃ y : A → Qpbar p, (∀ g : G, ∀ a, g.val (y a) = y (a + χ g)) ∧
      (∀ a, ‖(y a : ℂ_[p]) - x a‖ ≤ ε * axFactor p) := by
  obtain ⟨s, hs⟩ := hχ.reps
  let φ : G →* Multiplicative A := MonoidHom.mk' (Multiplicative.ofAdd ∘ χ) hχ
  let H := φ.ker.map G.toSubgroup.subtype
  have hz (a) : ∃ z : Qpbar p, (∀ g ∈ H, g z = z) ∧
      ‖x a - z‖ ≤ ε * axFactor p := by
    apply ax_cp _ _ hε
    rintro _ ⟨g, hg, rfl⟩
    simpa only [show χ g = 0 from hg, add_zero] using! hx g a
  choose z hz hb using hz
  have congr {g g'} (hg : χ g = χ g') (a) : g.val (z a) = g'.val (z a) := by
    obtain ⟨u, rfl⟩ : ∃ u, g = g' * u := ⟨_, (mul_inv_cancel_left g' g).symm⟩
    rw [hχ, add_eq_left] at hg
    change g'.val (u.val (z a)) = _
    rw [hz a u.val ⟨u, hg, rfl⟩]
  refine ⟨fun a => (s a).val (z (a - χ (s a))), fun g a => ?_, fun a => ?_⟩
  · dsimp only
    rw [hs, ← sub_sub, add_sub_cancel_right]
    exact congr (g := g * s a) (by rw [hs, hχ]) _
  · rw [coe_gqp_apply]
    have t := hx (s a) (a - χ (s a))
    rw [sub_add_cancel] at t
    rw [← sub_add_sub_cancel _ ((s a).val • x (a - χ (s a))) (x a)]
    refine (norm_add_le_max ..).trans (max_le ?_
      (t.trans (le_mul_of_one_le_right hε.le one_le_axFactor)))
    rw [← smul_sub, norm_smul_cp, norm_sub_rev]
    exact hb _

/-- Characters which become coboundaries to the full precision of their modulus
have uniformly bounded cost. -/
public theorem cost_of_coboundary {n : ℕ} [NeZero n] {χ : G → ZMod n}
    (hχ : AdditiveOn χ) (x : ℂ_[p])
    (hx : ∀ (g : G) (i : ℤ), (i : ZMod n) = χ g →
      ‖g.val • x - x - i‖ ≤ ‖(n : ℂ_[p])‖) :
    Cost χ (axFactor p) := by
  have hn : (n : ℂ_[p]) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hn' : (n : Qpbar p) ≠ 0 := by exact_mod_cast NeZero.ne n
  have he (g : G) (a : ZMod n) :
      ‖g.val • (x + a.val) - (x + (a + χ g).val)‖ ≤ ‖(n : ℂ_[p])‖ := by
    have h := hx g ((a + χ g).val - (a.val : ℤ)) (by simp)
    push_cast at h
    rw [smul_add, show g.val • (a.val : ℂ_[p]) = _ from
      map_natCast (MulSemiringAction.toRingHom _ _ g.val) a.val]
    convert h using 2
    abel
  obtain ⟨y, hy, hb⟩ := ax_equivariant hχ (norm_pos_iff.mpr hn)
    (fun a => x + a.val) he
  refine ⟨fun a => (y a - y (a + 1) + 1) / n, ?_, fun a => ?_, fun g a => ?_⟩
  · simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      show ∑ a, y (a + 1) = ∑ a, y a from Equiv.sum_comp (Equiv.addRight 1) y]
    simp [ZMod.card, hn']
  · have h0 : χ 1 = 0 := by simpa using (hχ 1 1)
    have t := hx 1 ((a + 1).val - a.val - (1 : ℤ)) (by simp [h0])
    push_cast at t
    rw [one_smul, sub_self] at t
    rw [← norm_algebraMap' ℂ_[p], map_div₀, map_natCast, norm_div, map_add, map_sub, map_one,
      div_le_iff₀ (norm_pos_iff.mpr hn), mul_comm (axFactor p)]
    change ‖(y a : ℂ_[p]) - y (a + 1) + 1‖ ≤ _
    rw [show ((y a : ℂ_[p]) - y (a + 1) + 1) =
      ((y a : ℂ_[p]) - (x + a.val)) - (y (a + 1) - (x + (a + 1).val)) +
        (0 - ((a + 1).val - a.val - 1)) by abel]
    refine (norm_add_le_max ..).trans (max_le ?_
      (t.trans (le_mul_of_one_le_right (norm_nonneg _) one_le_axFactor)))
    rw [sub_eq_add_neg (_ - _)]
    exact (norm_add_le_max ..).trans (max_le (hb _) ((norm_neg _).trans_le (hb _)))
  · simp only [map_div₀, map_add, map_sub, map_one, map_natCast, hy, add_right_comm a 1]

/-- For locally trivial `χ`, there is a gap: sufficiently near-optimal (< just over one)
bounds yield integral weights. -/
public theorem cost_one {H : OpenSubgroup (GQp p)} (hle : H ≤ G)
    (hχ : ∀ g : G, g.val ∈ H → χ g = 0) (h : ∀ r : ℝ, 1 < r → Cost χ r) :
    Cost χ 1 := by
  let K := IntermediateField.fixedField H.toSubgroup
  have : FiniteDimensional ℚ_[p] K := (InfiniteGalois.isOpen_iff_finite K).mp (by
    have e : K.fixingSubgroup = H.toSubgroup :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨_, H.isClosed⟩
    rw [e]
    exact H.isOpen)
  have := FiniteDimensional.proper ℚ_[p] K
  obtain ⟨z, hz⟩ := NormedField.exists_one_lt_norm K
  let S := (Metric.closedBall (0 : K) 1)ᶜ
  have hS (x : K) : x ∈ S ↔ 1 < ‖x‖ := by simp [S]
  obtain ⟨x, hx, he⟩ := (isOpen_closedBall _ one_ne_zero).isClosed_compl.exists_infDist_eq_dist
    ⟨z, (hS z).mpr hz⟩ 0
  obtain ⟨r, hr, hr'⟩ := exists_between ((hS x).mp hx)
  obtain ⟨w, hw, hb, hg⟩ := h r hr
  refine ⟨w, hw, fun a => ?_, hg⟩
  have ha : w a ∈ K := IntermediateField.mem_fixedField_iff _ _ |>.mpr (by
    intro g hmem
    simpa [hχ ⟨g, hle hmem⟩ hmem] using hg ⟨g, hle hmem⟩ a)
  by_contra! hlt
  have hdist := (he.symm.trans_le <| Metric.infDist_le_dist_of_mem ((hS ⟨w a, ha⟩).mpr hlt))
  rw [dist_zero_left, dist_zero_left] at hdist
  exact ((hb a).trans_lt hr').not_ge hdist

open IsLocalRing in
/-- Integral weights imply vanishing on inertia (for mod-`p` characters). -/
public theorem Cost.eq_zero_of_inertia {χ : G → ZMod p} (h : Cost χ 1)
    (g : G) (hg : g.val ∈ inertia p) : χ g = 0 := by
  obtain ⟨w, hsum, hb, he⟩ := h
  let w' a : integers (Qpbar p) := ⟨w a, hb a⟩
  have hsum' : ∑ a, w' a = 1 := by
    ext
    simpa [w'] using hsum
  let v a := residue _ (w' a)
  have hsumv : ∑ a, v a = 1 := by simp only [v, ← map_sum, hsum', map_one]
  have shift (a) : v (a + χ g) = v a := by
    have h' : g.val • w' a = w' (a + χ g) := Subtype.ext (he g a)
    unfold v
    rw [← h', ResidueField.residue_smul]
    exact mem_inertia.mp hg _
  let i : ZMod p →+* res (Qpbar p) := ZMod.castHom (dvd_refl p) _
  have hbar := Equiv.sum_comp (Equiv.addRight (χ g)) (fun a => i a * v a)
  simp only [Equiv.coe_addRight, shift, map_add, add_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hsumv, mul_one, add_eq_left] at hbar
  exact i.injective (hbar.trans (map_zero i).symm)

end OAI.NumberTheory.Transcendence.Arith.Local.Sen
