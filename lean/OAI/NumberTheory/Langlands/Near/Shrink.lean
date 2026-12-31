module

public import OAI.NumberTheory.Langlands.Near.Flash

/-!
# Shrink to a small connected component
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open NearDisc Filter Topology

variable {p : ℕ} [Fact p.Prime]

/-- Multiplication by p^j. -/
def scale (j : ℕ) (x : D p) := (p : D p)^j * x

@[simp] lemma scale_zero (j : ℕ) : scale j (0 : D p) = 0 := mul_zero _

lemma scale_smul {G : Subgroup (Gp p)} (g : G) (j : ℕ) (x : D p) :
    scale j (g • x) = g • scale j x := by
  have h : g • (p : D p) = (p : D p) :=
    map_natCast (MulSemiringAction.toRingHom G (D p) g) _
  simp [scale, h, smul_mul', smul_pow']

lemma scale_injective (j : ℕ) : Function.Injective (scale (p:=p) j) :=
  fun _ _ => mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out (p:=p.Prime)).ne_zero))

lemma scale_eventually {P : D p → Prop} (j : ℕ)
    (h : ∀ᶠ x in 𝓝 0, P (scale j x)) : ∀ᶠ x in 𝓝 0, P x := by
  obtain ⟨e, ep, he⟩ := Metric.eventually_nhds_iff.mp h
  let z := (p : Cp p)^j
  have zp : z ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out (p:=p.Prime)).ne_zero)
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨min 1 e * ‖z‖, mul_pos (lt_min zero_lt_one ep) (norm_pos_iff.mpr zp), ?_⟩
  intro x hx
  rw [dist_zero_right] at hx
  have hi : ‖(x:Cp p) / z‖ < min 1 e := by
    rwa [norm_div, div_lt_iff₀ (norm_pos_iff.mpr zp)]
  let y : D p := ⟨_, (lt_min_iff.mp hi).1.le⟩
  have : scale j y = x := by
    ext
    simp [scale, y]
    exact mul_div_cancel₀ _ zp
  rw [← this]
  exact he (by rw [dist_zero_right]; exact (lt_min_iff.mp hi).2)

lemma analytic_scale (j : ℕ) ⦃a⦄ (ha : a ∈ analytic p) :
    Row.pull (scale j) a ∈ analytic p := by
  refine analytic_pull _ ?_ ha
  have : Row.pull (scale j) (coord p) = ((p : Cp p)^j) • coord p := by
    ext
    simp [scale]
  rw [this]
  exact (analytic p).smul_mem (coord_mem p) _

lemma analytic_single : Single (analytic p) := by
  intro f hf img x y
  have hz : f * (1-f) = 0 := by
    ext z
    rcases img z with e|e <;> simp [e]
  have : ‖f‖ * ‖1-f‖ = 0 := by
    rw [← analytic_mul _ hf _ (sub_mem (one_mem _) hf), hz, norm_zero]
  simp only [mul_eq_zero, norm_eq_zero, sub_eq_zero] at this
  rcases this with rfl|rfl <;> rfl

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

namespace Samples

variable (S : Samples (analytic p) H)

lemma small [Fintype H] {f} (hf : f ∈ S.A) (h0 : ∀ h, f (0,h) = 0) :
    ∃ j, ‖changeBase (scale j) f‖ < 1 := by
  obtain ⟨b, _, rfl, _⟩ := S.pin_divide 0 f hf h0
  have lt : ‖(p : Cp p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (Cp p)), norm_algebraMap', Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out (p:=p.Prime)).one_lt)
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) lt).mul_const ‖b‖
  rw [zero_mul] at t
  obtain ⟨j, hj⟩ := (t.eventually (gt_mem_nhds zero_lt_one)).exists
  refine ⟨j, lt_of_le_of_lt (Row.bound' ?_) hj⟩
  rintro ⟨x,h⟩
  simp [pin, scale, norm_mul]
  gcongr
  · exact mul_le_of_le_one_right (by positivity) x.property
  · exact Row.le _ _

variable [CompactSpace H]

def scaleTo (j : ℕ) := S.pull (scale j) (analytic_scale j)

lemma scale_leaf [DiskLaw] {V : Set H} (hv : V ∈ 𝓝 1) :
    ∃ j, ((S.scaleTo j).stabilizer 0 : Set H) ⊆ V := by
  obtain ⟨W, wv, wo, w1⟩ := mem_nhds_iff.mp hv
  obtain ⟨b, mb, b1, cut⟩ := S.isolate 0 wo.isClosed_compl.isCompact 1 (by simpa using w1)
  obtain ⟨U, hu⟩ := S.smooth mb
  have sub (h : H) (hh : code U h = 1) : h ∈ V := by
    apply wv
    by_contra ho
    have eq : b (0,h) = 1 := by
      have e := DFunLike.congr_fun (hu h ((QuotientGroup.eq_one_iff _).mp hh)) (0,1)
      simpa [b1] using e
    exact zero_ne_one ((cut h ho).symm.trans eq)
  obtain ⟨f, hf, f1, cut⟩ := (S.atLevel U).indicator 0 1
  have hp : ∀ k, f (0,k)^p = f (0,k) := by
    intro k
    by_cases e : k = 1
    · rw [e, f1, one_pow]
    · rw [cut k e, zero_pow (Fact.out (p:=p.Prime)).ne_zero]
  obtain ⟨j, hj⟩ := (S.atLevel U).small (sub_mem (pow_mem hf p) hf)
    (fun k => by simpa using sub_eq_zero.mpr (hp k))
  have hf' : changeBase (scale j) f ∈ ((S.scaleTo j).atLevel U).A :=
    S.mem_pull (scale j) (analytic_scale j) (show infl (code U) f ∈ S.A from hf)
  obtain ⟨e, he, flag, detects⟩ := ((S.scaleTo j).atLevel U).detect
    (show 0 < 1 by decide) hf' (by simpa using hj)
  have val (k : Cell U) : e (0,k) = 1 ↔ f (0,k) = 1 := by
    simpa using detects (0,k) (by simpa using hp k)
  refine ⟨j, fun h same => sub _ ?_⟩
  change (S.scaleTo j).Same (0,h) (0,1) at same
  have eq := same (f := infl (code U) e) he (fun _ => flag _)
  have : f (0, code U h) = 1 := by
    apply (val _).mp
    simpa [(val 1).mpr f1] using eq
  exact of_not_not fun ne => zero_ne_one ((cut _ ne).symm.trans this)

end Samples

namespace Twist

variable [CompactSpace H] {G : Subgroup (Gp p)} {ℓ n : ℕ} [Fact ℓ.Prime] (T : Twist G ℓ n H)

def scaleTo (j : ℕ) : Twist G ℓ n H where
  S := T.S.scaleTo j
  rho := T.rho
  inj := T.inj
  cont := T.cont
  c g x := T.c g (scale j x)
  cocycle g h x := by rw [T.cocycle, scale_smul]
  ride g x := T.ride g (scale j x)
  ride_eq g x k := by rw [scale_zero, T.ride_eq]
  stable g f hf := by
    apply T.S.pull_induction _ (analytic_scale j) hf
    · intro b hb
      convert! T.S.mem_pull _ (analytic_scale j) (T.stable g hb) using 1
      ext ⟨x,k⟩
      change g.val⁻¹ • b (scale j (g • x), _) = g.val⁻¹ • b (g • scale j x, _)
      rw [scale_smul]
    · intro a ha
      exact (T.S.scaleTo j).lift (analytic_twist _ ha)
    · intro _ _ h k
      rw [map_mul]
      exact mul_mem h k
    · intro _ _ h k
      rw [map_add]
      exact add_mem h k

variable (s : T.S.Section 0)

omit [IsTopologicalGroup H] [CompactSpace H] in
lemma on_leaf (g : G) (t : D p × H) (h : T.S.Same t (0,1)) :
    T.S.Same (T.act g t) (0,1) := by
  rw [← T.act_origin g]
  intro f hf flag
  have ht (x : D p × H) :
      twistRow g.val (T.act g) f x = f (T.act g x) := by
    change g.val⁻¹ • f (T.act g x) = _
    rcases flag (T.act g x) with e|e
    · rw [e, smul_zero]
    · rw [e, smul_one]
  rw [← ht, ← ht]
  exact h (T.stable g hf) (fun x => by rw [ht]; exact flag _)

def leaf : Twist G ℓ n (T.S.stabilizer 0) where
  S := s.leaf analytic_single
  rho := T.rho.comp (T.S.stabilizer 0).subtype
  inj := T.inj.comp Subtype.val_injective
  cont := T.cont.comp continuous_subtype_val
  c g x := (T.rho (s.atX (g • x)))⁻¹ * T.c g x * T.rho (s.atX x)
  cocycle g h x := by simp [mul_smul, T.cocycle, mul_assoc]
  ride g x k := ⟨(s.atX (g • x))⁻¹ * T.ride g x (s.atX x * k),
    (s.mem _ _).mpr (T.on_leaf g _ (s.same_embed (x,k)))⟩
  ride_eq g x k := by simp [T.ride_eq, s.origin, mul_assoc]
  stable g := by
    rintro _ ⟨f,hf,rfl⟩
    refine ⟨_, T.stable g hf, ?_⟩
    ext ⟨x,k⟩
    change g.val⁻¹ • f (_, T.ride g x (s.atX x * k)) =
      g.val⁻¹ • f (_, _ * (_⁻¹ * _))
    rw [mul_inv_cancel_left]
    rfl

variable [DiskLaw]

/-- Reduce to small matrix group and single leaf. To prove a statement at all
points near 0, suffice to prove it wherever a shrunken twist solves it via
change of basis. -/
lemma shrink {P : D p → Prop} {V : Set (Mat n ℚ_[ℓ])} (hv : V ∈ 𝓝 1)
    (step : ∀ {K : Type} [Group K] [TopologicalSpace K]
      [IsTopologicalGroup K] [CompactSpace K] (R : Twist G ℓ n K),
      (∀ k, (R.rho k).val ∈ V) → Single R.S.A → (∀ g, R.c g 0 = T.c g 0) →
      ∀ᶠ y in 𝓝 (0 : D p), ∀ x L, (∀ g : G, g • x = x →
        g • y = y ∧ T.c g x * L = L * R.c g y) → P x) :
    ∀ᶠ x in 𝓝 0, P x := by
  have v : {h | (T.rho h).val ∈ V} ∈ 𝓝 1 :=
    T.cont.continuousAt.preimage_mem_nhds (by simpa using hv)
  obtain ⟨j, hit⟩ := T.S.scale_leaf v
  apply scale_eventually j
  let T' := T.scaleTo j
  obtain ⟨l⟩ := T'.S.has_section analytic_single 0
  let R := T'.leaf l
  have e (g : G) (y) :
      R.c g y = (T'.rho (l.atX (g • y)))⁻¹ * T.c g (scale j y) * T'.rho (l.atX y) := rfl
  have init (g : G) : R.c g 0 = T.c g 0 := by simp [e, l.origin]
  filter_upwards [step R (fun k => hit k.property) l.single init] with y hy
  apply hy _ (T'.rho (l.atX y))
  intro g hg
  have h : g • y = y := scale_injective j (by rwa [scale_smul])
  exact ⟨h, by simp [e, h, mul_assoc]⟩

end Twist
end OAI.NumberTheory.Langlands.Near
