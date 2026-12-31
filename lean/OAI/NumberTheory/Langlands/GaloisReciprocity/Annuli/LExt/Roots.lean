module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LExt.Root
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep.LocalCore
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LExt.Larger
import OAI.NumberTheory.Langlands.PadicIndices

/-!
# Root depths
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LExt

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime] (K : LExt p)

lemma depth_iff {M : Type} [NormedField M] {x : M} {d : ℝ} :
    Depth p x d ↔ Ram.depth ℚ_[p] x = d := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  rw [Ram.depth_of_ne_zero _ hx, norm_uniformizer_padic, WithTop.coe_inj, Real.log_inv,
    div_neg, ← (pRad_strictAnti p).injective.eq_iff,
    pRad_log p (norm_pos_iff.mpr hx)]
  rfl

lemma depth_ord {x : K} (hx : x ≠ 0) :
    Depth p x (ordInt x / (ramIndex ℚ_[p] K : ℝ)) :=
  depth_iff.mpr (Ram.depth_eq_div_ramIndex ℚ_[p] K hx)

lemma depth_unif {π : K} (hπ : IsUnif π) : Depth p π (K.ht 1) := by
  simpa [hπ.ordInt_eq, ht] using K.depth_ord hπ.ne_zero

/-- Inclusion in Cp via QpBar. -/
def inc : K →+* Cp p :=
  (algebraMap (QpBar p) (Cp p)).comp (algebraMap K (QpBar p))

@[simp] lemma norm_inc (x : K) : ‖K.inc x‖ = ‖x‖ := by
  simp [inc]

lemma root_eq {π : K} {g} {z} (hz : K.Root π g z) :
    z.sharp = K.inc (K.proj g π) := by
  rw [hz]
  change _ = algebraMap _ _ (K.proj g π : QpBar p)
  rw [K.coe_proj]

lemma norm_act (i : K.G) (x : K) : ‖i x‖ = ‖x‖ :=
  Ram.norm_apply (K := ℚ_[p]) (L := K) i x

lemma depth_root {π : K} (hπ : IsUnif π) {g z} (hz : K.Root π g z) :
    Depth p z (K.ht 1) := by
  rw [Depth, ← Tilt.norm_sharp, K.root_eq hz, K.norm_inc, K.norm_act]
  exact K.depth_unif hπ

lemma root_exists (π : K) (g : Gp p) : ∃ z, K.Root π g z := by
  -- As ArithmeticIntersections.Mixed.exists_sharp
  choose f hf using fun y : Cp p ↦ IsAlgClosed.exists_pow_nat_eq y (Fact.out : p.Prime).pos
  refine ⟨⟨fun n ↦ f^[n] (algebraMap _ _ (g π)), ?_⟩, rfl⟩
  intro n
  rw [Function.iterate_succ_apply', hf]

lemma sharp_err {z w : Tilt p (Cp p)} (hz : Deep p z 0) (hw : Deep p w 0) :
    Deep p ((z - w).sharp - (z.sharp - w.sharp)) 1 := by
  have e := Tilt.norm_sharp_add_sub_le (z - w) w
  rw [sub_add_cancel] at e
  apply Deep.symm
  rw [Deep, sub_sub, add_comm w.sharp, pRad, Real.rpow_neg (Nat.cast_nonneg p), Real.rpow_one]
  exact e.trans (mul_le_of_le_one_right (by positivity)
    (max_le (deep_zero_iff.mp (hz.sub hw)) (deep_zero_iff.mp hw)))

lemma sharp_deep {z w : Tilt p (Cp p)} (hz : Deep p z 0) (hw : Deep p w 0)
    {d} (hd : d ≤ 1) : Deep p (z - w) d ↔ Deep p (z.sharp - w.sharp) d := by
  have he := (sharp_err hz hw).mono hd
  rw [Deep, ← Tilt.norm_sharp]
  constructor
  · intro h
    simpa using Deep.sub (show Deep _ _ _ from h) he
  · intro h
    have := he.add h
    rwa [sub_add_cancel] at this

section Theory

variable [Theory p]

lemma depth_disp {π : K} (hπ : IsUnif π) {i : K.G} (hi : i ∈ K.tail 0) (hne : i ≠ 1) :
    Depth p (i π - π) (K.contact i) :=
  depth_iff.mpr ((K.displacement hπ hi).trans (K.coe_contact hne).symm)

lemma depth_touch {π : K} (hπ : IsUnif π) {i j : K.G}
    (hi : i⁻¹ * j ∈ K.tail 0) (hne : i ≠ j) :
    Depth p (i π - j π) (K.touch i j) := by
  apply Depth.symm
  rw [Depth, ← K.norm_act i⁻¹, map_sub]
  have h : i⁻¹ (i π) = π := i.symm_apply_apply π
  rw [h]
  exact K.depth_disp hπ hi (fun e ↦ hne (inv_mul_eq_one.mp e))

lemma roots_touch {π : K} (hπ : IsUnif π) {g h z w}
    (hz : K.Root π g z) (hw : K.Root π h w)
    (hi : (K.proj g)⁻¹ * K.proj h ∈ K.tail 0) (hne : K.proj g ≠ K.proj h)
    (hlt : K.touch (K.proj g) (K.proj h) < 1) :
    Depth p (z - w) (K.touch (K.proj g) (K.proj h)) := by
  have e : Depth p (z.sharp - w.sharp) (K.touch (K.proj g) (K.proj h)) := by
    rw [Depth, K.root_eq hz, K.root_eq hw, ← map_sub, K.norm_inc]
    exact K.depth_touch hπ hi hne
  have v := K.ht_nonneg zero_le_one
  rw [Depth, ← Tilt.norm_sharp]
  exact e.of_sub (sharp_err ((K.depth_root hπ hz).deep.mono v)
    ((K.depth_root hπ hw).deep.mono v)) hlt

lemma Cluster.depth {K : LExt p} {I : Type} {g : I → Gp p} {c} (h : K.Cluster c g) (hc : 0 ≤ c)
    {π : K} (hπ : IsUnif π) {z : I → Tilt p (Cp p)} (hz : ∀ i, K.Root π (g i) (z i))
    (hlt : ∀ k, K.contact k < 1) {i j} (hij : i ≠ j) :
    Depth p (z i - z j) (K.touch (K.proj (g i)) (K.proj (g j))) :=
  K.roots_touch hπ (hz _) (hz _) (K.tail_anti hc (h.mul_mem _ _))
    (fun e ↦ hij (h.inj e)) (hlt _)

end Theory

open Sweep

lemma depth_rat {x : K} {d} (h : Depth p x d) : RatDepth d :=
  h.unique (K.depth_ord h.ne_zero) ▸
    RatDepth.div ⟨ordInt x, by simp⟩ (RatDepth.natCast _)

lemma cp_approx (x : Cp p) (d : ℝ) :
    ∃ a : QpBar p, Deep p (x - algebraMap _ _ a) d := by
  obtain ⟨a, h⟩ := (Cp.denseRange p).exists_dist_lt x (pRad_pos p d)
  exact ⟨a, by simpa [Deep, dist_eq_norm] using h.le⟩

lemma cp_rat {x : Cp p} {d} (h : Depth p x d) : RatDepth d := by
  obtain ⟨a, ha⟩ := cp_approx x (d + 1)
  obtain ⟨L, hL⟩ := (eventually_mem a).exists
  apply L.depth_rat (x := ⟨a, hL⟩)
  rw [Depth, ← L.norm_inc]
  exact h.of_sub ha.symm (lt_add_one d)

lemma tilt_rat (p : ℕ) [Fact p.Prime] : RatValue p (Tilt p (Cp p)) where
  rat x _ hx := cp_rat (x := x.sharp) (by rwa [Depth, Tilt.norm_sharp])
  full _ := by
    rintro ⟨q, rfl⟩
    exact ⟨_, Tilt.depth_scale p q⟩

variable [Theory p]

lemma contact_rat (i : K.G) : RatDepth (K.contact i) := by
  by_cases hi : i ∈ K.tail 0
  · obtain rfl | h := eq_or_ne i 1
    · rw [K.contact_one]
      exact .zero
    exact K.depth_rat (K.depth_disp (isUnif_uniformizer K) hi h)
  · rw [K.outside_inertia hi]
    exact .zero

lemma ht_rat {c} (hc : 0 ≤ c) (r : RatDepth c) : RatDepth (K.ht c) := by
  have t : RatDepth (K.tax c) := by
    rw [eq_sub_of_add_eq (K.tax_add_out hc)]
    apply r.sub
    classical
    let := Fintype.ofFinite {i // i ∉ K.tail c}
    rw [out, finsum_eq_sum_of_fintype]
    exact .sum (fun i _ ↦ K.contact_rat _)
  have n : (Nat.card (K.tail c) : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  simpa [tax, mul_div_cancel_left₀ _ n] using t.div (.natCast (Nat.card (K.tail c)))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LExt
