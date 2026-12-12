module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalGenericAI
public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalAPI
import OAI.NumberTheory.Transcendence.Modularity.Aut.GDecomp

/-!
# Local Hecke identities

* Iwahori-spherical identities (assembly node `Hecke`) including
  over arbitrary commutative rings;
* lowering level for unramified central character;
* pair of degeneracy maps;
* assembly node `Spherical` from classification, elementary PS geometry
  and three Iwahori-type statements `IwahoriInputs`.
-/

@[expose] public section
noncomputable section

open Nat (Primes)
open Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Modularity.GLq

open Function

variable {q : Primes}

theorem K0_eq_z_mul {m} (hm : 0 < m) {g} (hg : g ∈ K0 q m) :
    ∃ u h, h ∈ K1 q m ∧ g = z q (uq q u) * h := by
  obtain ⟨x, y, a', b, hx, hy, ha, hb, rfl⟩ := gauss_K0 q g hm hg
  obtain ⟨u, rfl⟩ := (uq_range ..).mpr hb
  refine ⟨u, n q x * a q a' * a q ((uq q u)⁻¹) * l q y, ?_, ?_⟩
  · exact mul_mem (mul_mem (mul_mem (by simpa) (by simpa)) (by simp)) (by simpa)
  · rw [← mul_assoc, ← mul_assoc, G2.z_comm, mul_assoc (_ * _) (z q _),
      G2.z_comm _ (a q _), ← G2.a_d, map_inv, inv_mul_cancel_left]

section Ring

variable {R : Type*} [CommRing R] {π : Rep R (GLq q)} {v : π}

theorem U_covariance {m} (hm : 0 < m) {g} (hg : g ∈ K1 q m) {c : R}
    (hv : ∀ h, h ∈ K1 q m → h ∈ K0 q (m+1) → h.det = g.det → π.ρ h v = c • v) :
    π.ρ g (U π v) = c • U π v := by
  obtain ⟨σ, hσ⟩ := na_perm_K1 q g hm hg
  rw [U_apply, map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv σ _ _ fun i => ?_
  obtain ⟨h, hh, he⟩ := hσ i
  have hd : h.det = g.det := by
    have := congrArg Matrix.GeneralLinearGroup.det he.symm
    simp only [map_mul, G2.det_n, one_mul] at this
    rwa [mul_comm g.det, mul_right_inj] at this
  have hl : h 1 0 = g 1 0 * q := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun t : GLq q => t 1 0) he.symm
  have hb : h ∈ K0 q (m+1) := by
    refine (mem_K0 ..).mpr ⟨K1_le _ _ hh, ?_⟩
    rw [hl, norm_mul, norm_q, pow_succ]
    exact mul_le_mul_of_nonneg_right ((mem_K1 ..).mp hg).2.1 (r_pos q).le
  rw [← act_mul, he, act_mul, hv h hh hb hd, map_smul]

theorem U_K1 {m} (hm : 0 < m) (hv : v ∈ π.Fixed (K1 q m)) :
    U π v ∈ π.Fixed (K1 q m) :=
  π.mem_Fixed.mpr fun _ hg =>
    (U_covariance hm hg (c := 1) (fun h hh _ _ =>
      (π.mem_Fixed.mp hv h hh).trans (one_smul ..).symm)).trans (one_smul ..)

theorem U_lower {m} (hm : 0 < m) (hv : v ∈ π.Fixed (K0 q (m+1))) :
    U π v ∈ π.Fixed (K1 q m) :=
  π.mem_Fixed.mpr fun _ hg =>
    (U_covariance hm hg (c := 1) (fun h _ hh _ =>
      (π.mem_Fixed.mp hv h hh).trans (one_smul ..).symm)).trans (one_smul ..)

theorem z_U (u) (v : π) :
    π.ρ (z q u) (U π v) = U π (π.ρ (z q u) v) := by
  simp only [U_apply, map_sum, ← act_mul, G2.z_comm]

theorem K_to_I : π.Fixed (K q) ≤ π.Fixed (I q) := π.Fixed_anti (K0_le ..)

theorem W_I (hv : v ∈ π.Fixed (I q)) : π.ρ (W q) v ∈ π.Fixed (I q) :=
  act_normal (W_normal q) hv

theorem W_twice (hv : v ∈ π.Fixed (I q)) :
    π.ρ (W q) (π.ρ (W q) v) = S π v := by
  rw [← act_mul, ← sq, W_sq, ← mul_neg_one, map_mul, act_mul,
    π.mem_Fixed.mp hv _ (by simp), S_apply]

theorem trI_nw (v : π) : trI π v = ∑ i, π.ρ (nw q i) v := by
  simp [trI_apply, Fintype.sum_option]

theorem trI_mem_K (hv : v ∈ π.Fixed (I q)) : trI π v ∈ π.Fixed (K q) := by
  apply π.mem_Fixed.mpr
  intro g hg
  obtain ⟨σ, hσ⟩ := nw_perm q g hg
  rw [trI_nw, map_sum]
  refine Fintype.sum_equiv σ _ _ fun i => ?_
  have := congrArg (π.ρ (nw q (σ i))) (π.mem_Fixed.mp hv _ (hσ i))
  rwa [← act_mul, mul_inv_cancel_left, act_mul] at this

theorem trI_K (hv : v ∈ π.Fixed (K q)) : trI π v = ((q : ℕ) + 1) • v := by
  simp [trI_nw, fun i => π.mem_Fixed.mp hv _ (nw_mem q i)]

theorem trI_W_eq (hv : v ∈ π.Fixed (I q)) :
    trI π (π.ρ (W q) v) = U π v + π.ρ (W q) v := by
  rw [trI_apply, add_comm, U_apply]
  simp_rw [← act_mul, nw_mul_W, act_mul, π.mem_Fixed.mp hv _ (by simp : z q (-1) ∈ I q)]

theorem W_formula (p : Primes) : W p = w p * a p (πq p) := by simp [Units.ext_iff]

theorem trI_W_K (hv : v ∈ π.Fixed (K q)) : trI π (π.ρ (W q) v) = T π v := by
  rw [trI_W_eq (K_to_I hv), W_formula, G2.w_a, act_mul, π.mem_Fixed.mp hv _ (w_mem_K _), T_apply]

theorem T_K (hv : v ∈ π.Fixed (K q)) : T π v ∈ π.Fixed (K q) :=
  trI_W_K hv ▸ trI_mem_K (W_I (K_to_I hv))

end Ring

theorem Hecke.assemblyStep : Hecke where
  U_mem := U_K1
  T_mem := T_K
  W_mem := W_I
  W_W := W_twice
  trI_mem := trI_mem_K
  trI_fixed := trI_K
  trI_W := trI_W_K
  trI_W_I := trI_W_eq

variable {π : Rep.{0} ℂ (GLq q)} {χ : X q}

/-- With unramified central character, no difference between
K₁ and K₀ vectors. -/
theorem IsCentral.fixed_K1 (h : IsCentral π χ) (hu : iner q χ = 1)
    {m} (hm : 0 < m) : π.Fixed (K1 q m) = π.Fixed (K0 q m) := by
  refine le_antisymm (fun v hv => π.mem_Fixed.mpr fun g hg => ?_)
    (π.Fixed_anti (K1_le_K0 ..))
  obtain ⟨u, k, hk, rfl⟩ := K0_eq_z_mul hm hg
  rw [act_mul, π.mem_Fixed.mp hv _ hk, h, ← iner_apply, hu, SmChar.one_apply, one_smul]

theorem IsCentral.i_of_U (h : IsCentral π χ) (hu : iner q χ = 1)
    {m v} (hv : v ∈ π.Fixed (K1 q (m+1))) {c : ℂ} (hc : c ≠ 0)
    (he : U π v = c • v) : v ∈ π.Fixed (I q) := by
  induction m with
  | zero =>
    rw [h.fixed_K1 hu (by omega)] at hv
    exact hv
  | succ m ih =>
    rw [h.fixed_K1 hu (by omega)] at hv
    have hk := U_lower (by omega) hv
    rw [he] at hk
    exact ih ((Submodule.smul_mem_iff _ hc).mp hk)

/-! ## Inverting U at Iwahori level -/

theorem q_ne_zero (p : Primes) : (p : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr p.prop.ne_zero

theorem trI_K_cpx {v : π} (hv : v ∈ π.Fixed (K q)) : trI π v = ((q : ℂ)+1) • v := by
  rw [trI_K hv, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_add, Nat.cast_one]

theorem W_eq_from_U {v : π} (hv : v ∈ π.Fixed (I q)) :
    (q : ℂ)⁻¹ • trI π (U π v) - U π v = π.ρ (W q) v := by
  rw [eq_sub_of_add_eq (trI_W_eq hv).symm, map_sub, trI_K_cpx (trI_mem_K (W_I hv)),
    add_smul, one_smul, add_sub_cancel_right, inv_smul_smul₀ (q_ne_zero q), sub_sub_cancel]

theorem trI_twist (χ : X q) (v : π) : trI (twist π χ) v = trI π v := by
  rw [trI_apply, trI_apply]
  exact congrArg (v + ·) (Finset.sum_congr rfl fun i _ => by
    rw [twist_ρ, map_mul, G2.det_n, G2.det_w, one_mul, map_one, one_smul])

theorem U_twist (χ : X q) (v : π) : U (twist π χ) v = χ (πq q) • U π v := by
  rw [U_apply, U_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [twist_ρ, map_mul, G2.det_n, G2.det_a, one_mul, LinearMap.smul_apply]

theorem W_eq_from_U_det {v : π} (χ : X q)
    (hv : ∀ g ∈ I q, π.ρ g v = χ g.det • v) :
    (q : ℂ)⁻¹ • trI π (U π v) - U π v = π.ρ (W q) v := by
  have hw : v ∈ (twist π χ⁻¹).Fixed (I q) :=
    Rep.mem_Fixed _ |>.mpr fun g hg => by
      rw [twist_ρ, LinearMap.smul_apply, hv g hg, SmChar.inv_apply,
        inv_smul_smul₀ (χ.ne_zero _)]
  have h := W_eq_from_U hw
  rw [trI_twist, U_twist, twist_ρ, det_W, LinearMap.smul_apply, map_smul, smul_comm,
    ← smul_sub] at h
  exact smul_right_injective _ (SmChar.ne_zero _ _) h

open scoped MonoidAlgebra

def algU (q : Primes) : ℂ[GLq q] :=
  ∑ j : Fin q, MonoidAlgebra.of ℂ _ (n q j.val * a q (πq q))

theorem algU_action (π : Rep.{0} ℂ (GLq q)) :
    π.ρ.asAlgebraHom (algU q) = U π := by
  simp only [algU, U, map_sum, Representation.asAlgebraHom_of]

def algTrI (q : Primes) : ℂ[GLq q] :=
  1 + ∑ j : Fin q, MonoidAlgebra.of ℂ _ (n q j.val * w q)

theorem algTrI_action (π : Rep.{0} ℂ (GLq q)) :
    π.ρ.asAlgebraHom (algTrI q) = trI π := by
  simp only [algTrI, trI, map_add, map_one, map_sum, Representation.asAlgebraHom_of]

def algInvI (q : Primes) : ℂ[GLq q] :=
  MonoidAlgebra.of ℂ _ (W q)⁻¹ * ((q : ℂ)⁻¹ • algTrI q - 1)

theorem algInvI_U {v : π} (χ : X q)
    (hv : ∀ g ∈ I q, π.ρ g v = χ g.det • v) :
    π.ρ.asAlgebraHom (algInvI q) (U π v) = v := by
  rw [algInvI, map_mul, Representation.asAlgebraHom_of, map_sub, map_one, map_smul,
    algTrI_action, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, W_eq_from_U_det χ hv, ← act_mul, inv_mul_cancel, act_one]

/-! ## Degeneracy pair -/

theorem Generic.w_k_nondup (h : Generic π)
    {v} (hv : v ∈ π.Fixed (K q)) (hw : π.ρ (W q) v ∈ π.Fixed (K q)) : v = 0 := by
  apply h.eq_zero_of_level (m := 0) (by simpa)
  intro x hx
  have he : W q * n q x = l q (-(q * x)) * W q := by
    rw [W_formula, mul_assoc, G2.a_n, val_πq, ← mul_assoc, G2.w_n, mul_assoc]
  have hl : l q (-(q * x)) ∈ K q := by
    rw [l_mem_K, norm_neg, norm_mul, norm_q, ← le_inv_mul_iff₀ (r_pos q)]
    simpa using hx
  have hh : π.ρ (W q) (π.ρ (n q x) v) = π.ρ (W q) v := by
    rw [← act_mul, he, act_mul, π.mem_Fixed.mp hw _ hl]
  have := congrArg (π.ρ (W q)⁻¹) hh
  simpa only [← act_mul, inv_mul_cancel_left, inv_mul_cancel, act_one] using this

local notation "XK" => π.Fixed (K q)
local notation "XIw" => π.Fixed (I q)

variable (π)
def pairIn : XK × XK →ₗ[ℂ] XIw where
  toFun p := ⟨p.1 + π.ρ (W q) p.2, (XIw).add_mem (K_to_I p.1.property)
    (W_I (K_to_I p.2.property))⟩
  map_add' _ _ := Subtype.ext (by simp [add_add_add_comm])
  map_smul' _ _ := Subtype.ext (by simp [smul_add])

def pairOut : XIw →ₗ[ℂ] XK × XK where
  toFun v :=
    (⟨trI π v, trI_mem_K v.property⟩,
     ⟨trI π (π.ρ (W q) v), trI_mem_K (W_I v.property)⟩)
  map_add' _ _ := Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))
  map_smul' _ _ := Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))

variable {π}

theorem Generic.pairIn_injective (h : Generic π) : Injective (pairIn π) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, y⟩ he
  have he' : (x : π) + π.ρ (W q) y = 0 := congrArg Subtype.val he
  have hy : (y : π) = 0 := by
    apply h.w_k_nondup y.property
    rw [eq_neg_of_add_eq_zero_right he']
    exact neg_mem x.property
  rw [hy, map_zero, add_zero] at he'
  exact Prod.ext (Subtype.ext he') (Subtype.ext hy)

theorem Generic.finrank_k_le (h : Generic π) :
    2 * Module.finrank ℂ XK ≤ Module.finrank ℂ XIw := by
  have := h.adm.finite _ (isOpen_K q)
  have := h.adm.finite _ (co_I q).isOpen
  rw [two_mul, ← Module.finrank_prod]
  exact LinearMap.finrank_le_finrank_of_injective h.pairIn_injective

theorem Generic.pairOut_bijective (h : Generic π)
    (hd : Module.finrank ℂ XIw = 2 * Module.finrank ℂ XK)
    {t s : ℂ} (ht : ∀ v ∈ XK, T π v = t • v) (hs : ∀ v, S π v = s • v)
    (hgap : t^2 ≠ ((q : ℂ)+1)^2 * s) :
    Bijective (pairOut π) := by
  have := h.adm.finite _ (isOpen_K q)
  have := h.adm.finite _ (co_I q).isOpen
  rw [two_mul, ← Module.finrank_prod] at hd
  suffices hi : Injective (pairOut π) from
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩
  rw [injective_iff_map_eq_zero]
  intro v he
  obtain ⟨⟨x,y⟩, rfl⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd.symm).mp h.pairIn_injective v
  have h1 : trI π (x + π.ρ (W q) y) = 0 := congrArg (fun p => p.1.val) he
  have h2 : trI π (π.ρ (W q) (x + π.ρ (W q) y)) = 0 := congrArg (fun p => p.2.val) he
  rw [map_add, trI_K_cpx x.property, trI_W_K y.property, ht _ y.property] at h1
  rw [map_add, W_twice (K_to_I y.property), hs, map_add, trI_W_K x.property,
    ht _ x.property, map_smul, trI_K_cpx y.property] at h2
  have hz : t^2 • (y : π) = (((q : ℂ)+1)^2 * s) • (y : π) := by
    rw [sq, sq, mul_assoc, mul_comm _ s, mul_smul, eq_neg_of_add_eq_zero_right h1,
      smul_neg, smul_comm t, ← smul_neg, neg_eq_of_add_eq_zero_right h2, smul_smul s, smul_smul]
  have hy : (y : π) = 0 := by
    by_contra hn
    exact hgap (smul_left_injective ℂ hn hz)
  have hq : (q : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  rw [hy, smul_zero, add_zero, smul_eq_zero, or_iff_right hq] at h1
  exact (congrArg (pairIn π) (show (x,y) = 0 from Prod.ext (Subtype.ext h1)
    (Subtype.ext hy))).trans (map_zero _)

theorem mem_wSpace {c} {v : π} :
    v ∈ wSpace π c ↔ v ∈ XIw ∧ π.ρ (W q) v = c • v := by
  simp [wSpace, sub_eq_zero]

theorem finrank_wSpace_of_pair (h : Bijective (pairOut π))
    (c : ℂ) (hc : ∀ v, S π v = c^2 • v) :
    Module.finrank ℂ (wSpace π c) = Module.finrank ℂ XK := by
  let f : wSpace π c →ₗ[ℂ] XK :=
    (trI π).restrict (fun _ hv => trI_mem_K (mem_wSpace.mp hv).1)
  refine (LinearEquiv.ofBijective f ⟨?_,?_⟩).finrank_eq
  · rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨hi, hw⟩ := mem_wSpace.mp v.property
    have ht : trI π v = 0 := congrArg Subtype.val hv
    have : (⟨v.val,hi⟩ : XIw) = 0 := by
      apply h.1
      rw [map_zero]
      exact Prod.ext (Subtype.ext ht) (Subtype.ext (show trI π (π.ρ (W q) v) = 0 by
        rw [hw, map_smul, ht, smul_zero]))
    exact Subtype.ext (congrArg (fun x : XIw => x.val) this)
  · intro x
    obtain ⟨v, hv⟩ := h.2 (x, c • x)
    have ht : trI π v = x := congrArg (fun p => p.1.val) hv
    have hs : trI π (π.ρ (W q) v) = c • x.val := congrArg (fun p => p.2.val) hv
    have hw : (⟨_, W_I v.property⟩ : XIw) = c • v := by
      apply h.1
      rw [map_smul, hv]
      refine Prod.ext (Subtype.ext hs) (Subtype.ext ?_)
      change trI π (π.ρ (W q) (π.ρ (W q) v)) = c • c • x.val
      rw [W_twice v.property, hc, map_smul, ht, sq, mul_smul]
    exact ⟨⟨v, mem_wSpace.mpr ⟨v.property, congrArg Subtype.val hw⟩⟩, Subtype.ext ht⟩

/-! ## Parameters and spherical formulas -/

variable {α β : X q}

theorem ν_uq (u : ℤ_[q]ˣ) : ν q (uq q u) = 1 := by simp [ν_apply]

theorem B_K_norm (b : B q) (hb : b.val ∈ K q) :
    ‖(tl q b).val‖ = 1 ∧ ‖(br q b).val‖ = 1 := by
  obtain ⟨hm, hd⟩ := (mem_K ..).mp hb
  rw [det_B, Units.val_mul, norm_mul, G2.val_tl, G2.val_br] at hd
  rw [G2.val_tl, G2.val_br]
  exact ⟨le_antisymm (hm ..) (hd ▸ mul_le_of_le_one_right (norm_nonneg _) (hm ..)),
    le_antisymm (hm ..) (hd ▸ mul_le_of_le_one_left (norm_nonneg _) (hm ..))⟩

theorem BothUnram.psChar_K (hu : BothUnram α β) (b : B q) (hb : b.val ∈ K q) :
    psChar α β b = 1 := by
  obtain ⟨ht, hr⟩ := B_K_norm b hb
  obtain ⟨u, hu'⟩ := (uq_range ..).mpr ht
  obtain ⟨v, hv⟩ := (uq_range ..).mpr hr
  rw [psChar_apply, ← hu', ← hv, ν_uq, one_mul, ← iner_apply, ← iner_apply, hu.1, hu.2]
  simp

theorem psEval_U (v : PS α β) :
    psEval α β 1 (U (PS α β) v) = α (πq q) * psEval α β 1 v := by
  have ha := psEval_a (πq q) 1 v
  rw [mul_one, ν_πq] at ha
  rw [U_apply, map_sum]
  conv_lhs => arg 2; ext; rw [psEval_eval, psEval_n, ha]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_assoc _ (α _), mul_inv_cancel_left₀ (q_ne_zero _)]

theorem psEval_T (v : PS α β) :
    psEval α β 1 (T (PS α β) v) = Satake α β * psEval α β 1 v := by
  have hd := psEval_d (πq q) 1 v
  rw [mul_one] at hd
  rw [T_apply, map_add, psEval_U, psEval_eval, hd, Satake, add_mul]

theorem psEval_injective_K : Set.InjOn (psEval α β 1) ((PS α β).Fixed (K q)) := by
  intro v hv v' hv' he
  apply ps_ext
  intro g
  obtain ⟨b, hb, k, hk, rfl⟩ := iwasawa q g
  rw [psEval_B ⟨b, hb⟩, psEval_B ⟨b, hb⟩, ← psEval_eval k, ← psEval_eval k,
    Rep.mem_Fixed _ |>.mp hv k hk, Rep.mem_Fixed _ |>.mp hv' k hk, he]

theorem ps_T_K {v : PS α β} (hv : v ∈ (PS α β).Fixed (K q)) :
    T (PS α β) v = Satake α β • v :=
  psEval_injective_K (T_K hv) (Submodule.smul_mem _ _ hv) (by rw [map_smul, psEval_T, smul_eq_mul])

theorem IsPS.T_K (hp : IsPS π α β) {v} (hv : v ∈ XK) :
    T π v = Satake α β • v := by
  obtain ⟨e⟩ := hp
  exact (show Injective e.hom' from e.injective) (by rw [map_T, map_smul, ps_T_K (e.hom'.mem_Fixed hv)])

theorem IsCentral.S_eq (hc : IsCentral π (ν q * α * β)) (v) :
    S π v = centVal α β • v := by
  rw [S_apply, hc, SmChar.mul_apply, SmChar.mul_apply, ν_πq, centVal, div_eq_mul_inv,
    mul_assoc, mul_comm (q : ℂ)⁻¹]

theorem IsPS.k_ne_bot [Principal] (hp : IsPS π α β) (hu : BothUnram α β) :
    XK ≠ ⊥ := by
  obtain ⟨f, hf, -, hk⟩ := Principal.exists_sec _ (isOpen_K q) 1
    (IsLocallyConstant.const _) hu.psChar_K
  obtain ⟨e⟩ := hp
  obtain ⟨x, rfl⟩ := e.surjective f
  have hx : x ∈ XK := π.mem_Fixed.mpr fun g hg =>
    e.injective ((e.map_ρ ..).trans ((hk ⟨g,hg⟩).trans (one_smul ℂ _)))
  intro he
  rw [he, Submodule.mem_bot] at hx
  change psEval α β 1 (e x) = 1 at hf
  simp [hx] at hf

theorem IsPS.gap [Classify] (hp : IsPS π α β) (h : Generic π)
    (hu : BothUnram α β) :
    Satake α β ^ 2 ≠ ((q : ℂ)+1)^2 * centVal α β := by
  have h1 : (q : ℂ)*α (πq q) ≠ β (πq q) := fun he =>
    Classify.ps_regular h hp (X_ext q (by rw [hu.1, map_mul, iner_ν, hu.2, one_mul])
      (by rw [SmChar.mul_apply, ν_πq, ← he, inv_mul_cancel_left₀ (q_ne_zero _)]))
  have h2 : (q : ℂ)*β (πq q) ≠ α (πq q) := fun he =>
    Classify.ps_regular h (Classify.ps_symm h hp)
      (X_ext q (by rw [hu.2, map_mul, iner_ν, hu.1, one_mul])
        (by rw [SmChar.mul_apply, ν_πq, ← he, inv_mul_cancel_left₀ (q_ne_zero _)]))
  intro he
  rw [centVal, Satake, ← mul_div_assoc, eq_div_iff (q_ne_zero _)] at he
  apply mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2)
  linear_combination -he

/-! ## Reduction to three Iwahori type statements -/

class IwahoriInputs : Prop where
  detectable {q : Primes} {π : Rep.{0} ℂ (GLq q)} (h : Generic π) :
    π.Fixed (I q) ≠ ⊥ ↔ HasIner π 1 1
  bound {q : Primes} {π : Rep.{0} ℂ (GLq q)} (h : Generic π) :
    Module.finrank ℂ (π.Fixed (I q)) ≤ 2
  st_eval {q : Primes} {π : Rep.{0} ℂ (GLq q)} (h : Generic π)
    {χ : X q} {f : π.Hom' (PS χ (χ / ν q))} (hf : f ≠ 0) {v} (hv : v ∈ π.Fixed (I q))
    (he : psEval _ _ 1 (f v) = 0) : v = 0

theorem Generic.k_pos_iff (h : Generic π) :
    0 < Module.finrank ℂ XK ↔ XK ≠ ⊥ :=
  have := h.adm.finite _ (isOpen_K q)
  Module.finrank_pos_iff.trans Submodule.nontrivial_iff_ne_bot

theorem Generic.i_pos_iff (h : Generic π) :
    0 < Module.finrank ℂ XIw ↔ XIw ≠ ⊥ :=
  have := h.adm.finite _ (co_I q).isOpen
  Module.finrank_pos_iff.trans Submodule.nontrivial_iff_ne_bot

section
variable [IwahoriInputs]

theorem IsSt.i_ne_bot (hp : IsSt π χ) (h : Generic π) (hu : iner q χ = 1) :
    XIw ≠ ⊥ :=
  (IwahoriInputs.detectable h).mpr ⟨_, _, hp.param, hu, by rw [map_div, hu, iner_ν, div_one]⟩

theorem IsSt.i_dim_le (hp : IsSt π χ) (h : Generic π) :
    Module.finrank ℂ XIw ≤ 1 := by
  obtain ⟨f, hf⟩ := hp
  let L := (psEval _ _ 1).comp (f.toLinearMap.comp (XIw).subtype)
  have hL : Injective L := (injective_iff_map_eq_zero _).mpr fun v hv =>
    Subtype.ext (IwahoriInputs.st_eval h hf v.property hv)
  simpa using LinearMap.finrank_le_finrank_of_injective hL

theorem IsSt.k_bot (hp : IsSt π χ) (h : Generic π) : XK = ⊥ := by
  by_contra he
  have := h.k_pos_iff.mpr he
  have := h.finrank_k_le.trans (hp.i_dim_le h)
  omega

theorem IsSt.U_add_W (hp : IsSt π χ) (h : Generic π) {v} (hv : v ∈ XIw) :
    U π v + π.ρ (W q) v = 0 := by
  have ht := trI_mem_K (W_I hv)
  rwa [trI_W_eq hv, hp.k_bot h, Submodule.mem_bot] at ht

theorem IsSt.U_eq (hp : IsSt π χ) (h : Generic π) {v} (hv : v ∈ XIw) :
    U π v = χ (πq q) • v := by
  have hU : U π v ∈ XIw := by
    rw [eq_neg_of_add_eq_zero_left (hp.U_add_W h hv)]
    exact neg_mem (W_I hv)
  obtain ⟨f, hf⟩ := hp
  apply sub_eq_zero.mp
  apply IwahoriInputs.st_eval h hf (sub_mem hU (Submodule.smul_mem _ _ hv))
  rw [map_sub, map_U, map_smul, map_sub, map_smul, smul_eq_mul, psEval_U, sub_self]

theorem Generic.dims (h : Generic π) (hk : XK ≠ ⊥) :
    Module.finrank ℂ XK = 1 ∧ Module.finrank ℂ XIw = 2 := by
  have := h.k_pos_iff.mpr hk
  have := h.finrank_k_le
  have := IwahoriInputs.bound h
  omega

theorem Generic.ps_of_k (h : Generic π) (hk : XK ≠ ⊥) :
    ∃ α β, IsPS π α β ∧ BothUnram α β := by
  have hi : XIw ≠ ⊥ := ne_bot_of_le_ne_bot hk K_to_I
  obtain ⟨α, β, hps | ⟨hst, -⟩, ha, hb⟩ := (IwahoriInputs.detectable h).mp hi
  · exact ⟨_, _, hps, ha, hb⟩
  exact (hk (hst.k_bot h)).elim

theorem Generic.pair_exists_bijective [Classify]
    (h : Generic π) (hk : XK ≠ ⊥) : Bijective (pairOut π) := by
  obtain ⟨α, β, hp, hu⟩ := h.ps_of_k hk
  have hc := (hp.param.occurs h).central h
  obtain ⟨hd, he⟩ := h.dims hk
  exact h.pairOut_bijective (by rw [hd, he, mul_one]) (fun _ => hp.T_K)
    hc.S_eq (hp.gap h hu)

end

theorem Spherical.assemblyStep [IwahoriInputs] [Classify] [Principal] : Spherical where
  k_iff h := ⟨h.ps_of_k, by rintro ⟨_, _, hp, hu⟩; exact hp.k_ne_bot hu⟩
  k_dim h hk := (h.dims hk).1
  i_iff h := by
    constructor
    · intro hi
      obtain ⟨_,_,hp|⟨hp,-⟩,ha,hb⟩ := (IwahoriInputs.detectable h).mp hi
      · exact Or.inl (hp.k_ne_bot ⟨ha,hb⟩)
      · exact Or.inr ⟨_,hp,ha⟩
    · rintro (hk|⟨_,hp,hu⟩)
      · exact ne_bot_of_le_ne_bot hk K_to_I
      · exact hp.i_ne_bot h hu
  T_spherical _ _ _ hp _ hv := hp.T_K hv
  S_param h _ _ hp := ((hp.occurs h).central h).S_eq
  gap h _ _ hp := hp.gap h
  i_dim_spherical h hk := (h.dims hk).2
  w_dim_spherical h hk c hc :=
    (finrank_wSpace_of_pair (h.pair_exists_bijective hk) c hc).trans (h.dims hk).1
  w_k_nondup h := h.w_k_nondup
  trI_pair_exists {p σ} h x y hx hy := by
    by_cases hk : σ.Fixed (K p) = ⊥
    · rw [hk, Submodule.mem_bot] at hx hy
      exact ⟨0, zero_mem _, by rw [hx, map_zero], by rw [hy, map_zero, map_zero]⟩
    obtain ⟨x', he⟩ := (h.pair_exists_bijective hk).2 (⟨x,hx⟩, ⟨y,hy⟩)
    exact ⟨_, x'.property, congrArg (fun z => z.1.val) he, congrArg (fun z => z.2.val) he⟩
  trI_pair_ker {p σ} h hk x hx ht hw := by
    have he : (⟨x,hx⟩ : σ.Fixed (I p)) = 0 := by
      apply (h.pair_exists_bijective hk).1
      rw [map_zero]
      exact Prod.ext (Subtype.ext ht) (Subtype.ext hw)
    exact congrArg Subtype.val he
  i_dim_st h _ hp hu := le_antisymm (hp.i_dim_le h)
    (h.i_pos_iff.mpr (hp.i_ne_bot h hu))
  W_st h _ hp _ _ hv := by rw [neg_smul, ← hp.U_eq h hv, eq_neg_iff_add_eq_zero, add_comm,
    hp.U_add_W h hv]
  U_st h _ hp _ := hp.U_eq h

end OAI.NumberTheory.Transcendence.Modularity.GLq
