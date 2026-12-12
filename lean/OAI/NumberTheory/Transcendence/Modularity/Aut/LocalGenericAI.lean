module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalCongr
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmSimple
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Local generic preliminaries

* central character, twists and isomorphisms;
* no upper unipotent fixed vectors, and a quantitative version;
* if N acts trivially, the action factors through determinant;
* elementary PS embedding/twisting lemmas.
-/

@[expose] public section
noncomputable section

open Nat (Primes)
open Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Modularity.GLq

open Function

variable {q : Primes} {π σ : Rep.{0} ℂ (GLq q)} {α β χ : X q}

theorem Generic.congr (h : Generic π) (e : π.IsEquiv σ) : Generic σ := by
  obtain ⟨x, v, hv⟩ := h.nt
  exact ⟨h.ai.of_isEquiv e, x, e.equiv v, by rw [← e.equiv.map_ρ]; exact e.equiv.injective.ne hv⟩

theorem Generic.nontrivial (h : Generic π) : Nontrivial π := h.ai.nontrivial

/-- Determinant character. -/
def detCh (χ : X q) : SmChar (GLq q) := .pull Matrix.GeneralLinearGroup.det (by fun_prop) χ

theorem detCh_apply (χ : X q) (g) : detCh χ g = χ g.det := rfl

theorem Generic.twist (h : Generic π) (μ : X q) : Generic (GLq.twist π μ) := by
  obtain ⟨x, v, hv⟩ := h.nt
  exact ⟨h.ai.twist (detCh μ).lc, x, v, by rw [twist_ρ, G2.det_n, map_one, one_smul]; exact hv⟩

theorem IsCentral.unique [Nontrivial π] (h : IsCentral π α) (h' : IsCentral π β) :
    α = β := by
  obtain ⟨v, hv⟩ := exists_ne (0 : π)
  exact DFunLike.ext _ _ fun x => smul_left_injective ℂ hv ((h x v).symm.trans (h' x v))

theorem IsCentral.of_injective (h : IsCentral σ α) (f : π.Hom' σ) (hf : Injective f) :
    IsCentral π α := fun x v => hf (by rw [f.map_ρ, h, map_smul])

theorem central_exists (h : π.IsAI) : ∃! χ, IsCentral π χ := by
  have := h.nontrivial
  obtain ⟨χ, hl, hh⟩ := h.character_of_center (G2.continuous_z _)
    (fun x => Subgroup.mem_center_iff.mpr fun g => (G2.z_comm ..).symm)
  exact ⟨⟨χ, hl⟩, hh, fun _ h' => IsCentral.unique h' hh⟩

theorem IsCentral.twist (h : IsCentral π α) (μ) :
    IsCentral (GLq.twist π μ) (μ ^ 2 * α) := by
  intro x v
  rw [twist_ρ, G2.det_z, map_pow, SmChar.mul_apply, SmChar.pow_apply]
  change μ x ^ 2 • π.ρ _ _ = _
  rw [h, smul_smul]

/-! ## Embeddings into principal series -/

/-- Has a nonzero intertwiner to the principal series. -/
def Occurs (π : Rep.{0} ℂ (GLq q)) (α β : X q) : Prop :=
  ∃ f : π.Hom' (PS α β), f ≠ 0

theorem Occurs.not_super (p : Occurs π α β) : ¬ Super π := by
  obtain ⟨f, hf⟩ := p
  exact fun h => hf (h _ _ f)

theorem exists_occurs (h : ¬ Super π) : ∃ α β, Occurs π α β := by
  simpa only [Super, not_forall, Occurs] using h

theorem IsPS.occurs (p : IsPS π α β) [Nontrivial π] : Occurs π α β := by
  obtain ⟨e⟩ := p
  exact ⟨_, e.hom'.ne_zero e.injective⟩

theorem IsSt.occurs (p : IsSt π χ) : Occurs π χ (χ / ν q) := p

theorem IsPS.param (p : IsPS π α β) : HasParam π α β := Or.inl p

theorem IsSt.param (p : IsSt π χ) : HasParam π χ (χ / ν q) := Or.inr ⟨p, rfl⟩

theorem HasParam.occurs (p : HasParam π α β) (h : Generic π) : Occurs π α β := by
  have := h.nontrivial
  rcases p with p | ⟨p, rfl⟩ <;> exact p.occurs

theorem ps_ext {f g : PS α β} (h : ∀ x, psEval α β x f = psEval α β x g) : f = g :=
  Subtype.ext (funext h)

theorem psEval_B (b : B q) (g) (f : PS α β) :
    psEval α β ((b : GLq q) * g) f = psChar α β b * psEval α β g f :=
  ps_eval_B f b g

theorem psChar_eq (b : B q) (u v : ℚ_[q]ˣ)
    (hu : b.val 0 0 = u.val) (hv : b.val 1 1 = v.val) :
    psChar α β b = ν q u * α u * β v := by
  have hu' : tl q b = u := Units.ext ((G2.val_tl ..).trans hu)
  have hv' : br q b = v := Units.ext ((G2.val_br ..).trans hv)
  rw [psChar_apply, hu', hv']

theorem psEval_eq (b : GLq q) (hb : b ∈ B q) (u v : ℚ_[q]ˣ)
    (hu : b 0 0 = u.val) (hv : b 1 1 = v.val) (g) (f : PS α β) :
    psEval α β (b * g) f = ν q u * α u * β v * psEval α β g f :=
  (psEval_B ⟨b, hb⟩ g f).trans (congrArg (· * _) (psChar_eq _ _ _ hu hv))

theorem psEval_a (u g) (f : PS α β) :
    psEval α β (a q u * g) f = ν q u * α u * psEval α β g f := by
  rw [psEval_eq _ _ u 1, map_one, mul_one] <;> simp [G2.mem_B]

theorem psEval_d (u g) (f : PS α β) :
    psEval α β (d q u * g) f = β u * psEval α β g f := by
  rw [psEval_eq _ _ 1 u] <;> simp [G2.mem_B]

theorem psEval_n (x g) (f : PS α β) :
    psEval α β (n q x * g) f = psEval α β g f := by
  rw [psEval_eq _ _ 1 1] <;> simp [G2.mem_B]

theorem psEval_eval (g) (f : PS α β) :
    psEval α β 1 ((PS α β).ρ g f) = psEval α β g f := by rw [psEval_ρ, one_mul]

theorem psEval_nonzero {f : π.Hom' (PS α β)} (hf : f ≠ 0) :
    ∃ v, psEval α β 1 (f v) ≠ 0 := by
  contrapose! hf
  exact DFunLike.ext _ _ fun v => ps_ext fun g => by
    change psEval α β g (f v) = psEval α β g 0
    rw [map_zero, ← psEval_eval, ← f.map_ρ, hf]

theorem ps_central (α β : X q) : IsCentral (PS α β) (ν q * α * β) := by
  intro x f
  apply ps_ext
  intro g
  rw [psEval_ρ, ← G2.z_comm, map_smul, SmChar.mul_apply, SmChar.mul_apply, smul_eq_mul]
  exact psEval_eq _ (by simp [G2.mem_B]) _ _ (by simp) (by simp) g f

theorem Occurs.central (p : Occurs π α β) (h : Generic π) : IsCentral π (ν q * α * β) := by
  obtain ⟨f, hf⟩ := p
  exact (ps_central α β).of_injective f (h.irred.injective hf)

theorem IsSt.central (p : IsSt π χ) (h : Generic π) : IsCentral π (χ ^ 2) := by
  convert p.occurs.central h using 1
  rw [mul_comm (ν q), mul_assoc, mul_div_cancel, sq]

theorem det_B (b : B q) : b.val.det = tl q b * br q b := by
  apply Units.ext
  simp [Matrix.det_fin_two, (G2.mem_B ..).mp b.property]

theorem psChar_twist (μ α β : X q) (b) :
    psChar (μ * α) (μ * β) b = (detCh μ) b.val * psChar α β b := by
  rw [psChar_apply, psChar_apply, detCh_apply, det_B, map_mul,
    SmChar.mul_apply, SmChar.mul_apply]
  ring

/-- Twisting the principal series. -/
def psTwist (α β μ : X q) :
    (twist (PS α β) μ).Equiv' (PS (μ * α) (μ * β)) :=
  let e : PS α β ≃ₗ[ℂ] PS (μ * α) (μ * β) :=
    { toFun := fun f =>
        ⟨_, (detCh μ).lc.mul f.property.1, fun b g => by
          simp only [Pi.mul_apply, ps_eval_B, psChar_twist, map_mul]
          ring⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => mul_add ..)
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => mul_left_comm ..)
      invFun := fun f =>
        ⟨_, (detCh μ).lc.inv.mul f.property.1, fun b g => by
          simp only [Pi.mul_apply, Pi.inv_apply, ps_eval_B, psChar_twist, map_mul]
          field_simp⟩
      left_inv := fun _ => Subtype.ext (funext fun _ => inv_mul_cancel_left₀ (by simp) _)
      right_inv := fun _ => Subtype.ext (funext fun _ => mul_inv_cancel_left₀ (by simp) _) }
  Rep.equiv _ _ e fun g f => by
    apply ps_ext
    intro x
    rw [twist_ρ, psEval_ρ]
    change detCh μ x * (detCh μ g * psEval α β (x * g) f) =
      detCh μ (x * g) * psEval α β (x * g) f
    rw [map_mul, mul_assoc]

theorem IsPS.twist (h : IsPS π α β) (μ) :
    IsPS (GLq.twist π μ) (μ * α) (μ * β) :=
  (Rep.IsEquiv.twist h _).trans (psTwist _ _ _).isEquiv

theorem Occurs.twist (h : Occurs π α β) (μ) :
    Occurs (GLq.twist π μ) (μ * α) (μ * β) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨(psTwist _ _ _).postHom _ (f.twist _), ?_⟩
  rw [Ne, LinearEquiv.map_eq_zero_iff]
  intro h
  have he := DFunLike.congr_fun h
  exact hf (DFunLike.ext _ _ he)

theorem IsSt.twist (h : IsSt π χ) (μ) : IsSt (GLq.twist π μ) (μ * χ) := by
  unfold IsSt
  rw [mul_div_assoc]
  exact h.occurs.twist μ

theorem Super.twist (h : Super π) (μ) : Super (GLq.twist π μ) := by
  by_contra ht
  obtain ⟨a, b, hp⟩ := exists_occurs ht
  have hh := hp.twist μ⁻¹
  rw [twist_twist_eq, inv_mul_cancel, twist_one_eq] at hh
  exact hh.not_super h

/-! ## Unipotent invariants -/

open Matrix

open Matrix.SpecialLinearGroup in
theorem det_ker_le_of_unipotent {F : Type*} [Field F] (H : Subgroup (GL (Fin 2) F))
    (hn : ∀ x, G2.n F x ∈ H) (hl : ∀ x, G2.l F x ∈ H) :
    (GeneralLinearGroup.det).ker ≤ H := by
  intro g hg
  have hd := GeneralLinearGroup.det.mem_ker.mp hg
  let A : SpecialLinearGroup (Fin 2) F := ⟨g.val, by
    simpa using congrArg Units.val hd⟩
  rw [show g = toGL A from Units.ext rfl]
  refine SL2.transvection_induction (fun b => toGL b ∈ H) ?_ ?_ A
  · intro i j hij x
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · convert hn x using 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [transvection_coe]
    · convert hl x using 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [transvection_coe]
    · exact absurd rfl hij
  · intro b c hb hc
    rw [map_mul]
    exact H.mul_mem hb hc

theorem ρ_det_of_n (hn : ∀ x v, π.ρ (n q x) v = v) (g) :
    π.ρ g = π.ρ (a q g.det) := by
  have hker : GeneralLinearGroup.det.ker ≤ π.ρ.ker := by
    have hu (x) : n q x ∈ π.ρ.ker := π.ρ.mem_ker.mpr (LinearMap.ext (hn x))
    refine det_ker_le_of_unipotent _ hu fun x => ?_
    simpa only [G2.w_n, neg_neg, mul_inv_cancel_right] using
      (inferInstance : π.ρ.ker.Normal).conj_mem _ (hu (-x)) (w q)
  have he : π.ρ (g * (a q g.det)⁻¹) = 1 :=
    π.ρ.mem_ker.mp (hker (GeneralLinearGroup.det.mem_ker.mpr (by simp)))
  exact (by simpa only [← map_mul, inv_mul_cancel_right, one_mul] using
    congrArg (· * π.ρ (a q g.det)) he)

theorem finrank_one_of_not_generic (h : π.IsAI) (hn : ¬ Generic π) :
    Module.finrank ℂ π = 1 := by
  have hu (x v) : π.ρ (n q x) v = v :=
    not_ne_iff.mp fun hh => hn ⟨h, x, v, hh⟩
  exact h.finrank_one_of_commute fun g g' => by
    rw [ρ_det_of_n hu g, ρ_det_of_n hu g']
    exact ((Commute.all ..).map _).map _

section Stability
variable {R G : Type*} [CommRing R] [Group G] {P : Rep R G}

theorem act_mul (P : Rep R G) (g h) (x) : P.ρ (g*h) x = P.ρ g (P.ρ h x) := by
  rw [Rep.ρ_mul]
  rfl

theorem act_one (P : Rep R G) (x) : P.ρ 1 x = x := by rw [map_one]; rfl

theorem act_fixed {H K : Subgroup G} {g}
    (hg : ∀ k ∈ K, g⁻¹*k*g ∈ H)
    {x : P} (hx : x ∈ P.Fixed H) : P.ρ g x ∈ P.Fixed K :=
  P.mem_Fixed.mpr fun k hk => by
    rw [← act_mul, show k*g = g*(g⁻¹*k*g) by group, act_mul,
      P.mem_Fixed.mp hx _ (hg k hk)]

theorem act_normal {K : Subgroup G} {g} (hg : g ∈ Subgroup.normalizer (K : Set G))
    {x : P} (hx : x ∈ P.Fixed K) : P.ρ g x ∈ P.Fixed K :=
  act_fixed (fun k => (Subgroup.mem_normalizer_iff''.mp hg k).mp) hx

end Stability

theorem Generic.eq_zero_of_SL (h : Generic π) {v}
    (hv : v ∈ π.Fixed GeneralLinearGroup.det.ker) : v = 0 := by
  by_contra hn
  have ht : ⊤ ≤ π.Fixed GeneralLinearGroup.det.ker := by
    rw [← h.irred.cyclic_span hn, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact act_normal (by rw [Subgroup.normalizer_eq_top]; trivial) hv
  obtain ⟨x, w, hw⟩ := h.nt
  exact hw (π.mem_Fixed.mp (ht Submodule.mem_top) _ (by simp))

private theorem contracted {c : ℚ_[q]} (hc : ‖c‖ < 1) (P : ℚ_[q] → Prop)
    (h : ∀ᶠ x in 𝓝 0, P x) (hs : ∀ x, P (c * x) → P x)
    (x) : P x := by
  have ht : Tendsto (fun k : ℕ => c^k * x) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc).mul_const x
  obtain ⟨k, hk⟩ := (ht.eventually h).exists
  change P (c^k * x) at hk
  induction k with
  | zero => simpa using hk
  | succ k ih =>
    rw [pow_succ', mul_assoc] at hk
    exact ih (hs _ hk)

theorem det_ker_le_of_diag {H : Subgroup (GLq q)} (ho : IsOpen (H : Set (GLq q)))
    {t : ℚ_[q]ˣ} (ht : 1 < ‖t.val‖)
    (hg : a q t * d q t⁻¹ ∈ H) :
    GeneralLinearGroup.det.ker ≤ H := by
  have hc : ‖(t⁻¹).val * (t⁻¹).val‖ < 1 := by
    have hi : ‖(t⁻¹).val‖ < 1 := by simpa using inv_lt_one_of_one_lt₀ ht
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hi.le).trans_lt hi
  apply det_ker_le_of_unipotent
  · refine contracted hc (fun x => n q x ∈ H) ?_ ?_
    · exact (G2.continuous_n _).continuousAt.eventually (ho.mem_nhds (by simp))
    · intro x hx
      have hm := H.mul_mem hg hx
      rw [mul_assoc, G2.d_n, ← mul_assoc (a q t), G2.a_n] at hm
      apply (H.mul_mem_cancel_right hg).mp
      simpa [mul_assoc] using hm
  · refine contracted hc (fun x => l q x ∈ H) ?_ ?_
    · exact (G2.continuous_l _).continuousAt.eventually (ho.mem_nhds (by simp))
    · intro x hx
      apply (H.mul_mem_cancel_left hg).mp
      rw [mul_assoc, G2.d_l, ← mul_assoc, G2.a_l, mul_assoc, ← mul_assoc (t⁻¹).val]
      exact H.mul_mem hx hg

theorem Generic.eq_zero_of_large (h : Generic π) {v : π} {a b : ℤ}
    (hab : a + b < 0)
    (hn : ∀ x, ‖x‖ ≤ r q ^ a → π.ρ (n q x) v = v)
    (hl : ∀ y, ‖y‖ ≤ r q ^ b → π.ρ (l q y) v = v) :
    v = 0 := by
  let x := (q : ℚ_[q]) ^ a
  let y := (q : ℚ_[q]) ^ b
  have hx : ‖x‖ = _ := (norm_zpow ..).trans (congrArg (· ^ a) (norm_q q))
  have hy : ‖y‖ = _ := (norm_zpow ..).trans (congrArg (· ^ b) (norm_q q))
  have hm : 1 < ‖1 + x*y‖ := by
    have he : ‖(1 : ℚ_[q])‖ < ‖x*y‖ := by
      rw [norm_mul, hx, hy, ← zpow_add₀ (r_pos q).ne']
      simpa using r_strict q hab
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm he.ne, max_eq_right he.le]
    simpa using he
  let t := Units.mk0 _ (norm_pos_iff.mp (zero_lt_one.trans hm))
  have hi : ‖(t⁻¹).val‖ ≤ 1 := by simpa [t] using (inv_lt_one_of_one_lt₀ hm).le
  have hx' : ‖x * (t⁻¹).val‖ ≤ _ :=
    (norm_mul ..).le.trans ((mul_le_of_le_one_right (norm_nonneg _) hi).trans hx.le)
  have hy' : ‖y * (t⁻¹).val‖ ≤ _ :=
    (norm_mul ..).le.trans ((mul_le_of_le_one_right (norm_nonneg _) hi).trans hy.le)
  apply h.eq_zero_of_SL
  apply Rep.le_stab.mp
  apply det_ker_le_of_diag (t := t) (h.smooth.stab_isOpen v) hm
  simp only [← Rep.mem_stab] at hn hl
  have he := (π.stab v).mul_mem (hn _ hx.le) (hl _ hy.le)
  rw [G2.n_l x y t rfl, (π.stab v).mul_mem_cancel_right (hn _ hx'),
    mul_assoc, (π.stab v).mul_mem_cancel_left (hl _ hy')] at he
  exact he

theorem eventually_Kp_le (H : Subgroup (GLq q)) (ho : IsOpen (H : Set (GLq q))) :
    ∀ᶠ m in atTop, Kp q m ≤ H := by
  obtain ⟨m, -, hm⟩ := (Kp_basis q).mem_iff.mp (ho.mem_nhds H.one_mem)
  exact eventually_atTop.mpr ⟨m, fun _ he => (Kp_anti _ he).trans hm⟩

theorem eventually_fixed (h : π.IsSmooth) (v : π) :
    ∀ᶠ m in atTop, v ∈ π.Fixed (Kp q m) :=
  (eventually_Kp_le _ (h.stab_isOpen v)).mono fun _ => Rep.le_stab.mp

theorem exists_Kp_level (h : π.IsSmooth) (v : π) :
    ∃ m, 0 < m ∧ v ∈ π.Fixed (Kp q m) :=
  ((eventually_gt_atTop 0).and (eventually_fixed h v)).exists

theorem Generic.eq_zero_of_level (h : Generic π) {v : π} {m}
    (hv : v ∈ π.Fixed (Kp q m))
    (hn : ∀ x, ‖x‖ ≤ r q ^ (-(m : ℤ)-1) → π.ρ (n q x) v = v) :
    v = 0 :=
  h.eq_zero_of_large (b := m) (by omega) hn fun x hx =>
    π.mem_Fixed.mp hv _ (by simpa using hx)

theorem Generic.eq_zero_of_n (h : Generic π) {v : π}
    (hn : ∀ x, π.ρ (n q x) v = v) : v = 0 := by
  obtain ⟨m, -, hv⟩ := exists_Kp_level h.smooth v
  exact h.eq_zero_of_level hv fun x _ => hn x

end OAI.NumberTheory.Transcendence.Modularity.GLq
