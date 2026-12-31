module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Extend

/-!
# Price Lipschitz estimate on compact bases, uniform with bounded fees
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F G : N} {A : Shape}

open scoped NNReal
namespace Arc
variable [SurfaceTheorem]

lemma mass_bounds (T : Rule m E) (ht : D.Formula T) {X} (h : D.Legal m X) :
    D.mass T X ∈ Set.Icc 0 (len N E) := by
  obtain ⟨_, i, hi⟩ := h.exists_at
  rw [hi.weight h ht]
  exact ⟨Rule.weight_nonneg .., (Rule.weight_mono _ ht.le _).trans
    (Rule.weight_full _ (E := E) i (D.jewel.positive hi.green)).le⟩

private lemma radial {s : Set (M.Sq m.A.pos)} (hs : IsCompact s)
    (h : ∀ X ∈ s, D.Legal m X) (T : Rule m E) (ht : D.Formula T) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ X ∈ s, ∀ r : ℝ, 0 ≤ r →
      D.mass T X - D.mass T (X + r • M.eye _) ≤ k * r := by
  have good {X} (hx : X ∈ s) {r : ℝ} (hr : 0 ≤ r) : D.Legal m (X + r • M.eye _) :=
    (h _ hx).mono (by rw [add_sub_cancel_left]; exact M.pd_eye.psd.smul hr)
  let Z := (fun x => x.1 + x.2 • M.eye _) '' (s ×ˢ Set.Icc (0 : ℝ) 1)
  have hz : IsCompact Z := (hs.prod isCompact_Icc).image (by fun_prop)
  have hit {X} (hx : X ∈ s) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : X + r • M.eye _ ∈ Z :=
    ⟨(X,r), ⟨hx, hr, hr'⟩, rfl⟩
  have lip : LocallyLipschitzOn Z (D.mass T) := (D.surface.lip ht).mono (by
    rintro _ ⟨⟨_, _⟩, h, rfl⟩
    exact good h.1 h.2.1)
  obtain ⟨k, hk⟩ := lip.exists_lipschitzOnWith_of_compact hz
  refine ⟨max (k * ‖M.eye m.A.pos‖) (len N E), by positivity, fun X hx r hr => ?_⟩
  rcases le_total r 1 with hi|hi
  · have bound := hk.dist_le_mul _ (show X ∈ Z by simpa using hit hx le_rfl zero_le_one) _ (hit hx hr hi)
    rw [Real.dist_eq, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr, mul_comm r, ← mul_assoc] at bound
    exact (le_abs_self _).trans (bound.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hr))
  · exact (sub_le_self _ (mass_bounds _ ht (good hx hr)).1).trans
      ((mass_bounds _ ht (h _ hx)).2.trans (le_trans (le_max_right ..)
        (le_mul_of_one_le_right (by positivity) hi)))

private lemma tariff_step {s : Set (M.Sq m.A.pos)} (hs : IsCompact s)
    (h : ∀ X ∈ s, D.Legal m X)
    {τ : Set (Rule m E)} (hf : τ.Finite) (ht : ∀ T ∈ τ, D.Formula T) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ J : CutTilt (Rule m E), J.Uses (· ∈ τ) →
      ∀ X ∈ s, ∀ r : ℝ, 0 ≤ r →
      tariff J X - tariff J (X + r • M.eye _) ≤ J.weightSum * (k*r) := by
  let := hf.fintype
  choose k hk hr using fun t : τ => radial hs h _ (ht _ t.property)
  let a := ∑ t, k t
  refine ⟨a, Finset.sum_nonneg (fun t _ => hk t), fun J hj X hx r hp => ?_⟩
  induction J with
  | nil => simp [tariff]
  | cons p J ih =>
    rw [CutTilt.uses_cons] at hj
    specialize ih hj.2
    rw [CutTilt.weightSum_cons, add_mul]
    simp only [tariff, List.map_cons, List.sum_cons]
    rw [add_sub_add_comm, ← mul_sub]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ p.1.coe_nonneg) ih
    exact (hr ⟨p.2,hj.1⟩ X hx r hp).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun t _ => hk t) (Finset.mem_univ _)) hp)

end Arc

namespace ModeAlg
variable (M : ModeAlg)

private lemma slope (ι : Type) [Fintype ι] :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ (X : M.Sq ι) (z : M.Rect ι Unit) (t : ℝ), X.IsHermitian →
      let r := k * ‖(X, z, t)‖
      M.PSD (M.attach (X + r • M.eye _) z ((-(M.a⁻¹ * t) + r) • M.eye _)) := by
  let f : (M.Sq ι × M.Rect ι Unit × ℝ) →ₗ[ℝ] M.Sq (ι ⊕ Unit) :=
    { toFun := fun a => M.attach a.1 a.2.1 ((-(M.a⁻¹ * a.2.2)) • M.eye _)
      map_add' := by
        intros; simp only [Prod.fst_add, Prod.snd_add]; rw [mul_add, neg_add, add_smul,
          M.attach_add]
      map_smul' := by
        intro r a
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [mul_left_comm, ← mul_neg, mul_smul, M.attach_smul] }
  obtain ⟨c, hc, h⟩ := M.exists_pd_bound (ι := ι ⊕ Unit)
  let g := f.toContinuousLinearMap
  refine ⟨c * ‖g‖, by positivity, ?_⟩
  intro X z t hx r
  let Y := f (X,z,t)
  have hy : Y.IsHermitian :=
    (M.hermitian_attach ..).mpr ⟨hx, M.hermitian_eye.smul (IsSelfAdjoint.all _)⟩
  have e : M.attach (X + r • M.eye _) z ((-(M.a⁻¹ * t) + r) • M.eye _) =
      r • M.eye _ + Y := by
    rw [add_comm (r • _), M.eye_attach (ι := ι), ← M.attach_smul]
    change _ = M.attach X z _ + _
    rw [← M.attach_add, smul_zero, add_zero, add_smul]
  rw [e]
  by_cases he : Y = 0
  · rw [he, add_zero]
    exact M.pd_eye.psd.smul (by unfold r; positivity)
  apply PD.psd
  apply (h _ hy he).of_sub
  rw [add_sub_add_right_eq_sub, ← sub_smul]
  exact M.pd_eye.psd.smul (sub_nonneg.mpr (by
    unfold r; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (g.le_opNorm _) hc.le))

lemma rent_scalar (t : ℝ) : M.rent (t • M.eye _) = M.a * t := by
  simp [rent, M.eye_eq]

end ModeAlg

namespace Voice.Audible
variable [SurfaceTheorem] [PriceTheorem] {V : Voice D} (v : V.Audible)
include v

lemma price_lip {s : Set (M.Sq m.A.pos)} (hs : IsCompact s)
    (h : ∀ X ∈ s, D.Legal m X)
    {τ : Set (Rule m E)} (hf : τ.Finite) (ht : ∀ T ∈ τ, D.Formula T)
    (w : ℝ) (hw : 0 ≤ w) :
    ∃ k : ℝ≥0, ∀ J : CutTilt (Rule m E), J.Uses (· ∈ τ) → J.weightSum ≤ w →
      LipschitzOnWith k
        (fun a : M.Sq m.A.pos × M.Rect m.A.pos Unit × ℝ => V.price a.1 a.2.1 a.2.2 J)
        {a | a.1 ∈ s} := by
  obtain ⟨k,hk,t⟩ := Arc.tariff_step hs h hf ht
  obtain ⟨c,hc,sl⟩ := M.slope m.A.pos
  have ha := M.a_pos
  have he := (len N).nonneg E
  let H := len N E * M.a + w * k
  refine ⟨⟨H*c, by unfold H; positivity⟩, fun J hj jw => ?_⟩
  have jt := hj.mono ht
  have step {X} (hx : X ∈ s) z t₁ {Y} (hy : Y ∈ s) y t₂ :
      V.price X z t₁ J - V.price Y y t₂ J ≤ H*c * dist (X, z, t₁) (Y,y,t₂) := by
    have hx' := h _ hx
    have hy' := h _ hy
    rw [dist_eq_norm, mul_assoc]
    let r := c * ‖(X-Y, z-y, t₁-t₂)‖
    have rp : 0 ≤ r := by unfold r; positivity
    let Z := X + r • M.eye _
    have Zx : Z - X = r • M.eye _ := add_sub_cancel_left ..
    have zr : M.PSD (Z-X) := by rw [Zx]; exact M.pd_eye.psd.smul rp
    have hz := hx'.mono zr
    have low : 0 ≤ V.price Y y t₂ J - V.price Z z (t₁ - M.a*r) J :=
      (v.rules.change J ((-(M.a⁻¹*(t₁-t₂))+r) • M.eye _) jt hy' hz (by
        unfold Z
        rw [add_sub_right_comm]
        exact sl _ _ _ (hx'.margin.hermitian.sub hy'.margin.hermitian))
        (by rw [M.rent_scalar]; field_simp; ring)).1
    refine (sub_le_sub_left (sub_nonneg.mp low) _).trans
      ((v.rules.change J (r • M.eye _) jt hx' hz
        (by rw [sub_self]; exact zr.attach_zero (M.pd_eye.psd.smul rp))
        (by rw [M.rent_scalar]; ring)).2.trans ?_)
    change _ ≤ (len N E * M.a + w * k)*r
    rw [add_mul, mul_assoc, mul_assoc w]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ he)
      ((t J hj X hx r rp).trans (mul_le_mul_of_nonneg_right jw (by positivity)))
    have : 0 ≤ M.a*r := by positivity
    grind
  apply LipschitzOnWith.of_dist_le_mul
  rintro ⟨X,z,t⟩ hx ⟨Y,y,u⟩ hy
  rw [Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨step hx _ _ hy .., by rw [dist_comm]; exact step hy _ _ hx ..⟩


lemma price_cont (J : CutTilt (Rule m E)) (hj : J.Uses D.Formula)
    {s : Set (M.Sq m.A.pos)} (hs : IsCompact s) (h : ∀ X ∈ s, D.Legal m X) :
    ContinuousOn (fun a : M.Sq m.A.pos × M.Rect m.A.pos Unit × ℝ =>
      V.price a.1 a.2.1 a.2.2 J) {a | a.1 ∈ s} := by
  obtain ⟨_, hh⟩ := v.price_lip hs h
    (show Set.Finite {T | T ∈ J.map Prod.snd} from List.finite_toSet _)
    (fun T hT => by
      obtain ⟨_, hm, rfl⟩ := List.mem_map.mp hT
      exact hj _ hm)
    J.weightSum J.weightSum_nonneg
  exact (hh J (fun j hm => List.mem_map.mpr ⟨j,hm,rfl⟩) le_rfl).continuousOn

end Voice.Audible
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
