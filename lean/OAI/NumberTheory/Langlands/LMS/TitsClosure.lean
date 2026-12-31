module

public import OAI.NumberTheory.Langlands.LMS.Far
public import OAI.NumberTheory.Langlands.LMS.TitsAPI
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.LMS.Grading
import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder

/-!
# Grading and formulas for the Tits LMS

Block grading tracks pointwise grading along a ray. To see this, use split
lower/upper bounds **in the Tits LMS**, which evaluate to split bounds
at each time; thus apply the grading cut formula.
-/

namespace OAI.NumberTheory.Langlands.LMS

open _root_.Filter Topology

universe v
variable {C : Ac.{v}} [Tensor C] [Rows C] (S : LMS C) {A B : Row C}

@[expose] public noncomputable def farIso (A : Row C) : S.far A ≃ᵢ Tits (S A) :=
  IsometryEquiv.refl _

noncomputable def e (ξ : S.far A) := (S.farIso A ξ).ray 0

theorem e_sum (h : A.Same B) (ξ : S.far A) (η : S.far B) (t : ℝ) :
    S.e (S.far.sum h ξ η) t = S.sum h (S.e ξ t) (S.e η t) :=
  S.sumEnd_ray_zero h _ _ _

theorem e_mono {ξ η : S.far A} (h : ξ ≤ η) (t : ℝ) : S.e ξ t ≤ S.e η t :=
  Tits.ray_mono h 0 t

variable {S}

def Asym (ξ : S.far A) (f : ℝ → S A) : Prop :=
  Tendsto (fun t => dist (S.e ξ t) (f t) / t) atTop (𝓝 0)

theorem asym_sup (ξ η : S.far A) : Asym (ξ ⊔ η) (fun t => S.e ξ t ⊔ S.e η t) := by
  have h := ((Tits.tracks_ray ξ 0).sup (Tits.tracks_ray η 0)) 0
  exact h.congr fun t => congrArg (· / t) (dist_comm ..)

theorem asym_inf (ξ η : S.far A) : Asym (ξ ⊓ η) (fun t => S.e ξ t ⊓ S.e η t) := by
  have h := ((Tits.tracks_ray ξ 0).inf (Tits.tracks_ray η 0)) 0
  exact h.congr fun t => congrArg (· / t) (dist_comm ..)

theorem asym_map {ξ : S.far A} {f : ℝ → S A} (hf : Asym ξ f)
    {K} {m : S A → S B} (hm : LipschitzWith K m)
    {η : S.far B} (h : ∀ t, m (S.e ξ t) = S.e η t) :
    Asym η (fun t => m (f t)) := by
  have k := (show Tendsto .. from hf).const_mul (K : ℝ)
  rw [mul_zero] at k
  refine squeeze_zero' ?_ ?_ k
  · filter_upwards [eventually_gt_atTop 0] with t ht; positivity
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [← mul_div_assoc, ← h]
  exact div_le_div_of_nonneg_right (hm.dist_le_mul ..) ht.le

theorem asym_gr (h : A.Same B) (ζ : S.far h.sum) :
    Asym (S.far.proj h ζ) (fun t => S.proj h (S.e ζ t)) ∧
    Asym (S.far.rest h ζ) (fun t => S.rest h (S.e ζ t)) := by
  obtain ⟨a, y, hlo⟩ := S.far.exists_sum_le h ζ
  obtain ⟨x, b, hhi⟩ := S.far.exists_sum_ge h ζ
  have h₁ := S.e_mono hlo
  have h₂ := S.e_mono hhi
  simp only [e_sum] at h₁ h₂
  constructor
  · have hy := asym_sup ζ (S.far.sum h a b)
    rw [S.far.sup_sum_cut h hlo hhi] at hy
    simp_rw [e_sum, fun t => S.sup_sum_cut h (h₁ t) (h₂ t)] at hy
    simpa only [proj_sum] using asym_map hy (S.lipschitz_proj h)
      (η := S.far.proj h ζ) (fun t => by rw [e_sum, proj_sum])
  · have hy := asym_inf ζ (S.far.sum h a b)
    rw [S.far.inf_sum_cut h hlo hhi] at hy
    simp_rw [e_sum, fun t => S.inf_sum_cut h (h₁ t) (h₂ t)] at hy
    simpa only [rest_sum] using asym_map hy (S.lipschitz_rest h)
      (η := S.far.rest h ζ) (fun t => by rw [e_sum, rest_sum])

public theorem titsTheory : TitsTheory.{v} where
  exists_tits S := ⟨{
    space := S.far
    solar := S.evalFar
    iso := S.farIso _
    iso_zero _ := rfl
    eval := S.evalFar_ray
    sup := asym_sup
    inf := asym_inf
    proj h z := (asym_gr h z).1
    rest h z := (asym_gr h z).2
    pure _ := inferInstance
  }⟩

variable (S) [JTheory.{v}]

public theorem evalFar_dir (ξ : S.far A) : S.evalFar.dir ξ = S.farIso A ξ :=
  Tits.unique 0 fun t _ => (S.evalFar.laws.dir_ray ξ t).trans (S.evalFar_ray ξ t)

public theorem evalFar_J (ξ : S.far A) (x : S A) :
    S.evalFar.J ξ x = -(S.farIso A ξ).busemann 0 x := by
  rw [S.evalFar.laws.J_eq, evalFar_dir]

set_option backward.isDefEq.respectTransparency.types false in
public theorem mulEnd_busemann [S.Pure] (ξ : Tits (S A)) (η : Tits (S B))
    (x : S A) (y : S B) :
    (S.mulEnd ξ η).busemann 0 (S.mul x y) =
      ξ.busemann 0 x + η.busemann 0 y - (rk ξ * rk y + rk η * rk x) := by
  have h := S.evalFar.laws.J_mul ξ η x y
  simp only [evalFar_J] at h
  rw [← neg_add, neg_add_eq_sub, ← neg_sub, neg_inj] at h
  exact h

set_option backward.isDefEq.respectTransparency.types false in
public theorem sumEnd_busemann (h : A.Same B) (ξ : Tits (S A)) (η : Tits (S B))
    (x : S A) (y : S B) :
    h.sum.dim * (S.sumEnd h ξ η).busemann 0 (S.sum h x y) =
      A.dim * ξ.busemann 0 x + B.dim * η.busemann 0 y := by
  have hh := S.evalFar.laws.J_sum h ξ η x y
  simp only [evalFar_J, mul_neg] at hh
  rw [← neg_add, neg_inj] at hh
  exact hh

set_option backward.isDefEq.respectTransparency.types false in
public theorem actEnd_busemann (k : A.Iso B) (ξ : Tits (S A)) (x : S A) :
    (S.actEnd k ξ).busemann 0 (S.act k x) = ξ.busemann 0 x := by
  have hh := S.evalFar.laws.J_act k ξ x
  simpa only [evalFar_J, neg_inj] using! hh

end OAI.NumberTheory.Langlands.LMS
