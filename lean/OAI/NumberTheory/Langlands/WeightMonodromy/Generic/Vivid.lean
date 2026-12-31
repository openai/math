module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Deeper
public import OAI.NumberTheory.Langlands.TranslatesDefs
import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Translate
import OAI.NumberTheory.Langlands.RowsNormalize
import OAI.NumberTheory.Langlands.TranslatesOps

/-!
# A stable finite-translation criterion
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open _root_.Filter

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

variable (F) in
/-- Density in the absolute Galois group after power-saving exceptions. -/
def Rich :=
  ∀ S : Set (AbsGal F), IsOpen S → S.Nonempty →
    ∃ᶠ v in powerSavingPlaces F, ∃ x, x * v.aFrob * x⁻¹ ∈ S

variable {K : Type} [NormedField K]
  {H : OpenSubgroup (AbsGal F)} {f : AbsGal F → K}

structure Vivid (H : OpenSubgroup (AbsGal F)) (f : AbsGal F → K) : Prop where
  cont : Continuous f
  finite : FiniteTranslates f
  central (x g) : f (x*g*x⁻¹) = f g
  unram : ∀ᶠ v : FinPlace F in cofinite, ∀ g ∈ AbsGal.inertia v.Comp,
    ∀ y, f (v.loc.galMap g * y) = f y
  stable (J : OpenSubgroup (AbsGal F)) (h : J ≤ H) {r} (hr : r ∈ translateSpan f) :
    (∀ g ∈ J, r g = 0) → ∀ g ∈ H, r g = 0

open Submodule

namespace Vivid

open LinearAlgebra.Langlands

variable {L : Type} [NormedField L] {R : Rows (AbsGal F) L} {σ : L →+* K} {γ : K}

omit [NumberField F] in
private theorem coord (eq : ∀ g, σ (R.coeff g) = γ * f g)
    (l : Module.Dual L (R.ι → L)) :
    (fun g => σ (l (R.row g))) ∈ translateSpan f := by
  let v (i : R.ι) := l (Pi.basisFun L _ i)
  have dot (x : R.ι → L) : l x = x ⬝ᵥ v := by
    conv => lhs; rw [← sum_basisFun x,map_sum]
    simp only [v,dotProduct,map_smul,smul_eq_mul]
  simp_rw [dot]
  have hv : v ∈ span L (Set.range R.col) := R.span_col.symm ▸ mem_top
  clear dot
  clear_value v
  induction hv using span_induction with
  | mem _ hm =>
    obtain ⟨x,rfl⟩ := hm
    simp_rw [R.dot,eq]
    exact (translateSpan f).smul_mem γ (rightTranslate_mem f x⁻¹)
  | zero =>
    simp_rw [dotProduct_zero,map_zero]; exact (translateSpan f).zero_mem
  | add _ _ _ _ ih jh =>
    simp_rw [dotProduct_add,map_add]
    exact (translateSpan f).add_mem ih jh
  | smul a _ _ ih =>
    simp_rw [dotProduct_smul,smul_eq_mul,map_mul]
    exact (translateSpan f).smul_mem (σ a) ih

theorem stableOn (h : Vivid H f) (eq : ∀ g, σ (R.coeff g) = γ * f g) : StableOn R H := by
  intro J le
  refine le_antisymm (span_mono (Set.image_mono le)) (span_le.mpr ?_)
  rintro _ ⟨g,hg,rfl⟩
  by_contra hn
  obtain ⟨l,hne,hl⟩ := exists_dual_map_eq_bot_of_notMem hn inferInstance
  apply hne
  apply σ.injective
  rw [map_zero]
  refine h.stable J le (coord eq l) ?_ g hg
  intro x hx
  have he : l (R.row x) = 0 := by
    rw [← mem_bot L,←hl]
    exact mem_map_of_mem (subset_span ⟨x,hx,rfl⟩)
  exact he ▸ map_zero _

theorem finitelyRamified (h : Vivid H f) (eq : ∀ g, σ (R.coeff g) = γ * f g) :
    R.rep.FinitelyRamified := by
  filter_upwards [h.unram] with v hv g hg
  change R.act (v.loc.galMap g) = 1
  apply R.row_ext
  intro a
  rw [R.act_row]
  funext i
  apply σ.injective
  suffices ∀ x ∈ translateSpan f, x (v.loc.galMap g * a) = x a from
    this _ (coord eq (LinearMap.proj i))
  intro x hx
  induction hx using span_induction with
  | mem _ hm =>
    obtain ⟨y,rfl⟩ := hm
    dsimp only
    rw [rightTranslate_apply,mul_assoc,hv g hg,rightTranslate_apply]
  | zero => rfl
  | add => simp [*]
  | smul => simp [*]

variable {u : FinPlace E}

theorem descend (h : Vivid H f) (d : Rich F) (σ : u.Comp →+* K) (hs : Isometry σ)
    (he : ∀ᶠ v in degreeOne F, f v.aFrob ∈ Set.range σ) (g) :
    f g ∈ Set.range σ := by
  by_contra hn
  have op := hs.isClosedEmbedding.isClosed_range.isOpen_compl.preimage h.cont
  obtain ⟨v,⟨x,hx⟩,hv⟩ := ((d _ op ⟨g,hn⟩).and_eventually
    (powerSavingPlaces_le_degreeOne he)).exists
  exact hx ((h.central x _).symm ▸ hv)

/-- Normalize in the completion without needing an a priori
finite field of coefficients for f. -/
theorem normalize (h : Vivid H f) (d : Rich F) (σ : u.Comp →+* K) (hs : Isometry σ)
    (he : ∀ᶠ v in degreeOne F, f v.aFrob ∈ Set.range σ) (hne : f ≠ 0) :
    ∃ (R : Rows (AbsGal F) u.Comp) (γ : E), StableOn R H ∧
      R.rep.FinitelyRamified ∧ γ ≠ 0 ∧
      ∀ (g) (y : E), σ (algebraMap E u.Comp y) = f g → IsIntegral ℤ y →
        algebraMap E u.Comp (γ*y) = R.coeff g ∧ IsIntegral ℤ (γ*y) := by
  choose r hr using h.descend d σ hs he
  have e : σ ∘ r = f := funext hr
  have c : Continuous r := hs.isEmbedding.continuous_iff.mpr (by rw [e]; exact h.cont)
  obtain ⟨a,ha⟩ := c.norm.exists_forall_ge (by simp)
  have na : r a ≠ 0 := by
    intro hn
    refine hne (funext fun g => ?_)
    have hg := ha g
    rw [hn,norm_zero,norm_le_zero_iff] at hg
    rw [←hr,hg,map_zero]
    rfl
  obtain ⟨γ,hγ,haway⟩ := FinPlace.exists_abv_one (inv_ne_zero na)
  let z := algebraMap E u.Comp γ
  have one : ‖z * r a‖ = 1 := by
    rw [norm_mul,u.toPlace.norm_algebraMap,hγ,norm_inv,inv_mul_cancel₀ (by simpa)]
  have hn (g) : ‖z * r g‖ ≤ 1 := by rw [←one,norm_mul,norm_mul]; gcongr; exact ha g
  have tf : FiniteTranslates r := (finiteTranslates_map σ).mp (by rw [e]; exact h.finite)
  have cm (x y) : (z • r) (x*y) = (z • r) (y*x) := by
    have w : r (x*y) = r (y*x) := by
      apply σ.injective
      rw [hr,hr]
      simpa [mul_assoc] using h.central x (y*x)
    simp [w]
  obtain ⟨R,rr⟩ := Rows.exists_translate (tf.smul z) (continuous_const.mul c) cm hn ⟨a,one⟩
  have eq g : σ (R.coeff g) = σ z * f g := by simp [rr,hr,z]
  refine ⟨R,γ,h.stableOn eq,h.finitelyRamified eq,fun w => ?_,fun g y hy iy => ?_⟩
  · simp [z,w] at one
  · have yy := σ.injective (hy.trans (hr g).symm)
    rw [map_mul,yy,rr]
    refine ⟨rfl,haway.mul_integral iy ?_⟩
    rintro v (hv : v = u)
    subst v
    rw [←u.toPlace.norm_algebraMap,map_mul,yy]
    exact hn g

theorem twist (h : Vivid H f) (χ : AbsGal F →* K) (hc : Continuous χ)
    (hu : ∀ᶠ v : FinPlace F in cofinite, ∀ g ∈ AbsGal.inertia v.Comp,
      χ (v.loc.galMap g) = 1) :
    Vivid H (fun g => χ g * f g) where
  cont := hc.mul h.cont
  finite := h.finite.twist χ
  central x g := by
    rw [h.central,map_mul,map_mul,mul_comm (χ x),mul_assoc (χ g),
      ←map_mul,mul_inv_cancel,map_one,mul_one]
  unram := by
    filter_upwards [hu,h.unram] with v c w g hg y
    rw [map_mul,c g hg,one_mul,w g hg]
  stable J le r hr := by
    have s : ∃ s ∈ translateSpan f, ∀ g, r g = χ g * s g := by
      induction hr using span_induction with
      | mem _ hm =>
        obtain ⟨a,rfl⟩ := hm
        refine ⟨_,smul_mem _ (χ a) (rightTranslate_mem f a), fun g => ?_⟩
        simp [rightTranslate_apply,mul_assoc]
      | zero => exact ⟨_,zero_mem _,by simp⟩
      | add _ _ _ _ ih jh =>
        obtain ⟨s,hs,hx⟩ := ih
        obtain ⟨t,ht,hy⟩ := jh
        exact ⟨_,add_mem hs ht,by simp [hx,hy,mul_add]⟩
      | smul a _ _ ih =>
        obtain ⟨s,hs,hx⟩ := ih
        exact ⟨_,smul_mem _ a hs,by simp [hx,mul_left_comm]⟩
    obtain ⟨s,hs,e⟩ := s
    have zero (g) : r g = 0 ↔ s g = 0 := by
      rw [e, mul_eq_zero,or_iff_right ((Group.isUnit g).map χ).ne_zero]
    simp_rw [zero]
    exact h.stable J le hs

end Vivid

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
