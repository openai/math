module

public import OAI.NumberTheory.Transcendence.Modularity.EC.IsoClassification
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Upper
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Fay

/-!
# Complex uniformization of EC

`Short τ`: Weierstrass curve associated to lattice `⟨τ,1⟩`.
Its j is the modular j of the point.
`unif τ`: uniformization by ℘.

Here coefficients and uniformization are concrete; we use direct
℘ identities (from MixedTate.Elliptic) and bridge to higher level APIs
later.
-/

@[expose] public section
noncomputable section

open UpperHalfPlane PeriodPair
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open WeierstrassCurve

namespace OAI.NumberTheory.Transcendence.Modularity.EC

variable (τ : ℍ)


def shortW : WeierstrassCurve ℂ :=
  ⟨0,0,0,-(stdPair τ).g₂ / 4, -(stdPair τ).g₃ / 4⟩

lemma shortW_delta : (shortW τ).Δ = disc (stdPair τ).g₂ (stdPair τ).g₃ := by
  unfold Δ b₂ b₄ b₆ b₈ shortW disc; dsimp; ring

/-- Standard curve. -/
def Short : EC ℂ :=
  @EC.mk ℂ _ (shortW τ) <| by
    rw [isElliptic_iff, shortW_delta]
    exact (disc_ne _).isUnit

lemma short_j : (Short τ).j = MixedTate.Elliptic.j τ := by
  have hc : (Short τ).c₄ = 12 * (stdPair τ).g₂ := by
    unfold c₄ b₂ b₄ Short shortW; dsimp; ring
  rw [j_pairJ, pairJ,invariant,WeierstrassCurve.j,hc]
  simp only [Units.val_inv_eq_inv_val]
  change ((shortW τ).Δ)⁻¹ * _ = _
  rw [shortW_delta]
  ring


lemma exists_short (E : EC ℂ) : ∃ τ, Nonempty ((Short τ).Iso E) := by
  obtain ⟨τ,h⟩ := surj_j E.j
  exact ⟨τ,(j_iff ..).mp ((short_j τ).trans h)⟩

lemma short_eqn (x y) : (Short τ).toAffine.Equation x y ↔
    (2*y)^2 = 4*x^3 - (stdPair τ).g₂*x - (stdPair τ).g₃ := by
  rw [Affine.equation_iff]
  dsimp [Short,shortW,WeierstrassCurve.toAffine]
  constructor <;> intro h
  · linear_combination 4*h
  · linear_combination h/4

variable {τ} {z : ℂ}

lemma wp_eqn (hz : z ∉ lat τ) :
    (Short τ).toAffine.Equation (℘[stdPair τ] z) (℘'[stdPair τ] z / 2) := by
  rw [short_eqn, mul_div_cancel₀ _ (by norm_num)]
  exact derivWeierstrassP_sq _ z hz

open Classical in
def wp (τ : ℍ) (z : ℂ) : (Short τ).Pt :=
  if hz : z ∈ lat τ then 0 else (Short τ).aff _ _ (wp_eqn hz)

lemma wp_zero : wp τ z = 0 ↔ z ∈ lat τ := by
  unfold wp; split <;> simp [*]

lemma wp_aff (hz : z ∉ lat τ) :
    wp τ z = (Short τ).aff _ _ (wp_eqn hz) := dite_eq_right hz


open Filter Topology

lemma wp_punct (τ : ℍ) (x z : ℂ) :
    ∀ᶠ t in 𝓝[≠] x, wp τ (t + z) = wp τ t + wp τ z := by
  classical
  filter_upwards [punct_off (stdPair τ) x,
    (punct_add x z).eventually (punct_off (stdPair τ) _),
    show ∀ᶠ t in 𝓝[≠] x, z ∉ lat τ → ℘[stdPair τ] t ≠ ℘[stdPair τ] z from
      eventually_imp_distrib_left.mpr (fun h => punct_X h _)] with t ht hs hn
  rw [wp_aff hs, wp_aff ht]
  by_cases hz : z ∈ lat τ
  · rw [wp_zero.mpr hz, add_zero, aff_inj, per_X hz t, per_Y hz t]; exact ⟨rfl,rfl⟩
  specialize hn hz
  rw [wp_aff hz]
  obtain ⟨m,h⟩ := exists_chord ht hz hs
  have sl : (℘'[stdPair τ] t / 2 - ℘'[stdPair τ] z / 2) /
      (℘[stdPair τ] t - ℘[stdPair τ] z) = m / 2 :=
    (div_eq_iff (sub_ne_zero.mpr hn)).mpr (by rw [← sub_div, h.slope]; ring)
  apply (Short τ).affineEquiv.injective
  rw [map_add,affineEquiv_aff,affineEquiv_aff,affineEquiv_aff,
    Affine.Point.add_of_X_ne hn,Affine.Point.some.injEq,Affine.slope_of_X_ne hn,sl,
    h.Y,h.X]
  dsimp [Affine.addY,Affine.negY,Affine.negAddY,Affine.addX,Short,shortW,toAffine]
  constructor <;> ring


/-- Uniformization by ℘. -/
def unif (τ : ℍ) : ℂ →+ (Short τ).Pt where
  toFun := wp τ
  map_zero' := wp_zero.mpr (zero_mem _)
  map_add' x y := by
    obtain ⟨t,a,b,c⟩ := ((wp_punct τ 0 (x+y)).and
      ((wp_punct τ 0 x).and ((punct_add 0 x).eventually (wp_punct τ _ y)))).exists
    rw [← add_assoc,c,b, add_assoc] at a
    exact (add_left_cancel a).symm

lemma unif_aff (hz : z ∉ lat τ) :
    unif τ z = (Short τ).aff _ _ (wp_eqn hz) := wp_aff hz

lemma unif_zero : unif τ z = 0 ↔ z ∈ lat τ := wp_zero

lemma unif_eq {w : ℂ} : unif τ z = unif τ w ↔ z - w ∈ lat τ := by
  rw [← unif_zero,map_sub,sub_eq_zero]

lemma unif_surjective (τ : ℍ) : Function.Surjective (unif τ) := by
  intro P
  obtain rfl|h := eq_or_ne P 0
  · exact ⟨0,map_zero _⟩
  have hp := Pt.isAff_iff.mpr h
  obtain ⟨z,hz,x,y⟩ := cubic_surj _ ((short_eqn ..).mp hp.eqn)
  refine ⟨z,?_⟩
  rw [unif_aff hz, ← hp.aff, aff_inj]
  exact ⟨x,by rw [y]; ring⟩


open scoped Manifold
open ModularForm

lemma short_hol₄ : MDiff (fun τ : ℍ => (Short τ).a₄) := by
  intro τ
  apply mdifferentiableAt_iff.mpr
  simp only [Short,shortW,Function.comp_def,std_g₂]
  exact ((((mdifferentiableAt_iff.mp (ModularFormClass.holo E₄ τ)).const_mul _).div_const
    12).neg.div_const 4)

lemma short_hol₆ : MDiff (fun τ : ℍ => (Short τ).a₆) := by
  intro τ
  apply mdifferentiableAt_iff.mpr
  simp only [Short,shortW,Function.comp_def,std_g₃]
  exact ((((mdifferentiableAt_iff.mp (ModularFormClass.holo E₆ τ)).const_mul _).div_const
    216).neg.div_const 4)


lemma unif_hol {f : ℍ → ℂ} (hf : MDiff f) (h : ∀ τ, unif τ (f τ) ≠ 0) :
    MDiff (fun τ => (unif τ (f τ)).x) ∧ MDiff (fun τ => (unif τ (f τ)).y) := by
  have hn (τ) := mt unif_zero.mpr (h τ)
  simp_rw [fun τ => unif_aff (hn τ), x_aff, y_aff]
  constructor <;> intro τ <;> apply mdifferentiableAt_iff.mpr
  all_goals
    have ha : AnalyticAt ℂ (f ∘ ofComplex) τ :=
      (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds τ.2)
    have he : (f ∘ ofComplex) τ ∉ lat τ := by simpa using hn τ
  · exact ((X_joint he).comp analyticAt_id ha).differentiableAt
  · exact ((Y_joint he).comp analyticAt_id ha).differentiableAt.div_const 2


/-! ### Level structures

Column convention `τ b - a` (so first basis vector `-1`).
-/

def colℤ (τ : ℍ) (n : ℕ) : (Fin 2 → ℤ) →+ (Short τ).Pt where
  toFun x := unif τ (((τ : ℂ) * x 1 - x 0) / n)
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply, Int.cast_add, ← map_add]; congr 1; ring

def colMod (n : ℕ) : (Fin 2 → ℤ) →+ (Fin 2 → ZMod n) where
  toFun x i := x i
  map_zero' := funext fun _ => Int.cast_zero
  map_add' _ _ := funext fun _ => Int.cast_add ..

lemma colMod_surj (n : ℕ) : Function.Surjective (colMod n) := fun x =>
  ⟨fun i => (ZMod.intCast_surjective (x i)).choose,
    funext fun i => (ZMod.intCast_surjective (x i)).choose_spec⟩

variable (τ) (n : ℕ) [NeZero n]


lemma colℤ_zero (x) : colℤ τ n x = 0 ↔ colMod n x = 0 := by
  rw [funext_iff, Fin.forall_fin_two]
  change unif τ _ = 0 ↔ (_ : ZMod n) = 0 ∧ _ = 0
  have e := tors_mem τ (x 1) (-(x 0)) n (by exact_mod_cast NeZero.ne n)
  push_cast at e
  rw [unif_zero, mul_comm, sub_eq_add_neg,e, dvd_neg,and_comm]
  simp only [colMod,AddMonoidHom.coe_mk,ZeroHom.coe_mk,ZMod.intCast_zmod_eq_zero_iff_dvd]

def shortLevel : (Fin 2 → ZMod n) →+ (Short τ).Pt :=
  (colMod n).liftOfSurjective (colMod_surj n)
    ⟨colℤ τ n, fun x => (colℤ_zero τ n x).mpr⟩

lemma shortLevel_colMod (x) : shortLevel τ n (colMod n x) = colℤ τ n x := by
  simp [shortLevel]


lemma shortLevel_apply (x : Fin 2 → ℤ) :
    shortLevel τ n (fun i => x i) = unif τ (((τ : ℂ) * x 1 - x 0) / n) :=
  shortLevel_colMod ..

lemma shortLevel_injective : Function.Injective (shortLevel τ n) := by
  rw [injective_iff_map_eq_zero]
  rintro y
  obtain ⟨x,rfl⟩ := colMod_surj _ y
  rw [shortLevel_colMod,colℤ_zero]; exact id

lemma shortLevel_surj (P : (Short τ).Pt) (h : n • P = 0) :
    ∃ x, shortLevel τ n x = P := by
  obtain ⟨z,rfl⟩ := unif_surjective τ P
  rw [← map_nsmul,unif_zero,mem_lat] at h
  obtain ⟨b,a,e⟩ := h
  refine ⟨_, (shortLevel_apply τ n ![-a,b]).trans ?_⟩
  congr 1
  simpa [mul_comm] using (div_eq_iff (NeZero.ne (n:ℂ))).mpr (e.trans (by rw [nsmul_eq_mul,mul_comm]))

lemma shortLevel_hol (y : Fin 2 → ZMod n) (h : y ≠ 0) :
    MDiff (fun τ => (shortLevel τ n y).x) ∧ MDiff (fun τ => (shortLevel τ n y).y) := by
  obtain ⟨x,rfl⟩ := colMod_surj _ y
  simp_rw [shortLevel_colMod]
  apply unif_hol (f := fun τ => ((τ : ℂ)*x 1 - x 0) / n)
  · simp_rw [div_eq_mul_inv]
    exact ((mdifferentiable_coe.mul mdifferentiable_const).sub mdifferentiable_const).mul
      mdifferentiable_const
  exact fun τ => mt (colℤ_zero τ n x).mp h


variable {τ τ' : ℍ} (σ : (Short τ).Iso (Short τ'))

lemma Iso.short_s : σ.c.s = 0 := by
  simpa [variableChange_a₁,Short,shortW] using congrArg a₁ σ.equation
lemma Iso.short_r : σ.c.r = 0 := by
  have := congrArg a₂ σ.equation
  rw [variableChange_a₂,σ.short_s] at this
  simpa [Short,shortW] using this
lemma Iso.short_t : σ.c.t = 0 := by
  have := congrArg a₃ σ.equation
  rw [variableChange_a₃,σ.short_r] at this
  simpa [Short,shortW] using this

lemma Iso.scale : LatticeScale (stdPair τ) (stdPair τ') (σ.c.u : ℂ)⁻¹ := by
  apply LatticeScale.of_coeffs (by simp)
  · have := congrArg a₄ σ.equation
    rw [variableChange_a₄,σ.short_r,σ.short_s,σ.short_t,Units.val_inv_eq_inv_val] at this
    apply (eq_div_iff (by simp)).mpr
    dsimp [Short,shortW] at this ⊢
    linear_combination -4 * this
  · have := congrArg a₆ σ.equation
    rw [variableChange_a₆,σ.short_r,σ.short_t,Units.val_inv_eq_inv_val] at this
    apply (eq_div_iff (by simp)).mpr
    dsimp [Short,shortW] at this ⊢
    linear_combination -4 * this


lemma Iso.pt_unif (z) :
    σ.pt (unif τ z) = unif τ' ((σ.c.u : ℂ)⁻¹ * z) := by
  by_cases hz : z ∈ lat τ
  · rw [unif_zero.mpr hz, map_zero, unif_zero.mpr ((σ.scale.mem z).mpr hz)]
  have h := Pt.isAff_iff.mpr (mt unif_zero.mp hz)
  have hz' := mt (σ.scale.mem z).mp hz
  apply (σ.isAff h).ext (Pt.isAff_iff.mpr (mt unif_zero.mp hz'))
  · rw [σ.x_pt h, σ.short_r, unif_aff hz, x_aff, unif_aff hz', x_aff,
      σ.scale.X, inv_pow, div_inv_eq_mul]; ring
  · rw [σ.y_pt h,σ.short_s,σ.short_t, unif_aff hz,y_aff,unif_aff hz',y_aff,
      σ.scale.Y, inv_pow, div_inv_eq_mul]; ring

variable {c : ℂ}

def shortIso (h : LatticeScale (stdPair τ) (stdPair τ') c) : (Short τ).Iso (Short τ') where
  c := ⟨(Units.mk0 _ h.ne)⁻¹,0,0,0⟩
  eq := by
    apply coe_injective
    change (⟨_,_,_,_⟩ : VariableChange ℂ) • shortW τ' = shortW τ
    have := h.ne
    ext1 <;> simp [variableChange_a₁,variableChange_a₂,variableChange_a₃,
      variableChange_a₄,variableChange_a₆,shortW,h.g₂,h.g₃] <;> field_simp


lemma shortIso_pt (h : LatticeScale (stdPair τ) (stdPair τ') c) (z) :
    (shortIso h).pt (unif τ z) = unif τ' (c*z) := by
  rw [Iso.pt_unif]
  simp [shortIso]

lemma hom_ext_unif {E : EC ℂ} {f g : (Short τ).Hom E}
    (h : ∀ z, f.pt (unif τ z) = g.pt (unif τ z)) : f = g := by
  apply Hom.ext_pt; intro P
  obtain ⟨z,rfl⟩ := unif_surjective τ P
  exact h z

/-- Homothety maps via uniformization induce algebraic homomorphisms. -/
class ShortHom : Prop where
  scale {τ τ' : ℍ} {c : ℂ} (h : ∀ z ∈ lat τ, c * z ∈ lat τ') :
    ∃ f : (Short τ).Hom (Short τ'), ∀ z, f.pt (unif τ z) = unif τ' (c*z)

end OAI.NumberTheory.Transcendence.Modularity.EC
