module
public import OAI.NumberTheory.RankCircuits.XL.North.Snow

/-! Action on the overfield. -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North.Over
open Function Filter Topology

variable (p : Nat.Primes)

lemma v_sub_rev (x y : ℂ) : v p (x - y) = v p (y - x) := by
  rw [← neg_sub, AbsoluteValue.map_neg]

lemma v_triangle (x y z : ℂ) : v p (x - z) ≤ max (v p (x - y)) (v p (y - z)) := by
  rw [← sub_add_sub_cancel x y z]
  exact v_nonarch p _ _

private lemma eq_by_approx (f g : ℂ →ₐ[ℚ] ℂ)
    (hf : ∀ x, v p (f x) = v p x) (hg : ∀ x, v p (g x) = v p x)
    (x : ℂ) (h : ∀ ε : ℝ, 0 < ε → ∃ y, f y = g y ∧ v p (x - y) < ε) :
    f x = g x := by
  by_contra hne
  obtain ⟨y,hy,hlt⟩ := h _ ((v p).pos (sub_ne_zero.mpr hne))
  apply (v_triangle p (f x) (f y) (g x)).not_gt
  rw [← map_sub, hf, hy, v_sub_rev p (g y), ← map_sub, hg, max_self]
  exact hlt

private lemma lift_ext (f g : ℂ →ₐ[ℚ] ℂ)
    (hf : ∀ x, v p (f x) = v p x) (hg : ∀ x, v p (g x) = v p x)
    (h : ∀ y, f (pour p y) = g (pour p y)) : f = g :=
  DFunLike.ext _ _ fun x => eq_by_approx p f g hf hg x fun _ he => by
    obtain ⟨y,hy⟩ := approx p x he
    exact ⟨_, h y, hy⟩

private lemma rise_exists :
    ∃ r : GLoc p →* Gal(ℂ/ℚ), ∀ g, (∀ x, r g (pour p x) = pour p (g x)) ∧
      (∀ x, v p (r g x) = v p x) ∧ (∀ x ∈ snow p, r g x ∈ snow p) := by
  choose f pour' norm normSnow using exists_lift p
  let r : GLoc p →* (ℂ →ₐ[ℚ] ℂ) :=
    { toFun := fun g => { f g with commutes' := fun x => by simp }
      map_one' := lift_ext p _ _ (norm 1) (fun _ => rfl) (pour' 1)
      map_mul' := fun g h => lift_ext p _ _ (norm _) (fun x => (norm g _).trans (norm h x))
        (by
          intro x
          change f (g*h) _ = f g (f h _)
          rw [pour', pour', pour']
          rfl) }
  exact ⟨(AlgEquiv.algHomUnitsEquiv ℚ ℂ).toMonoidHom.comp r.toHomUnits,
    fun g => ⟨pour' g, norm g, normSnow g⟩⟩

def rise : GLoc p →* Gal(ℂ/ℚ) := (rise_exists p).choose

lemma rise_pour (g : GLoc p) (x : QL p) : rise p g (pour p x) = pour p (g x) :=
  ((rise_exists p).choose_spec g).1 x

lemma v_rise (g : GLoc p) (x : ℂ) : v p (rise p g x) = v p x :=
  ((rise_exists p).choose_spec g).2.1 x

lemma rise_mem_snow (g : GLoc p) {x : ℂ} (hx : x ∈ snow p) : rise p g x ∈ snow p :=
  ((rise_exists p).choose_spec g).2.2 x hx

lemma rise_arch (g : GLoc p) (x : QB) : rise p g (arch x) = arch (loc p g x) := by
  rw [← pour_via p x, rise_pour, ← via_loc, pour_via]

lemma resC_rise (g : GLoc p) : resC (rise p g) = loc p g :=
  DFunLike.ext _ _ fun x => arch.injective (by rw [arch_resC, rise_arch])

lemma rise_fix {g : GLoc p} (hg : g ∈ inertia p) {x : ℂ} (hx : x ∈ snow p) :
    rise p g x = x :=
  eq_by_approx p (rise p g).toAlgHom 1 (v_rise p g) (fun _ => rfl) x fun _ he => by
    obtain ⟨y,hy,h⟩ := approx_snow p hx he
    refine ⟨_,?_,h⟩
    change rise p g (pour p y) = pour p y
    rw [rise_pour, hy g hg]

lemma v_big : ∃ x ∈ snow p, 1 < v p x := by
  obtain ⟨x,hx⟩ := NontriviallyNormedField.non_trivial (α := ℚ_[p])
  refine ⟨_, pour_mem_snow p (fun g _ => g.commutes x), ?_⟩
  rwa [v_pour, norm_algebraMap']

lemma rise_onto (f : Gal(ℂ/ℚ)) (hf : ∀ x ∈ snow p, f x = x) :
    ∃ g ∈ inertia p, rise p g = f := by
  let f₀ : Gal(ℂ/snow p) := { f with commutes' := fun x => hf _ x.2 }
  have norm : ∀ x, v p (f x) = v p x :=
    (total_transfer _ (v_nonarch p) (complete_snow p) (v_big p)).1 f₀
  let := (pour p).toAlgebra
  let := ((pour p).comp (algebraMap ℚ_[p] (QL p))).toAlgebra
  have : IsScalarTower ℚ_[p] (QL p) ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

  let f₁ : Gal(ℂ/ℚ_[p]) :=
    { f with commutes' := fun x => hf _ (pour_mem_snow p (fun g _ => g.commutes x)) }
  let g : GLoc p := f₁.restrictNormal (QL p)
  have comm (x : QL p) : pour p (g x) = f (pour p x) := f₁.restrictNormal_commutes _ x
  refine ⟨g,?_,?_⟩
  · have : (IntermediateField.fixedField (inertia p)).fixingSubgroup = inertia p :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨_,isClosed_inertia p⟩
    rw [← this, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact (pour p).injective ((comm x).trans
      (hf _ (pour_mem_snow p ((IntermediateField.mem_fixedField_iff ..).mp hx))))
  · have h := lift_ext p (rise p g).toAlgHom f.toAlgHom (v_rise p g) norm
      (fun x => (rise_pour p g x).trans (comm x))
    have hh := DFunLike.congr_fun h
    exact DFunLike.ext _ _ hh

lemma mem_snow_iff (x : ℂ) : x ∈ snow p ↔ ∀ g ∈ inertia p, rise p g x = x := by
  refine ⟨fun hx g hg => rise_fix p hg hx, fun h => ?_⟩
  have fix (f : Gal(ℂ/snow p)) : f x = x := by
    obtain ⟨g,hg,he⟩ := rise_onto p (f.restrictScalars ℚ) fun z hz => f.commutes ⟨z,hz⟩
    change f.restrictScalars ℚ x = x
    rw [← he, h g hg]
  obtain ⟨c,rfl⟩ := of_gal_fixed (snow p) fix
  exact c.2

scoped instance : IsAlgClosure (snow p) ℂ := ⟨inferInstance, inferInstance⟩
scoped instance : IsGalois (snow p) ℂ := ⟨⟩

lemma locally_rise (x : ℂ) :
    IsLocallyConstant (fun g : inertia p => rise p g x) := by
  let f (g : inertia p) : Gal(ℂ/snow p) :=
    { rise p g with commutes' := fun y => rise_fix p g.2 y.2 }
  have onto : Surjective f := by
    intro h
    obtain ⟨g,hg,he⟩ := rise_onto p (h.restrictScalars ℚ) fun z hz => h.commutes ⟨z,hz⟩
    have hy := DFunLike.congr_fun he
    exact ⟨⟨g,hg⟩, DFunLike.ext _ _ hy⟩
  let b (h : Gal(ℂ/snow p)) := resC (h.restrictScalars ℚ)
  have bf (g : inertia p) : b (f g) = loc p g := resC_rise p g
  have emb : IsEmbedding b := by
    have cb : Continuous b := continuous_gal fun h y => by
      filter_upwards [eventually_eval _ h (arch y)] with h' he
      exact arch.injective (by unfold b; rw [arch_resC, arch_resC]; exact he)
    refine (cb.isClosedEmbedding ?_).isEmbedding
    intro x y
    obtain ⟨x,rfl⟩ := onto x
    obtain ⟨y,rfl⟩ := onto y
    rw [bf, bf]
    exact fun h => congrArg f (Subtype.ext (injective_loc p h))
  have : Continuous f := emb.continuous_iff.mpr (by
    rw [show b ∘ f = _ from funext bf]
    exact (continuous_loc p).comp continuous_subtype_val)
  have h := (locally_eval (snow p) x).comp_continuous this
  exact h

lemma finite_rise (x : ℂ) : (Set.range (fun g : inertia p => rise p g x)).Finite :=
  (locally_rise p x).range_finite
