module
public import OAI.Yamabe.Fredholm.ProductOrientation

namespace OAI

/-!
# Orientations and short exact sequences

* An upper triangular block isomorphism sends a product orientation to
  the product of the diagonal transports.
* `LinearOrientation.exactSequence` can be computed from any splitting.
* Naturality of `LinearOrientation.exactSequence`.
-/

public section

namespace Yamabe.Fredholm.LinearOrientation

open Module Function

variable {U V W U' V' W' : Type*}
  [AddCommGroup U] [Module ℝ U]
  [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]
  [AddCommGroup U'] [Module ℝ U']
  [AddCommGroup V'] [Module ℝ V']
  [AddCommGroup W'] [Module ℝ W']

private theorem shear (g : (U × W) ≃ₗ[ℝ] U × W)
    (hl : ∀ x, g (x,0) = (x,0)) (hr : ∀ x, (g x).2 = x.2)
    (o : LinearOrientation (U × W)) :
    map g o = o := by
  -- Write shear as a square.
  let t := g.toLinearMap - LinearMap.id
  have nil (x) : t (t x) = 0 := by
    have h : (t x).2 = 0 := sub_eq_zero.mpr (hr x)
    change g (t x) - t x = 0
    rw [show t x = ((t x).1, 0) by exact Prod.ext rfl h, hl, sub_self]
  let e := LinearMap.id + (1/2 : ℝ) • t
  have sq : g.toLinearMap = e.comp e := by
    refine LinearMap.ext fun x => ?_
    change g x = (x + (1/2 : ℝ) • t x) + (1/2 : ℝ) • t (x + (1/2 : ℝ) • t x)
    rw [map_add, map_smul, nil, smul_zero, add_zero, add_assoc, ← add_smul,
        add_halves, one_smul]
    exact (add_sub_cancel x (g x)).symm
  rw [map_eq_iff]
  apply lt_of_le_of_ne _ (LinearEquiv.isUnit_det' g).ne_zero.symm
  rw [sq, LinearMap.det_comp]
  exact mul_self_nonneg _

theorem map_prod_upper [FiniteDimensional ℝ U] [FiniteDimensional ℝ W]
    (e : U ≃ₗ[ℝ] U') (f : W ≃ₗ[ℝ] W') (g : (U × W) ≃ₗ[ℝ] U' × W')
    (hl : ∀ x, g (x,0) = (e x, 0)) (hr : ∀ x, (g x).2 = f x.2)
    (a : LinearOrientation U) (b : LinearOrientation W) :
    map g (prod a b) = prod (map e a) (map f b) := by
  rw [← map_prodCongr]
  apply (map (e.prodCongr f).symm).injective
  rw [map_symm_map, ← map_trans_apply, LinearEquiv.prodCongr_symm]
  apply shear
  · intro x; simp [hl]
  · intro x; simp [hr]

theorem fmap_prod_upper [FiniteDimensional ℝ U] [FiniteDimensional ℝ W]
    {e : U →ₗ[ℝ] U'} {f : W →ₗ[ℝ] W'} {g : (U × W) →ₗ[ℝ] U' × W'}
    (he : Bijective e) (hf : Bijective f) (hg : Bijective g)
    (hl : ∀ x, g (x,0) = (e x, 0)) (hr : ∀ x, (g x).2 = f x.2)
    (a : LinearOrientation U) (b : LinearOrientation W) :
    fmap g (prod a b) = prod (fmap e a) (fmap f b) := by
  rw [fmap_of_bijective he, fmap_of_bijective hf, fmap_of_bijective hg]
  apply map_prod_upper
  · exact hl
  · exact hr

variable {i : U →ₗ[ℝ] V} {p : V →ₗ[ℝ] W}

theorem bijective_of_ses
    (hi : Injective i) (h : Function.Exact i p)
    (s : (U × W) →ₗ[ℝ] V)
    (hl : ∀ x, s (x,0) = i x) (hr : ∀ x, p (s x) = x.2) :
    Bijective s := by
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨x,y⟩ he
    obtain rfl : y = 0 := (hr (x,y)).symm.trans (by rw [he, map_zero])
    exact Prod.ext (hi (by simpa [hl] using he)) rfl
  · intro v
    obtain ⟨x, hx⟩ := (h (v - s (0,p v))).mp (by rw [map_sub, hr]; simp)
    refine ⟨(x,0) + (0,p v), ?_⟩
    rw [map_add, hl, hx, sub_add_cancel]

theorem exists_split (hi : Injective i) (h : Function.Exact i p) (hp : Surjective p) :
    ∃ s : (U × W) ≃ₗ[ℝ] V, (∀ x, s (x,0) = i x) ∧ (∀ x, p (s x) = x.2) := by
  obtain ⟨j, hj⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  obtain ⟨e, hl, hr⟩ := h.splitSurjectiveEquiv hi ⟨j, hj⟩
  exact ⟨e.symm, fun x => by rw [hl]; rfl, fun x => by rw [hr]; simp⟩

theorem seq_eq_map (s : (U × W) ≃ₗ[ℝ] V)
    (hl : ∀ x, s (x,0) = i x) (hr : ∀ x, p (s x) = x.2)
    (a : LinearOrientation U) (b : LinearOrientation W) :
    exactSequence i p a b = map s (prod a b) := by
  let j := Classical.epsilon fun j : W →ₗ[ℝ] V => ∀ w, p (j w) = w
  have hj : ∀ w, p (j w) = w := Classical.epsilon_spec
    (show ∃ j : W →ₗ[ℝ] V, ∀ w, p (j w) = w from
      ⟨s.toLinearMap.comp (LinearMap.inr ..), fun w => hr (0,w)⟩)
  have zero (x) : p (i x) = 0 := by rw [← hl, hr]
  have hi : Injective i := by
    intro x y h
    rw [← hl, ← hl] at h
    exact congrArg Prod.fst (s.injective h)
  have hex : Function.Exact i p := by
    intro v
    constructor
    · obtain ⟨⟨x,y⟩, rfl⟩ := s.surjective v
      rw [hr]
      rintro (rfl : y = 0)
      exact ⟨x, (hl x).symm⟩
    · rintro ⟨x, rfl⟩; exact zero x
  have hl' (x) : i.coprod j (x,0) = i x := by simp
  have hr' (x) : p (i.coprod j x) = x.2 := by simp [zero, hj]
  rw [exactSequence]
  change fmap (i.coprod j) (prod a b) = _
  rw [fmap_of_bijective (bijective_of_ses hi hex _ hl' hr')]
  apply (map s.symm).injective
  rw [map_symm_map, ← map_trans_apply]
  apply shear
  · intro x
    rw [LinearEquiv.trans_apply, s.symm_apply_eq, hl]
    exact hl' x
  · intro x
    rw [← hr, LinearEquiv.trans_apply, s.apply_symm_apply]
    exact hr' x

theorem seq_eq_fmap (hi : Injective i) (h : Function.Exact i p)
    (s : (U × W) →ₗ[ℝ] V)
    (hl : ∀ x, s (x,0) = i x) (hr : ∀ x, p (s x) = x.2)
    (a : LinearOrientation U) (b : LinearOrientation W) :
    exactSequence i p a b = fmap s (prod a b) := by
  rw [fmap_of_bijective (bijective_of_ses hi h s hl hr)]
  exact seq_eq_map _ hl hr a b

theorem seq_eq_coprod (hi : Injective i) (h : Function.Exact i p)
    (j : W →ₗ[ℝ] V) (hj : ∀ x, p (j x) = x)
    (a : LinearOrientation U) (b : LinearOrientation W) :
    exactSequence i p a b = fmap (i.coprod j) (prod a b) := by
  have zero (x) : p (i x) = 0 := (h _).mpr ⟨x, rfl⟩
  apply seq_eq_fmap hi h <;> intro x
  · simp
  · simp [zero, hj]

theorem seq_inl_snd : exactSequence (LinearMap.inl ℝ U W) (LinearMap.snd ℝ U W) = prod := by
  ext a b
  rw [seq_eq_map (.refl ..) (fun _ => rfl) (fun _ => rfl), map_refl]
  rfl

theorem map_seq [FiniteDimensional ℝ U] [FiniteDimensional ℝ W]
    (hi : Injective i) (h : Function.Exact i p) (hp : Surjective p)
    {i' : U' →ₗ[ℝ] V'} {p' : V' →ₗ[ℝ] W'}
    (e : U ≃ₗ[ℝ] U') (f : V ≃ₗ[ℝ] V') (g : W ≃ₗ[ℝ] W')
    (hl : ∀ x, f (i x) = i' (e x)) (hr : ∀ x, p' (f x) = g (p x))
    (a : LinearOrientation U) (b : LinearOrientation W) :
    map f (exactSequence i p a b) = exactSequence i' p' (map e a) (map g b) := by
  obtain ⟨s, hsl, hsr⟩ := exists_split hi h hp
  rw [seq_eq_map s hsl hsr,
    seq_eq_map ((e.prodCongr g).symm.trans (s.trans f))]
  · rw [← map_prodCongr, map_trans_apply, map_symm_map, map_trans_apply]
  · simp [LinearEquiv.prodCongr_symm, hsl, hl]
  · simp [LinearEquiv.prodCongr_symm, hr, hsr]

theorem fmap_seq [FiniteDimensional ℝ U] [FiniteDimensional ℝ W]
    (hi : Injective i) (h : Function.Exact i p) (hp : Surjective p)
    {i' : U' →ₗ[ℝ] V'} {p' : V' →ₗ[ℝ] W'}
    {e : U →ₗ[ℝ] U'} {f : V →ₗ[ℝ] V'} {g : W →ₗ[ℝ] W'}
    (he : Bijective e) (hf : Bijective f) (hg : Bijective g)
    (hl : ∀ x, f (i x) = i' (e x)) (hr : ∀ x, p' (f x) = g (p x))
    (a : LinearOrientation U) (b : LinearOrientation W) :
    fmap f (exactSequence i p a b) = exactSequence i' p' (fmap e a) (fmap g b) := by
  rw [fmap_of_bijective he, fmap_of_bijective hf, fmap_of_bijective hg]
  exact map_seq hi h hp _ _ _ hl hr a b

end Yamabe.Fredholm.LinearOrientation

end

end OAI
