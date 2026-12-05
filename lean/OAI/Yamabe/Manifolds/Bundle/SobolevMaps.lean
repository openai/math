module

public import OAI.Yamabe.Manifolds.Bundle.MixedMaps
public import OAI.Yamabe.Manifolds.Bundle.MixedSections
public import OAI.Yamabe.Sobolev.Domain
public import OAI.Yamabe.Manifolds.Model
public import OAI.Yamabe.Manifolds.Lie.Structure
import OAI.Yamabe.Sobolev.MixedTrace
import OAI.Yamabe.Manifolds.Bundle.SobolevFamilies
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.BundleLinearEquiv

namespace OAI

/-!
# Principal bundle mixed Sobolev calculus

Apply local mixed calculus to the representative of a family of bundle
isomorphisms in the chosen frames at a spatial point. For example, for
composable isomorphisms, we have the product rule on these representatives;
thus composition preserves mixed regularity, by smoothness of group
multiplication and Nemytskii. A frame change, needed to move the spatial
point in a neighborhood, involves multiplication by smooth functions.
The group needn't have a chosen Lie model for these arguments.
-/

set_option autoImplicit false

public section

namespace Yamabe.Manifolds.Bundle

open OAI.Yamabe.Sobolev Set Filter Topology

section
sobDomain X

variable
  {Z : Type} [TopologicalSpace Z] [Space Z]
  {s : Set Z} {z : Z} {x : X}
  {n : ℕ∞} {m : ℕ} [HighOrder m]
  {G : Type} [Group G] [TopologicalSpace G] [Space G]
  {P Q R : Bundle X G} {u v : Z → X → G}

omit [Domain X] [HighOrder m] in
theorem MixedMapWithin.of_le {n' : ℕ∞} (h : P.MixedMapWithin Q n m u s z x)
    (hn : n' ≤ n) : P.MixedMapWithin Q n' m u s z x :=
  ⟨h.frame.of_le hn⟩

omit [Domain X] [HighOrder m] in
theorem MixedMapWithin.lower {m' : ℕ} [HighOrder m'] (h : P.MixedMapWithin Q n m u s z x)
    (hm : m' ≤ m) : P.MixedMapWithin Q n m' u s z x :=
  ⟨h.frame.lower hm⟩

omit [HighOrder m] [Domain X] in
theorem MixedMapWithin.mono {s' : Set Z} (h : P.MixedMapWithin Q n m u s z x)
    (hs : s' ⊆ s) : P.MixedMapWithin Q n m u s' z x :=
  ⟨h.frame.mono hs⟩

omit [Domain X] [HighOrder m] in
theorem MixedMapWithin.insert_self (h : P.MixedMapWithin Q n m u s z x) :
    P.MixedMapWithin Q n m u (insert z s) z x :=
  ⟨h.frame.insert_self⟩

omit [Domain X] [HighOrder m] in
theorem MixedMapWithin.congr (h : P.MixedMapWithin Q n m u s z x)
    (he : ∀ᶠ p in 𝓝[insert z s ×ˢ univ] (z, x), v p.1 p.2 = u p.1 p.2) :
    P.MixedMapWithin Q n m v s z x := by
  constructor
  apply h.frame.congr
  filter_upwards [he] with p hp
  rw [hp]

omit [HighOrder m] [Domain X] in
theorem MixedMapWithin.reparamW {T : Type} [TopologicalSpace T] [Space T]
    {f : T → Z} {r : Set T} {t : T}
    (h : P.MixedMapWithin Q n m u s (f t) x) (hf : SmoothWithin n f r t) (hm : MapsTo f r s) :
    P.MixedMapWithin Q n m (fun w => u (f w)) r t x :=
  ⟨h.frame.reparamW hf (mem_of_superset self_mem_nhdsWithin hm)⟩

theorem MixedMapWithin.of_joint
    (h : (P.pull Prod.snd).SmoothBundleMapWithin (Q.pull Prod.snd) (n + m)
      (fun p => u p.1 p.2) (insert z s ×ˢ univ) (z, x)) :
    P.MixedMapWithin Q n m u s z x :=
  ⟨MixedRegularityWithin.of_joint h⟩

omit [HighOrder m] in
theorem MixedMapWithin.joint (h : P.MixedMapWithin Q n m u s z x)
    (k : ℕ) (hkn : (k : ℕ∞) ≤ n) (hkm : k + 3 ≤ m) :
    (P.pull Prod.snd).SmoothBundleMapWithin (Q.pull Prod.snd) k
      (fun p => u p.1 p.2) (insert z s ×ˢ univ) (z, x) :=
  h.frame.insert_self.joint hkn hkm

omit [HighOrder m] in
theorem MixedMapWithin.right (h : P.MixedMapWithin Q n m u s z x)
    (k : ℕ) (hk : k + 3 ≤ m) :
    P.SmoothBundleMapAt Q k (u z) x :=
  h.frame.right hk

theorem SmoothBundleMapAt.mixedMapWithin {f : X → G} (h : P.SmoothBundleMapAt Q ⊤ f x) :
    P.MixedMapWithin Q n m (fun _ => f) s z x :=
  ⟨MixedRegularityWithin.space (SmoothAt.of_le h le_top)⟩

theorem mixedMapWithin_one :
    P.MixedMapWithin P n m (fun _ _ => 1) s z x := by
  constructor
  simpa only [mul_one, inv_mul_cancel] using
    (MixedRegularityWithin.const : MixedRegularityWithin n m (fun _ _ => (1 : G)) s z x)

theorem MixedMapWithin.push {H : Type} [Group H] [TopologicalSpace H] [Space H]
    (h : P.MixedMapWithin Q n m u s z x) (ρ : G →G H) :
    (P.push ρ).MixedMapWithin (Q.push ρ) n m (fun w y => ρ (u w y)) s z x := by
  constructor
  apply (h.frame.post (g := ρ) (ρ.smooth.of_le le_top).smoothAt).congr
  filter_upwards with p
  rw [map_mul, map_mul, map_inv]
  rfl

omit [Domain X] in
theorem MixedMapWithin.prod {H : Type} [Group H] [TopologicalSpace H] [Space H]
    {P' Q' : Bundle X H} {u' : Z → X → H}
    (h : P.MixedMapWithin Q n m u s z x) (h' : P'.MixedMapWithin Q' n m u' s z x) :
    (P.prod P').MixedMapWithin (Q.prod Q') n m (fun w y => (u w y, u' w y)) s z x :=
  ⟨h.frame.prodMk h'.frame⟩

section

variable [SmoothGroup G]

theorem MixedMapWithin.left (h : P.MixedMapWithin Q n m u s z x) :
    SmoothWithin n (fun w => u w x) s z := by
  have a := (smoothWithin_const (y := Q.frame x x)).gmul h.frame.left
  have b := a.gmul (smoothWithin_const (y := (P.frame x x)⁻¹))
  simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using b

private theorem mixedMul (hu : MixedRegularityWithin n m u s z x)
    (hv : MixedRegularityWithin n m v s z x) :
    MixedRegularityWithin n m (fun w y => u w y * v w y) s z x :=
  (hu.prodMk hv).post (SmoothGroup.smooth_mul.of_le le_top).smoothAt

theorem MixedMapWithin.eventually (h : P.MixedMapWithin Q n m u s z x)
    (hP : P.RegularAt ⊤ x) (hQ : Q.RegularAt ⊤ x) :
    ∀ᶠ p in 𝓝[insert z s ×ˢ univ] (z, x),
      P.MixedMapWithin Q n m u (insert z s) p.1 p.2 := by
  have ht : Tendsto Prod.snd (𝓝[insert z s ×ˢ univ] (z, x)) (𝓝 x) :=
    continuous_snd.continuousWithinAt
  have hf := h.frame.insert_self.eventually
  rw [insert_idem] at hf
  filter_upwards [hf, ht.eventually hP.eventually_frame,
    ht.eventually hQ.eventually_frame] with p hm hP hQ
  change SmoothAt ⊤ (fun y => (P.frame p.2 y)⁻¹ * P.frame x y) p.2 at hP
  change SmoothAt ⊤ (fun y => (Q.frame p.2 y)⁻¹ * Q.frame x y) p.2 at hQ
  constructor
  apply (mixedMul (mixedMul (MixedRegularityWithin.space (hQ.of_le le_top)) hm)
    (MixedRegularityWithin.space (hP.ginv.of_le le_top))).congr
  filter_upwards with p
  simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]

theorem MixedMapWithin.inv (h : P.MixedMapWithin Q n m u s z x) :
    Q.MixedMapWithin P n m (fun w y => (u w y)⁻¹) s z x := by
  constructor
  apply (h.frame.post (SmoothGroup.smooth_inv.of_le le_top).smoothAt).congr
  filter_upwards with p
  simp only [mul_inv_rev, inv_inv, mul_assoc]

theorem MixedMapWithin.mul (hu : Q.MixedMapWithin R n m u s z x)
    (hv : P.MixedMapWithin Q n m v s z x) :
    P.MixedMapWithin R n m (fun w y => u w y * v w y) s z x := by
  constructor
  apply (mixedMul hu.frame hv.frame).congr
  filter_upwards with p
  simp only [mul_assoc, mul_inv_cancel_left]

end

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {V W : VectorBundle X F} {g : Z → X → (F ≃L[ℝ] F)} {a : Z → X → F}

omit [FiniteDimensional ℝ F] in
theorem MixedMapWithin.mixedSectionWithin (h : V.MixedMapWithin W n m g s z x) :
    (V.hom W).MixedSectionWithin n m
      (fun w y => (g w y).toContinuousLinearMap) s z x :=
  h.frame.post (g := ContinuousLinearEquiv.toContinuousLinearMap) smoothAt_id.cle_coe

omit [FiniteDimensional ℝ F] in
theorem MixedMapWithin.act (h : V.MixedMapWithin W n m g s z x)
    (ha : V.MixedSectionWithin n m a s z x) :
    W.MixedSectionWithin n m (fun w y => g w y (a w y)) s z x :=
  h.mixedSectionWithin.clm_apply ha

omit [FiniteDimensional ℝ F] in
theorem MixedMapWithin.act_push (h : P.MixedMapWithin Q n m u s z x)
    (ρ : G →G (F ≃L[ℝ] F))
    (ha : (P.push ρ).MixedSectionWithin n m a s z x) :
    (Q.push ρ).MixedSectionWithin n m (fun w y => ρ (u w y) (a w y)) s z x :=
  (h.push ρ).act ha

end
end

sobModels X E
sobModels Y F

variable
  {Z : Type} [TopologicalSpace Z] [Space Z]
  {s : Set Z} {z : Z}
  {n : ℕ∞} {m : ℕ} [HighOrder m]
  {G : Type} [Group G] [TopologicalSpace G] [Space G]
  {P Q : Bundle X G} {u : Z → X → G}

omit [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [Unparameterized Y] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] in
theorem MixedMapWithin.pull {f : Y → X} {y : Y}
    (h : P.MixedMapWithin Q n m u s z (f y))
    (hf : SmoothAt ⊤ f y) (hd : Function.Surjective (diff f y)) :
    (P.pull f).MixedMapWithin (Q.pull f) n m (fun w y => u w (f y)) s z y :=
  ⟨h.frame.pull hf hd⟩

end Yamabe.Manifolds.Bundle

end
end OAI

namespace OAI

public section

namespace Yamabe.Manifolds.Bundle

open OAI.Yamabe.Sobolev Set Filter Topology

section
sobDomain X

variable
  {Z : Type} [TopologicalSpace Z] [Space Z]
  {s : Set Z} {z : Z} {x : X}
  {n : ℕ∞} {m : ℕ} [HighOrder m]
  {G : Type} [Group G] [TopologicalSpace G] [Space G]
  {P Q R : Bundle X G} {u v : Z → X → G}

section

variable [SmoothGroup G]

end

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {V W : VectorBundle X F} {g : Z → X → (F ≃L[ℝ] F)} {a : Z → X → F}

end
end

sobModels X E
sobModels Y F

variable
  {Z : Type} [TopologicalSpace Z] [Space Z]
  {s : Set Z} {z : Z}
  {n : ℕ∞} {m : ℕ} [HighOrder m]
  {G : Type} [Group G] [TopologicalSpace G] [Space G]
  {P Q : Bundle X G} {u : Z → X → G}

end Yamabe.Manifolds.Bundle

end

end OAI
