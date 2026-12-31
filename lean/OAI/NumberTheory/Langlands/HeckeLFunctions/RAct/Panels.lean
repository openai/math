module

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import OAI.NumberTheory.Langlands.HeckeLFunctions.RAct
public import OAI.NumberTheory.Langlands.PTensor.FiniteSlice
import OAI.NumberTheory.Langlands.PTensor.Separates

/-!
# Panels and finite-dimensional twists
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.RAct

open Set
variable {G H : Type} [Group G] [Group H]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

open PTensor

def tensor (a : RAct G E) (b : RAct G F) : RAct G (E ⊗π[ℂ] F) where
  run g := map (a g) (b g)
  start x := by
    rw [show a 1 = .id _ _ from ContinuousLinearMap.ext a.start,
      show b 1 = .id _ _ from ContinuousLinearMap.ext b.start,map_id]
    rfl
  step g h x := by
    rw [show a (g*h) = (a h).comp (a g) from ContinuousLinearMap.ext (a.step _ _),
      show b (g*h) = (b h).comp (b g) from ContinuousLinearMap.ext (b.step _ _),map_comp]
    rfl

variable {a : RAct G E} {b : RAct G F} {χ ψ : G →* ℂˣ}

lemma tensor_run (g) : a.tensor b g = map (a g) (b g) := rfl

lemma closed_tight {I : Type} [CompleteSpace F] {p : I → E →L[ℂ] F} (hp : Bound p) :
    IsClosed {x | Tight (fun i => p i x)} := by
  obtain ⟨c,hc⟩ := hp
  let d := max c 1
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  refine isClosed_of_closure_subset fun x hx => ?_
  suffices h : TotallyBounded (range fun i => p i x) from
    ⟨_, h.closure.isCompact_of_isClosed isClosed_closure, fun i => subset_closure ⟨i,rfl⟩⟩
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  obtain ⟨y,⟨s,hs,hy⟩,he⟩ := Metric.mem_closure_iff.mp hx (ε / 2 / d) (by positivity)
  obtain ⟨t,ht,h⟩ := Metric.totallyBounded_iff.mp hs.totallyBounded _ (half_pos hε)
  refine ⟨t,ht,range_subset_iff.mpr fun i => ?_⟩
  obtain ⟨z,hz,hzy⟩ := mem_iUnion₂.mp (h (hy i))
  refine mem_biUnion hz (Metric.mem_ball.mpr ?_)
  refine lt_of_le_of_lt (dist_triangle _ (p i y) _) ?_
  rw [← add_halves ε]
  refine add_lt_add ?_ hzy
  have hle : dist (p i x) (p i y) ≤ ‖p i‖ * dist x y := by
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact (p i).le_opNorm _
  exact lt_of_le_of_lt (hle.trans
    (mul_le_mul_of_nonneg_right ((hc _).trans (le_max_left ..)) dist_nonneg))
    ((lt_div_iff₀' hd).mp he)

omit [Group G] in
lemma tight_tensor [CompleteSpace E] [CompleteSpace F]
    {s : G → E →L[ℂ] E} {t : G → F →L[ℂ] F}
    (hs : ∀ x, Tight (fun g => s g x)) (ht : ∀ y, Tight (fun g => t g y))
    (z) : Tight (fun g => map (s g) (t g) z) := by
  induction z with
  | closed =>
    obtain ⟨c,hc⟩ := uniform (fun x => (hs x).bound)
    obtain ⟨d,hd⟩ := uniform (fun y => (ht y).bound)
    exact closed_tight (p := fun g => map (s g) (t g))
      ⟨c*d, fun g => (norm_map_le _ _).trans
        (mul_le_mul (hc g) (hd g) (norm_nonneg _) ((norm_nonneg _).trans (hc g)))⟩
  | add _ _ hx hy => simp only [map_add]; exact hx.add hy
  | tmul x y =>
    simp only [map_tmul]
    exact ((hs x).pair (ht y)).map (p := fun z => z.1 ⊗πₜ[ℂ] z.2)
      (((tmul ℂ).continuous.comp continuous_fst).clm_apply continuous_snd)

variable {s : E →L[ℂ] E} {t : F →L[ℂ] F}

lemma twist_map (χ ψ : G →* ℂˣ) (g) :
    (a.tensor b).twist (χ*ψ) g = map (a.twist χ g) (b.twist ψ g) := by
  ext
  simp [twist_run,tensor_run,mul_smul]
  exact smul_comm ..

lemma Panel.tensor [CompleteSpace E] [CompleteSpace F]
    (h : a.Panel χ s) (k : b.Panel ψ t) :
    (a.tensor b).Panel (χ*ψ) (map s t) where
  comm g x := by
    have e : (a.tensor b g).comp (map s t) = (map s t).comp (a.tensor b g) := by
      ext; simp [tensor_run,h.comm,k.comm]
    exact DFunLike.congr_fun e x
  tight x := by
    simp only [twist_map, ← ContinuousLinearMap.comp_apply, ← map_comp]
    exact tight_tensor (s := fun g => (a.twist χ g).comp s)
      (t := fun g => (b.twist ψ g).comp t) h.tight k.tight x

lemma Wood.tensor [CompleteSpace E] [CompleteSpace F]
    (h : a.Wood) (k : b.Wood) : (a.tensor b).Wood := by
  intro P pane add
  rw [← map_id, ← mapL_apply]
  refine h (fun s => P (mapL s _)) (fun χ s hs => ?_) ?_
  · refine k (fun t => P (mapL s t)) (fun ψ t ht => ?_) ?_
    · rw [mapL_apply]
      exact pane _ _ (hs.tensor ht)
    · intros; rw [map_add]; exact add _ _ ‹_› ‹_›
  · intros; rw [map_add,add_apply]; exact add _ _ ‹_› ‹_›


lemma untwist (a : RAct G E) (b : RAct G F) (χ g) :
    a.tensor b g = map (a.twist χ⁻¹ g) (b.twist χ g) := by
  rw [← twist_map]
  ext
  simp only [twist_run]
  simp

variable [CompleteSpace E] [CompleteSpace F]

private lemma slice_bound (h : b.Panel χ t)
    {z} (hz : z ∈ (a.tensor b).zone) (l : F →L[ℂ] ℂ) :
    rightSlice (l.comp t) z ∈ (a.twist χ⁻¹).zone := by
  change Bound _
  let w (g : G) := (b.twist χ (g⁻¹)).comp t
  have hw : Bound w := uniform fun y => ((h.tight y).comp (·⁻¹)).bound
  let L := mapL (ContinuousLinearMap.id ℂ E) (F := F) (F₂ := F)
  have eq (g) : a.twist χ⁻¹ g (rightSlice (l.comp t) z) =
      rightSlice l (L (w g) (a.tensor b g z)) := by
    have tw : (w g).comp (b.twist χ g) = t := by
      ext y
      change b.twist χ g⁻¹ (t (b.twist χ g y)) = _
      rw [show t (b.twist χ g y) = b.twist χ g (t y) by
        simp only [twist_run,map_smul,h.comm], ← (b.twist χ).step, mul_inv_cancel,
        (b.twist χ).start]
    dsimp only [L]
    rw [mapL_apply,untwist a b χ, rightSlice_map,rightSlice_map,
      ContinuousLinearMap.comp_assoc,tw]
    rfl
  simp only [eq]
  exact ((hw.map L).apply hz).map (rightSlice l)

variable [FiniteDimensional ℂ E]

omit [CompleteSpace E] in
lemma tame_fd (a : RAct G E) : a.Tame := by
  have := FiniteDimensional.proper ℂ E
  obtain ⟨v,h⟩ := a.zone.exists_isCompl
  let p := a.zone.projectionOnto v h
  refine ⟨a.zone.subtypeL.comp p.toContinuousLinearMap,fun x => ?_,fun x hx => ?_⟩
  · obtain ⟨c,hc⟩ := (p x).prop
    exact ⟨_,isCompact_closedBall (0:E) c,fun g =>
      Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hc g)⟩
  · exact congrArg Subtype.val (Submodule.projectionOnto_apply_left h ⟨x,hx⟩)

/-- A finite coefficient times a paneled action has a complemented bounded part.
For one panel the retraction summand is: the panel operator, tensored with
any projection onto the bounded part of the coefficient with character twist. -/
lemma tensor_tame (a : RAct G E) (h : b.Wood) : (a.tensor b).Tame := by
  let P (t : F →L[ℂ] F) :=
    ∃ p : E ⊗π[ℂ] F →L[ℂ] E ⊗π[ℂ] F,
      (∀ z, Tight (fun g => a.tensor b g (p z))) ∧
      ∀ z ∈ (a.tensor b).zone, p z = mapL (ContinuousLinearMap.id ℂ E) t z
  suffices P (.id _ _) by
    obtain ⟨p,hp,hp'⟩ := this
    simp only [mapL_apply,map_id] at hp'
    exact ⟨p,hp,hp'⟩
  refine h P (fun χ t ht => ?_) (fun t u => ?_)
  · obtain ⟨s,hs,hfix⟩ := (a.twist χ⁻¹).tame_fd
    refine ⟨map s t, fun z => ?_,fun z hz => ?_⟩
    · simp only [untwist a b χ, ← ContinuousLinearMap.comp_apply, ← map_comp]
      exact tight_tensor (s := fun g => (a.twist χ⁻¹ g).comp s)
        (t := fun g => (b.twist χ g).comp t) hs ht.tight z
    · refine separates_finite.right fun l => ?_
      rw [mapL_apply,rightSlice_map,rightSlice_map]
      exact hfix _ (slice_bound ht hz _)
  · rintro ⟨p,hp,kp⟩ ⟨q,hq,kq⟩
    refine ⟨p+q,fun z => ?_,fun z hz => ?_⟩
    · simp only [add_apply,map_add]
      exact (hp z).add (hq z)
    · rw [add_apply,map_add,add_apply,kp z hz,kq z hz]

omit [CompleteSpace E] [CompleteSpace F] in
private lemma of_injective {I} {x : I → E} {l : E →L[ℂ] F}
    (hl : Function.Injective l) (h : Bound (fun i => l (x i))) : Bound x := by
  let u := LinearEquiv.ofInjective l.toLinearMap hl
  have hu : Bound (fun i => u (x i)) := h
  simpa using hu.map u.symm.toLinearMap.toContinuousLinearMap

omit [CompleteSpace E] in
private lemma test_panel (ha : a.Semisimple)
    (f : E ⊗π[ℂ] F →L[ℂ] ℂ) (hf : ∀ g z, f (a.tensor b g z) = f z)
    (hz : ∀ z ∈ (a.tensor b).zone, f z = 0)
    (ht : b.Panel χ t) :
    ∀ x y, f (x ⊗πₜ[ℂ] t y) = 0 := by
  let α := a.twist χ⁻¹
  let β := b.twist χ
  let k : E →L[ℂ] F →L[ℂ] ℂ :=
    (ContinuousLinearMap.compL ℂ _ _ _ f).comp ((tmul ℂ).bilinearComp (.id _ _) t)
  -- Pick a stable complement to ker k
  have e (g x y) : k (a g x) y = k x (b g⁻¹ y) := by
    change f (a g x ⊗πₜ[ℂ] t y) = f (x ⊗πₜ[ℂ] t (b g⁻¹ y))
    conv_rhs => rw [← hf g]
    rw [tensor_run,map_tmul,ht.comm,← b.step,inv_mul_cancel,b.start]
  obtain ⟨v,hv,kv⟩ := ha k.ker (fun g x (hx : k x = 0) =>
    show k (a g x) = 0 by ext; rw [e,hx]; rfl)
  intro x y
  obtain ⟨x₀,hx₀,z,hzv,rfl⟩ := Submodule.mem_sup.mp (show x ∈ k.ker ⊔ v by rw [kv.sup_eq_top]; trivial)
  change k x₀ = 0 at hx₀
  change k (x₀+z) y = 0
  rw [map_add,hx₀,zero_add]
  apply hz
  -- k on α g z is bounded already before splitting
  have hk : Bound (fun g => k (α g z)) := by
    refine uniform fun w => ?_
    have e' (g) : k (α g z) w = (f.comp (tmul ℂ z)) (β g⁻¹ (t w)) := by
      change f (α g z ⊗πₜ[ℂ] t w) = f (z ⊗πₜ[ℂ] _)
      conv_rhs => rw [← hf g]
      rw [untwist a b χ,map_tmul, ← β.step,inv_mul_cancel,β.start]
    simp only [e']
    exact ((ht.tight w).comp (·⁻¹)).bound.map _
  -- Hence α orbit bounded on the complement
  have ki : Function.Injective (k.comp v.subtypeL) :=
    (injective_iff_map_eq_zero _).mpr fun x h =>
      Subtype.ext (Submodule.disjoint_def.mp kv.disjoint x.val h x.prop)
  have ha : Bound (fun g => α g z) :=
    (show Bound (fun g => (⟨α g z,v.smul_mem _ (hv g z hzv)⟩ : v)) from of_injective ki hk)
  change Bound (fun g => a.tensor b g (z ⊗πₜ[ℂ] t y))
  simp only [untwist a b χ,map_tmul]
  exact (ha.map (tmul ℂ)).apply (ht.tight y).bound

omit [CompleteSpace E] in
/-- With semisimple finite coefficient, invariant functionals are detected
on the bounded part. -/
lemma tensor_spots (ha : a.Semisimple) (h : b.Wood) : (a.tensor b).Spots := by
  intro f hf hz x
  induction x with
  | closed => exact isClosed_eq f.continuous continuous_const
  | add _ _ hx hy => rw [map_add,hx,hy,zero_add]
  | tmul x y =>
    exact h (fun t => f (x ⊗πₜ[ℂ] t y) = 0)
      (fun _ _ ht => test_panel ha f hf hz ht x y)
      (fun _ _ hx hy => by rw [add_apply,map_add,map_add,hx,hy,zero_add])

end OAI.NumberTheory.Langlands.HeckeLFunctions.RAct
