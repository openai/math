module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmSimple

/-!
# Isotypic restrictions (`HasFactor`) and density

For an admissible irreducible candidate, having that factor means that the restriction
is a sum of images of it, equivalently semisimple with every constituent isomorphic to it.
Zero restriction allowed. We work directly with the maps: no need to choose multiplicities.

* `HasFactor.induction`: prove a property of vectors by working locally and adding
* `HasFactor.ext`, `exists_detect`: local projections separate points
* `HasFactor.unique`: uniqueness up to isomorphism for a nonzero ambient representation
* transfer under various operations (composition, twists, sums, sub and quotient)

-/

@[expose] public section
noncomputable section

open Function

namespace Rep

universe u

variable {R G H G' H' : Type*} [Field R] [Group G] [Group H] [Group G'] [Group H']
  [TopologicalSpace H] [TopologicalSpace H']
  {π : Rep.{u} R G} {σ : Rep R H} {τ : Rep R H} {i : H →* G}

theorem hasFactor_iff : π.HasFactor i σ ↔
    σ.IsAI ∧ (⨆ f : σ.Hom' (π.pull i), f.range') = ⊤ := by
  rw [← Subrepresentation.toSubmodule_eq_top, Subrepresentation.toSubmodule_iSup]
  exact ⟨fun h => ⟨h.ai, h.span⟩, fun ⟨hs, h⟩ => ⟨hs, h⟩⟩

theorem hasFactor_comp_iff (i : G' →* G) (j : H →* G') :
    π.HasFactor (i.comp j) σ ↔ (π.pull i).HasFactor j σ := by
  rw [hasFactor_iff, hasFactor_iff]
  rfl

namespace HasFactor

/-- Test generation by vectors: it suffices that every additive subgroup containing
the images is all; here only addition and zero are needed. -/
theorem of_induction (hs : σ.IsAI)
    (h : ∀ p : π → Prop, (∀ f : σ.Hom' (π.pull i), ∀ y, p (f y)) → p 0 →
      (∀ x y, p x → p y → p (x + y)) → ∀ x, p x) :
    π.HasFactor i σ :=
  hasFactor_iff.mpr
    ⟨hs, top_unique fun x _ =>
      h (fun z => z ∈ (⨆ f : σ.Hom' (π.pull i), f.range'))
        (fun f y => (le_iSup (fun f : σ.Hom' _ => f.range') f) ⟨y, rfl⟩)
        (Subrepresentation.zero_mem _) (fun _ _ => Subrepresentation.add_mem _) x⟩

theorem of_isEquiv (hs : σ.IsAI) (e : (π.pull i).IsEquiv σ) : π.HasFactor i σ :=
  of_induction hs fun _ h _ _ x =>
    (e.equiv.symm'_apply_apply x) ▸ h e.equiv.symm'.hom' (e.equiv x)

theorem id (hs : σ.IsAI) : σ.HasFactor (.id H) σ :=
  of_isEquiv hs (.refl σ)

theorem of_subsingleton [Subsingleton π] (hs : σ.IsAI) : π.HasFactor i σ :=
  of_induction hs fun _ _ h _ x => (Subsingleton.elim 0 x) ▸ h

variable (hp : π.HasFactor i σ)
include hp

theorem span' : (⨆ f : σ.Hom' (π.pull i), f.range') = ⊤ := (hasFactor_iff.mp hp).2

@[elab_as_elim]
theorem induction {motive : π → Prop} (x : π)
    (image : ∀ f : σ.Hom' (π.pull i), ∀ y, motive (f y))
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x + y)) :
    motive x := by
  have hx := hp.span'.ge (Subrepresentation.mem_top (ρ := (π.pull i).ρ) (x := x))
  induction hx using Subrepresentation.iSup_induction with
  | mem f y hy => obtain ⟨z, rfl⟩ := hy; exact image f z
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy

theorem ss : (π.pull i).IsSS :=
  IsSS.of_span (P := fun _ : σ.Hom' (π.pull i) => σ)
    (fun _ => hp.ai.ss) (fun f => f) hp.span'

theorem smooth : (π.pull i).IsSmooth := by
  intro x
  induction x using hp.induction with
  | image f y =>
    exact (hp.ai.smooth y).mono fun a ha => by rw [← f.map_ρ, ha]
  | zero => simp
  | add _ _ hx hy =>
    filter_upwards [hx, hy] with a ha ha'
    rw [map_add, ha, ha']

theorem linearMap_ext {V : Type*} [AddCommMonoid V] [Module R V] (a b : π →ₗ[R] V)
    (h : ∀ f : σ.Hom' (π.pull i), ∀ y, a (f y) = b (f y)) :
    a = b := by
  refine LinearMap.ext fun x => ?_
  induction x using hp.induction with
  | image => exact h ..
  | zero => rw [map_zero, map_zero]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

theorem exists_injective [Nontrivial π] : ∃ f : σ.Hom' (π.pull i), Injective f := by
  by_contra! h
  have he : (LinearMap.id : π →ₗ[R] π) = 0 :=
    hp.linearMap_ext _ _ fun f y => by
      have hf : f = 0 := not_ne_iff.mp (mt hp.ai.irred.injective (h f))
      rw [hf]
      rfl
  obtain ⟨x, hx⟩ := exists_ne (0 : π)
  exact hx (DFunLike.congr_fun he x)

theorem isEquiv_of_proj (ht : τ.IsIrred) {f : (π.pull i).Hom' τ} (hf : f ≠ 0) :
    σ.IsEquiv τ := by
  by_contra h
  apply hf
  have : f.toLinearMap = 0 :=
    hp.linearMap_ext _ _ fun g y =>
      DFunLike.congr_fun (hp.ai.irred.eq_zero ht h (f.comp' g)) y
  exact DFunLike.ext _ _ fun x => DFunLike.congr_fun this x

theorem isEquiv_of_incl (ht : τ.IsIrred) {f : τ.Hom' (π.pull i)} (hf : f ≠ 0) :
    σ.IsEquiv τ := by
  obtain ⟨r, hr⟩ := hp.ss.retract f (ht.injective hf)
  have := ht.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : τ)
  exact hp.isEquiv_of_proj ht (f := r) (by rintro rfl; exact hx (hr x).symm)

theorem unique [Nontrivial π] (ht : π.HasFactor i τ) : σ.IsEquiv τ := by
  have := ht.ai.nontrivial
  obtain ⟨f, hf⟩ := ht.exists_injective
  exact hp.isEquiv_of_incl ht.ai.irred (f.ne_zero hf)

/-- The maps to the local representation are jointly injective. -/
theorem ext {x y : π} (h : ∀ f : (π.pull i).Hom' σ, f x = f y) : x = y := by
  refine hp.ss.ext fun T hT f => ?_
  by_cases hf : f = 0
  · rw [hf]; rfl
  obtain ⟨e⟩ := (hp.isEquiv_of_proj hT hf).symm
  exact e.injective (h (e.hom'.comp' f))

theorem exists_detect {x : π} (hx : x ≠ 0) : ∃ f : (π.pull i).Hom' σ, f x ≠ 0 := by
  by_contra! h
  exact hx (hp.ext fun f => by rw [h, map_zero])

theorem exists_surjective [Nontrivial π] : ∃ f : (π.pull i).Hom' σ, Surjective f := by
  obtain ⟨x, hx⟩ := exists_ne (0 : π)
  obtain ⟨f, hf⟩ := hp.exists_detect hx
  exact ⟨f, hp.ai.irred.surjective (fun e => hf (by rw [e]; rfl))⟩

theorem decompose_vec (x : π) :
    ∃ (ι : Type u) (_ : Fintype ι) (f : ι → σ.Hom' (π.pull i)) (g : ι → (π.pull i).Hom' σ),
      (∀ j, LeftInverse (g j) (f j)) ∧ ∑ j, f j (g j x) = x := by
  obtain ⟨ι, _, P, f, g, hP, h, hx⟩ := hp.ss.decompose_vec x
  have nt (j : ι) := (hP j).nontrivial
  let e (j : ι) := (hp.isEquiv_of_incl (hP j) ((f j).ne_zero (h j).injective)).equiv
  refine ⟨ι, inferInstance, fun j => (f j).comp' (e j).hom',
    fun j => (e j).symm'.hom'.comp' (g j), fun j y => ?_, ?_⟩
  · exact (congrArg (e j).symm' (h j ((e j) y))).trans ((e j).symm'_apply_apply y)
  · simpa using hx

/-! ## Transport -/

theorem of_surjective_pull {Q : Rep R G'} {j : H →* G'}
    (f : (π.pull i).Hom' (Q.pull j)) (hf : Surjective f) :
    Q.HasFactor j σ := by
  refine of_induction hp.ai fun p him h0 hadd x => ?_
  obtain ⟨x, rfl⟩ := hf x
  induction x using hp.induction with
  | image g y => exact him (f.comp' g) y
  | zero => rw [map_zero]; exact h0
  | add _ _ hx hy => rw [map_add]; exact hadd _ _ hx hy

theorem of_injective_pull {Q : Rep R G'} {j : H →* G'}
    (f : (Q.pull j).Hom' (π.pull i)) (hf : Injective f) :
    Q.HasFactor j σ :=
  let ⟨r, hr⟩ := hp.ss.retract f hf
  hp.of_surjective_pull r (fun x => ⟨_, hr x⟩)

theorem of_surjective {Q : Rep R G} (f : π.Hom' Q) (hf : Surjective f) :
    Q.HasFactor i σ :=
  hp.of_surjective_pull (f.pull i) hf

theorem of_injective {Q : Rep R G} (f : Q.Hom' π) (hf : Injective f) :
    Q.HasFactor i σ :=
  hp.of_injective_pull (f.pull i) hf

theorem congr_left {Q : Rep R G} (e : π.IsEquiv Q) : Q.HasFactor i σ :=
  hp.of_surjective e.equiv.hom' e.equiv.surjective

theorem sub (W : π.Sub) : W.rep.HasFactor i σ :=
  hp.of_injective W.subtype W.subtype_injective

theorem quot (W : π.Sub) : W.quot.HasFactor i σ :=
  hp.of_surjective W.mkQ W.mkQ_surjective

theorem trans {j : H' →* H} {Q : Rep R H'} (hs : σ.HasFactor j Q) :
    π.HasFactor (i.comp j) Q := by
  refine of_induction hs.ai fun p him h0 hadd x => ?_
  induction x using hp.induction with
  | zero => exact h0
  | add _ _ hx hy => exact hadd _ _ hx hy
  | image f y =>
    induction y using hs.induction with
    | zero => rw [map_zero]; exact h0
    | add _ _ hx hy => rw [map_add]; exact hadd _ _ hx hy
    | image g z => exact him ((f.pull j).comp' g) z

theorem congr_right (e : σ.IsEquiv τ) : π.HasFactor i τ :=
  hp.trans (j := MonoidHom.id H) (of_isEquiv (hp.ai.of_isEquiv e) e)

theorem congr {Q : Rep R G} (e : π.IsEquiv Q) (e' : σ.IsEquiv τ) : Q.HasFactor i τ :=
  (hp.congr_left e).congr_right e'

theorem comp (j : H' →* H) (h : (σ.pull j).IsAI) :
    π.HasFactor (i.comp j) (σ.pull j) :=
  hp.trans (of_isEquiv h (.refl _))

/-- Restriction along a continuous open surjection. -/
theorem pull {j : H' →* H} (hc : Continuous j) (ho : IsOpenMap j) (hs : Surjective j) :
    π.HasFactor (i.comp j) (σ.pull j) :=
  hp.comp j (hp.ai.pull hc ho hs)

theorem twist (χ : G →* R) (hχ : IsLocallyConstant (χ.comp i)) :
    (π.twist χ).HasFactor i (σ.twist (χ.comp i)) := by
  refine of_induction (hp.ai.twist hχ) fun p him h0 hadd x => ?_
  induction x using hp.induction with
  | image f y => exact him (f.twist _) y
  | zero => exact h0
  | add _ _ hx hy => exact hadd _ _ hx hy

omit hp

theorem of_ss (h : (π.pull i).IsSS) (hs : σ.IsAI)
    (h' : ∀ W : (π.pull i).Sub, W.rep.IsIrred → σ.IsEquiv W.rep) :
    π.HasFactor i σ := by
  refine of_induction hs fun p him h0 hadd x => ?_
  induction x using h.induction with
  | zero => exact h0
  | add _ _ hx hy => exact hadd _ _ hx hy
  | irred W hw x hx =>
    obtain ⟨e⟩ := h' W hw
    obtain ⟨y, hy⟩ := e.surjective ⟨x, hx⟩
    exact (show (e y : π) = x from congrArg Subtype.val hy) ▸ him (W.subtype.comp' e.hom') y

theorem of_span (hs : σ.IsAI) {ι : Type*} {P : ι → Rep R G}
    (hP : ∀ j, (P j).HasFactor i σ) (f : ∀ j, (P j).Hom' π)
    (h : (⨆ j, (f j).range') = ⊤) : π.HasFactor i σ := by
  refine of_induction hs fun p him h0 hadd x => ?_
  have hx := h.ge (Subrepresentation.mem_top (ρ := π.ρ) (x := x))
  induction hx using Subrepresentation.iSup_induction with
  | zero => exact h0
  | add _ _ _ _ hx hy => exact hadd _ _ hx hy
  | mem j x hx =>
    obtain ⟨y, rfl⟩ := hx
    induction y using (hP j).induction with
    | zero => rw [map_zero]; exact h0
    | add _ _ hx hy => rw [map_add]; exact hadd _ _ hx hy
    | image g z => exact him (((f j).pull i).comp' g) z

theorem dsum (hs : σ.IsAI) {ι : Type*} {P : ι → Rep R G}
    (hP : ∀ j, (P j).HasFactor i σ) : (dsum P).HasFactor i σ := by
  classical
  exact of_span hs hP (dsumIn P) (iSup_range'_dsumIn P)

/-! ## Tests -/

include hp

/-- Every nonzero subrepresentation of the restriction contains a copy. -/
theorem exists_range_le (W : (π.pull i).Sub) (hW : W ≠ ⊥) :
    ∃ f : σ.Hom' (π.pull i), Injective f ∧ f.range' ≤ W := by
  have := W.nontrivial_iff.mpr hW
  have h : W.rep.HasFactor (.id H) σ := hp.of_injective_pull W.subtype W.subtype_injective
  obtain ⟨f, hf⟩ := h.exists_injective
  exact ⟨W.subtype.comp' f, W.subtype_injective.comp hf,
    (W.subtype.comp' f).range'_le.mpr fun x => (f x).2⟩

theorem exists_range_cyclic {x : π} (hx : x ≠ 0) :
    ∃ f : σ.Hom' (π.pull i), Injective f ∧ f.range' ≤ (π.pull i).cyclic x :=
  hp.exists_range_le _ (mt cyclic_eq_bot.mp hx)

/-- Transfer of group-algebra relations via local projections. -/
theorem asAlgebraHom_eq_zero_iff (a : MonoidAlgebra R H) (x : π) :
    (π.pull i).ρ.asAlgebraHom a x = 0 ↔
      ∀ f : (π.pull i).Hom' σ, σ.ρ.asAlgebraHom a (f x) = 0 :=
  ⟨fun h f => by rw [← f.map_asAlgebraHom, h, map_zero],
    fun h => hp.ext fun f => by rw [f.map_asAlgebraHom, h, map_zero]⟩

theorem mem_fixed_iff (K : Subgroup H) (x : π) :
    x ∈ (π.pull i).Fixed K ↔ ∀ f : (π.pull i).Hom' σ, f x ∈ σ.Fixed K :=
  ⟨fun h f => f.mem_Fixed h,
    fun h => (π.pull i).mem_Fixed.mpr fun a ha => hp.ext fun f => by
      rw [f.map_ρ, σ.mem_Fixed.mp (h f) a ha]⟩

theorem nontrivial_fixed_iff [Nontrivial π] (K : Subgroup H) :
    Nontrivial ((π.pull i).Fixed K) ↔ Nontrivial (σ.Fixed K) := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := exists_ne (0 : (π.pull i).Fixed K)
    obtain ⟨f, hf⟩ := hp.exists_detect (x := x) (fun e => hx (Subtype.ext e))
    exact ⟨f.fixed K x, 0, fun e => hf (congrArg Subtype.val e)⟩
  · intro h
    obtain ⟨f, hf⟩ := hp.exists_injective
    exact (f.injective_fixed hf K).nontrivial

/-- Membership in the subspace generated by the local condition on each copy
is equivalent to all projections landing in that condition. -/
theorem mem_iSup_image_iff [IsAlgClosed R] [IsTopologicalGroup H]
    (S : Submodule R σ) (x : π) :
    x ∈ (⨆ f : σ.Hom' (π.pull i), S.map f.toLinearMap)
      ↔ ∀ g : (π.pull i).Hom' σ, g x ∈ S := by
  constructor
  · intro hx g
    induction hx using Submodule.iSup_induction' with
    | zero => rw [map_zero]; exact S.zero_mem
    | add _ _ _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
    | mem f y hy =>
      obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨c, hc⟩ := hp.ai.scalar (g.comp' f)
      change (g.comp' f) z ∈ S
      rw [hc]
      exact S.smul_mem _ hz
  · intro hx
    obtain ⟨ι, _, f, g, -, h⟩ := hp.decompose_vec x
    rw [← h]
    refine Submodule.sum_mem _ fun j _ => ?_
    exact (le_iSup (fun a : σ.Hom' (π.pull i) => S.map a.toLinearMap) (f j))
      ⟨_, hx (g j), rfl⟩

end HasFactor

theorem hasFactor_iff_ss : π.HasFactor i σ ↔
    σ.IsAI ∧ (π.pull i).IsSS ∧
      ∀ W : (π.pull i).Sub, W.rep.IsIrred → σ.IsEquiv W.rep :=
  ⟨fun hp => ⟨hp.ai, hp.ss, fun W hW =>
      have := hW.nontrivial
      hp.isEquiv_of_incl hW (W.subtype.ne_zero W.subtype_injective)⟩,
    fun ⟨hs, h, h'⟩ => .of_ss h hs h'⟩

theorem IsEquiv.hasFactor_iff_left {Q : Rep R G} (e : π.IsEquiv Q) :
    π.HasFactor i σ ↔ Q.HasFactor i σ :=
  ⟨fun h => h.congr_left e, fun h => h.congr_left e.symm⟩

theorem IsEquiv.hasFactor_iff_right (e : σ.IsEquiv τ) :
    π.HasFactor i σ ↔ π.HasFactor i τ :=
  ⟨fun h => h.congr_right e, fun h => h.congr_right e.symm⟩

/-! ## Density -/

open scoped MonoidAlgebra

theorem IsSS.density_finset (hp : π.IsSS)
    (f : π →ₗ[R] π) (hf : ∀ (e : π.Hom' π) x, f (e x) = e (f x))
    (s : Finset π) :
    ∃ a : R[G], ∀ x ∈ s, π.ρ.asAlgebraHom a x = f x := by
  have := isSS_iff_semisimple.mp hp
  let g : Module.End (Module.End R[G] π.ρ.asModule) π.ρ.asModule :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun e x => hf ((π.asModuleHom _).symm e) x }
  obtain ⟨a, ha⟩ := jacobson_density g s
  exact ⟨a, fun x hx => (ha x hx).symm⟩

theorem IsSS.density (hp : π.IsSS)
    (f : π →ₗ[R] π) (hf : ∀ (e : π.Hom' π) x, f (e x) = e (f x))
    (N : Submodule R π) [Module.Finite R N] :
    ∃ a : R[G], ∀ x ∈ N, π.ρ.asAlgebraHom a x = f x := by
  have h : N.FG := Module.Finite.iff_fg.mp inferInstance
  obtain ⟨s, rfl⟩ := h
  obtain ⟨a, ha⟩ := hp.density_finset f hf s
  exact ⟨a, fun _ hx => LinearMap.eqOn_span (fun x => ha x) hx⟩

theorem IsAI.density [IsAlgClosed R] [TopologicalSpace G] [IsTopologicalGroup G]
    (hp : π.IsAI) (N : Submodule R π) [Module.Finite R N] (f : N →ₗ[R] π) :
    ∃ a : R[G], ∀ x : N, π.ρ.asAlgebraHom a x = f x := by
  obtain ⟨g, rfl⟩ := f.exists_extend
  have h (e : π.Hom' π) (x) : g (e x) = e (g x) := by
    obtain ⟨c, hc⟩ := hp.scalar e
    rw [hc, hc, map_smul]
  obtain ⟨a, ha⟩ := hp.ss.density g h N
  exact ⟨a, fun x => ha x x.2⟩

end Rep
