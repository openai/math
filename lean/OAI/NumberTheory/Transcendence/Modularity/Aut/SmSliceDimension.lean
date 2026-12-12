module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmProduct
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmSub
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmBinary
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmExtract
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Local slices in a global representation

The slice dimension formula for admissible irreducibles of restricted products,
given local factors. We first derive a relative dimension formula under change
in one coordinate; then by minimization we get lines locally and multiplicity one
on the corresponding global slice gives the exact dimensions.

Also a partial trace formula on a slice; the dimension variation is a special case.
-/

@[expose] public section
noncomputable section

namespace Rep

open Module Filter
open scoped Topology

namespace ProductPf

open OAI.NumberTheory.Transcendence.Modularity

/-! ## Partial trace

The multiplicity space approach, splitting off one coordinate. Let the
restriction of π be isotypic of type τ. Inside any subrepresentation W of
that restriction, impose the slice condition that every projection goes into
a given subspace S of τ. Call the resulting space X. By evaluation it is the
product of S with the multiplicity space inside W. We compute traces on X
and its dimension from these two factors.
-/

section Partial

variable {G H : Type} [Group G] [Group H]
  {π : Rep.{0} ℂ G} {τ : Rep.{0} ℂ H}

  {i : H →* G} {W : (π.pull i).Sub}
  {S : Submodule ℂ τ} {X : Submodule ℂ π}

def multSub (τ : Rep.{0} ℂ H) {σ : Rep.{0} ℂ H} (W : σ.Sub) :
    Submodule ℂ (τ.Hom' σ) where
  carrier := {f | ∀ y, f y ∈ W}
  zero_mem' _ := W.zero_mem
  add_mem' hf hg y := W.add_mem (hf y) (hg y)
  smul_mem' c _ hf y := W.smul_mem c (hf y)

variable [TopologicalSpace H] [IsTopologicalGroup H]
  (hf : π.HasFactor i τ)
  (hX : ∀ x : π, x ∈ X ↔ x ∈ W ∧ ∀ p : (π.pull i).Hom' τ, p x ∈ S)

include hf hX

theorem eval_mem (b : S) (f : multSub τ W) : f.val b ∈ X := by
  refine (hX _).mpr ⟨f.property _,fun p => ?_⟩
  obtain ⟨c,h⟩ := hf.ai.scalar (p.comp' f.val)
  exact (show p (f.val b) = _ from h b) ▸ S.smul_mem c b.property

def eval (b : S) : multSub τ W →ₗ[ℂ] X :=
  (τ.evalHom (π.pull i) b).restrict fun {f} h => eval_mem hf hX b ⟨f,h⟩

theorem multSub_finite [Nontrivial S] [Module.Finite ℂ X] : Module.Finite ℂ (multSub τ W) := by
  obtain ⟨b,hb⟩ := exists_ne (0 : S)
  exact Module.Finite.of_injective (eval hf hX b) fun _ _ e =>
    Subtype.ext (hf.ai.irred.hom_ext (x := b.val) (fun h => hb (Subtype.ext h))
      (congrArg Subtype.val e))

variable [Module.Finite ℂ S] [Module.Finite ℂ X]

theorem partial_trace [Nontrivial S] (T : End ℂ X)
    (A : End ℂ S) (B : End ℂ (multSub τ W))
    (hT : ∀ b f, T (eval hf hX b f) = eval hf hX (A b) (B f)) :
    LinearMap.trace ℂ _ T = LinearMap.trace ℂ _ A * LinearMap.trace ℂ _ B := by
  have := multSub_finite hf hX
  let b := finBasis ℂ S
  choose ℓ hℓ using fun j => (b.coord j).exists_extend
  have hl (j) (x : S) : ℓ j x = b.repr x j := LinearMap.congr_fun (hℓ j) x
  let d j : X →ₗ[ℂ] multSub τ W :=
    (extract τ (π.pull i) (ℓ j)).restrict fun {_} h y =>
      hf.ai.extract_mem hf.ss _ W ((hX _).mp h).1 y
  let e j := eval hf hX (b j)
  -- Resolution of the identity.
  have res (x : X) : ∑ j, e j (d j x) = x := by
    refine Subtype.ext (hf.ext fun p => ?_)
    let y : S := ⟨p x, ((hX _).mp x.property).2 p⟩
    rw [Submodule.coe_sum, map_sum]
    convert (congrArg Subtype.val (b.sum_repr y)) using 1
    rw [Submodule.coe_sum]
    exact Finset.sum_congr rfl fun j _ =>
      (hf.ai.proj_extract hf.ss (ℓ j) p x (b j)).trans
        (congrArg (fun c => c • (b j).val) (hl j y))
  have diag (j) :
      d j ∘ₗ T ∘ₗ e j = b.repr (A (b j)) j • B := by
    refine LinearMap.ext fun f => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    dsimp only [e]
    rw [hT, ← hl]
    exact Subtype.ext (hf.ai.extract_apply hf.ss (ℓ j) (B f).val (A (b j)))
  have eqn : T = ∑ j, (T ∘ₗ e j) ∘ₗ d j := LinearMap.ext fun x => by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, ← map_sum, res]
  rw [eqn, map_sum, LinearMap.trace_eq_matrix_trace _ b, Matrix.trace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.trace_comp_comm', diag, map_smul, smul_eq_mul, Matrix.diag_apply,
    LinearMap.toMatrix_apply]

theorem partial_dimension :
    finrank ℂ X = finrank ℂ S * finrank ℂ (multSub τ W) := by
  rcases subsingleton_or_nontrivial S with _|_
  · have : Subsingleton X := ⟨fun x y => Subtype.ext (hf.ext fun p =>
      congrArg Subtype.val (Subsingleton.elim
        (⟨p x, ((hX _).mp x.property).2 p⟩ : S) ⟨p y, ((hX _).mp y.property).2 p⟩))⟩
    rw [finrank_zero_of_subsingleton, finrank_zero_of_subsingleton, zero_mul]
  · have := multSub_finite hf hX
    rw [← Nat.cast_inj (R := ℂ), Nat.cast_mul, ← LinearMap.trace_one,
      ← LinearMap.trace_one, ← LinearMap.trace_one]
    exact partial_trace hf hX 1 1 1 fun _ _ => rfl

end Partial

/-! ## Applying to restricted products -/

variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)] {K U : ∀ i, Subgroup (G i)}
  {π : Rep.{0} ℂ (R.RP K)} {σ : ∀ i, Rep.{0} ℂ (G i)}
  {C D : ∀ i, Submodule ℂ (σ i)}

/-- An element trivial in coordinate i acts as an intertwiner there. -/
def awayEnd (π : Rep.{0} ℂ (R.RP K)) {i : ι} (g : R.RP K) (hg : g i = 1) :
    (π.pull (R.single K i)).Hom' (π.pull (R.single K i)) :=
  hom _ _ (π.ρ g) fun x v => by
    rw [pull_ρ, ← End.mul_apply, ← End.mul_apply, ← map_mul, ← map_mul]
    have : g * R.single K i x = R.single K i x * g := by
      ext j
      rcases eq_or_ne j i with rfl|h
      · simp [hg]
      · simp [h]
    rw [this]

theorem awayEnd_apply (π : Rep.{0} ℂ (R.RP K)) {i : ι} (g : R.RP K)
    (hg : g i = 1) (v : π) : awayEnd π g hg v = π.ρ g v := rfl

/-- Slice condition omitting coordinate i. -/
def restSlice (π : Rep.{0} ℂ (R.RP K)) (C : ∀ j, Submodule ℂ (σ j)) (i : ι) :
    (π.pull (R.single K i)).Sub where
  toSubmodule := {
    carrier := {x | ∀ j, j ≠ i → ∀ p : (π.pull (R.single K j)).Hom' (σ j), p x ∈ C j}
    zero_mem' := by intro j h p; rw [map_zero]; exact (C j).zero_mem
    add_mem' := by
      intro x y hx hy j h p
      rw [map_add]; exact (C j).add_mem (hx j h p) (hy j h p)
    smul_mem' := by intro c x hx j h p; rw [map_smul]; exact (C j).smul_mem c (hx j h p)
  }
  apply_mem_toSubmodule g x hx j h p :=
    hx j h (p.comp' (awayEnd π (R.single K i g) (R.single_ne K h g)))

theorem mem_restSlice (i : ι) (x : π) : x ∈ restSlice π C i ↔
    ∀ j, j ≠ i → ∀ p : (π.pull (R.single K j)).Hom' (σ j), p x ∈ C j := Iff.rfl

theorem slice_at (i : ι) (h : ∀ j, j ≠ i → C j = D j) (x : π) :
    x ∈ π.slice σ C ↔ x ∈ restSlice π D i ∧
      ∀ p : (π.pull (R.single K i)).Hom' (σ i), p x ∈ C i := by
  rw [mem_slice, mem_restSlice]
  refine ⟨fun hx => ⟨fun j hj => h j hj ▸ hx j, hx i⟩, fun ⟨hx,hxi⟩ j => ?_⟩
  rcases eq_or_ne j i with rfl|hj
  · exact hxi
  · rw [h j hj]
    exact hx j hj

section
variable [∀ i, TopologicalSpace (G i)]

theorem openFact (hK : ∀ i, (K i).IsCO) : Fact (∀ i, IsOpen (K i : Set (G i))) :=
  ⟨fun i => (hK i).isOpen⟩

end

/-- Admissible choices of slice data. -/
structure Adapted (K : ∀ i, Subgroup (G i)) (C : ∀ j, Submodule ℂ (σ j)) : Prop where
  finite : ∀ i, Module.Finite ℂ (C i)
  almost : ∀ᶠ i in cofinite, C i = (σ i).Fixed (K i)

theorem Adapted.update [DecidableEq ι] (h : Adapted K C)
    (i : ι) (S : Submodule ℂ (σ i)) [Module.Finite ℂ S] :
    Adapted K (Function.update C i S) where
  finite j := by
    rcases eq_or_ne j i with rfl|hj
    · rw [Function.update_self]; infer_instance
    · rw [Function.update_of_ne hj]; exact h.finite j
  almost := by
    filter_upwards [h.almost, eventually_cofinite_ne i] with j h hj
    rwa [Function.update_of_ne hj]

variable [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]

/-- Invariance under a box amounts to coordinatewise invariance. -/
theorem fixed_eq_slice (hp : π.IsSmooth) (hK : ∀ i, (K i).IsCO)
    (hf : ∀ i, π.HasFactor (R.single K i) (σ i)) (U : ∀ i, Subgroup (G i)) :
    π.Fixed (R.box K U) = π.slice σ (fun i => (σ i).Fixed (U i)) := by
  have := openFact hK
  ext x
  simp only [mem_slice, ← fun i => (hf i).mem_fixed_iff]
  rw [mem_Fixed]
  constructor
  · exact fun hx i => (π.pull (R.single K i)).mem_Fixed.mpr fun g hg =>
      hx _ ((R.single_mem_box ..).mpr hg)
  · intro hx g hg
    have hc := (π.stab x).isClosed_of_isOpen (hp.stab_isOpen x)
    exact mem_stab.mp (R.single_closed_induction K g (· ∈ π.stab x) hc (π.stab x).one_mem
      (fun i _ => (π.stab x).mul_mem (mem_stab.mpr
        ((π.pull (R.single K i)).mem_Fixed.mp (hx i) (g i) ((R.mem_box ..).mp hg i)))))

omit [∀ i, IsTopologicalGroup (G i)] in
theorem adapted_fixed (hf : ∀ i, π.HasFactor (R.single K i) (σ i))
    (hu : ∀ i, (U i).IsCO) (he : ∀ᶠ i in cofinite, U i = K i) :
    Adapted K (fun i => (σ i).Fixed (U i)) where
  finite i := (hf i).ai.adm.finite _ (hu i).isOpen
  almost := he.mono fun _ h => by rw [h]

section

variable [∀ i, T2Space (G i)] [∀ i, LocallyCompactSpace (G i)]
  [∀ i, TotallyDisconnectedSpace (G i)]
variable (hp : π.IsAI) (hK : ∀ i, (K i).IsCO)
  (hf : ∀ i, π.HasFactor (R.single K i) (σ i))
include hp hK hf

theorem slice_finite (hc : Adapted K C) : Module.Finite ℂ (π.slice σ C) := by
  -- Find a box whose fixed space contains this slice.
  have := openFact hK
  have ex (i) : ∃ U : Subgroup (G i), U.IsCO ∧ C i ≤ (σ i).Fixed U ∧
      (C i = (σ i).Fixed (K i) → U = K i) := by
    by_cases h : C i = (σ i).Fixed (K i)
    · exact ⟨_,hK i,h.le,fun _ => rfl⟩
    · obtain ⟨U,hU,hle⟩ := (hf i).ai.smooth.exists_co_fg (Finite.iff_fg.mp (hc.finite i))
      exact ⟨U,hU,hle,fun e => (h e).elim⟩
  choose U hU hle he using ex
  have := hp.adm.finite _ (R.box_co K U (hc.almost.mono he) hU).isOpen
  refine Submodule.finiteDimensional_of_le (S₂ := π.Fixed (R.box K U)) ?_
  rw [fixed_eq_slice hp.smooth hK hf]
  exact fun _ hx => (mem_slice ..).mpr fun i p => hle i ((mem_slice ..).mp hx i p)

/-- Replacing a coordinate by an arbitrary line divides out that factor. -/
theorem slice_ratio (hc : Adapted K C) (hd : Adapted K D)
    (i : ι) (h : ∀ j, j ≠ i → C j = D j) (hi : finrank ℂ (D i) = 1) :
    finrank ℂ (π.slice σ C) = finrank ℂ (C i) * finrank ℂ (π.slice σ D) := by
  have := slice_finite hp hK hf hc
  have := slice_finite hp hK hf hd
  have := hc.finite i
  have := hd.finite i
  rw [partial_dimension (hf i) (slice_at i h),
    partial_dimension (hf i) (slice_at (C := D) i (fun _ _ => rfl)), hi, one_mul]

theorem exists_pos_slice :
    ∃ C, Adapted K C ∧ 0 < finrank ℂ (π.slice σ C) := by
  have := openFact hK
  have := hp.nontrivial
  obtain ⟨x,hx⟩ := exists_ne (0 : π)
  obtain ⟨U,⟨hu,he,-⟩,hb⟩ := (R.box_basis K hK).mem_iff.mp (hp.smooth x)
  refine ⟨_,adapted_fixed hf hu he,?_⟩
  rw [← fixed_eq_slice hp.smooth hK hf]
  have := hp.adm.finite _ (R.box_co K U he hu).isOpen
  exact finrank_pos_iff.mpr ⟨⟨x, π.mem_Fixed.mpr (fun _ hh => hb hh)⟩,0,
    fun h => hx (congrArg Subtype.val h)⟩

theorem exists_line_slice :
    ∃ C, Adapted K C ∧ 0 < finrank ℂ (π.slice σ C) ∧ ∀ i, finrank ℂ (C i) = 1 := by
  classical
  obtain ⟨C,⟨hc,hp'⟩,hm⟩ := (measure (fun C => finrank ℂ (π.slice σ C))).wf.has_min
    {C | Adapted K C ∧ 0 < finrank ℂ (π.slice σ C)} (exists_pos_slice hp hK hf)
  refine ⟨C,hc,hp',fun i => ?_⟩
  have := (hf i).ai.nontrivial
  obtain ⟨y,hy⟩ := exists_ne (0 : σ i)
  have hd := hc.update i (ℂ ∙ y)
  have eqn := slice_ratio hp hK hf hc hd i
    (fun j h => (Function.update_of_ne h ..).symm)
    (by rw [Function.update_self]; exact finrank_span_singleton hy)
  rw [eqn, CanonicallyOrderedAdd.mul_pos] at hp'
  have le : finrank ℂ (π.slice σ C) ≤ _ := not_lt.mp (hm _ ⟨hd,hp'.2⟩)
  rw [eqn] at le
  exact le_antisymm (Nat.le_of_mul_le_mul_right (by simpa using le) hp'.2) hp'.1

theorem eventually_spherical_line :
    ∀ᶠ i in cofinite, finrank ℂ ((σ i).Fixed (K i)) = 1 := by
  obtain ⟨C,hc,-,h⟩ := exists_line_slice hp hK hf
  exact hc.almost.mono fun i hi => hi ▸ h i

end

/-! ## Multiplicity one on all-line slices -/

variable (hp : π.IsAI) (hK : ∀ i, (K i).IsCO)
  (hf : ∀ i, π.HasFactor (R.single K i) (σ i))
include hf

private theorem line_extract {x : π} (hx : x ∈ π.slice σ C) (i : ι)
    {y : σ i} {ℓ : σ i →ₗ[ℂ] ℂ} (hC : C i ≤ ℂ ∙ y) (hℓ : ℓ y = 1) :
    extract (σ i) (π.pull (R.single K i)) ℓ x y = x := by
  refine (hf i).ext fun p => ?_
  rw [(hf i).ai.proj_extract (hf i).ss]
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hC ((mem_slice ..).mp hx i p))
  rw [← hc, map_smul, hℓ, smul_eq_mul, mul_one]

include hp hK

theorem slice_line (h : ∀ i, finrank ℂ (C i) = 1) (hn : Nontrivial (π.slice σ C)) :
    finrank ℂ (π.slice σ C) = 1 := by
  classical
  have := openFact hK
  obtain ⟨v₀,hv₀⟩ := exists_ne (0 : π.slice σ C)
  refine (finrank_eq_one_iff_of_nonzero' v₀ hv₀).mpr fun w₀ => ?_
  let v : π := v₀
  let w : π := w₀
  have hv : v ≠ 0 := fun e => hv₀ (Subtype.ext e)
  -- w is spanned by translates of v on some finite set of coordinates.
  let Z (S : Finset ι) := Submodule.span ℂ
    (Set.range fun g : R.RP K => π.ρ (R.mask K S g) v)
  have ev : ∀ᶠ S in atTop, w ∈ Z S := by
    refine orbit_induction hp.irred hv (fun x => ∀ᶠ S in atTop, x ∈ Z S)
      (.of_forall fun _ => Submodule.zero_mem _) ?_ ?_ w
    · intro _ _ h₁ h₂
      exact (h₁.and h₂).mono fun _ ⟨a,b⟩ => Submodule.add_mem _ a b
    · intro c g
      exact ((R.tendsto_mask K g).eventually ((hp.smooth.lc v).eventually_eq g)).mono
        fun S he => (Z S).smul_mem _ (Submodule.subset_span ⟨g,he⟩)
  obtain ⟨S,hS⟩ := ev.exists
  induction S using Finset.induction_on with
  | empty =>
    have hle : Z ∅ ≤ ℂ ∙ v := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g,rfl⟩
      dsimp only
      rw [show R.mask K (∅ : Finset ι) g = 1 by ext; simp [R.mask_apply], map_one]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hle hS)
    exact ⟨c,Subtype.ext hc⟩
  | @insert i S hi ih =>
    -- Eliminate i with a rank-one operator fixing w.
    obtain ⟨u,hu,hsp⟩ := finrank_eq_one_iff'.mp (h i)
    let y : σ i := u
    have hy : y ≠ 0 := fun e => hu (Subtype.ext e)
    have hC : C i ≤ ℂ ∙ y := by
      intro z hz
      obtain ⟨c,hc⟩ := hsp ⟨z,hz⟩
      exact Submodule.mem_span_singleton.mpr ⟨c,congrArg Subtype.val hc⟩
    obtain ⟨ℓ,hℓ⟩ := Projective.exists_dual_eq_one ℂ hy
    let E := extract (σ i) (π.pull (R.single K i)) ℓ
    let M : End ℂ π := (σ i).evalHom _ y ∘ₗ E
    have Mw : M w = w := line_extract hf w₀.property i hC hℓ
    have Mv : E v y = v := line_extract hf v₀.property i hC hℓ
    suffices le : Z (insert i S) ≤ (Z S).comap M from ih (Mw ▸ (show M w ∈ Z S from le hS))
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    change E (π.ρ _ v) y ∈ Z S
    rw [R.mask_insert _ _ _ _ hi, map_mul, End.mul_apply]
    have hg : R.mask K S g i = 1 := by simp [R.mask_apply,hi]
    let f := (awayEnd π _ hg).comp' (E v)
    have hf' : f y = π.ρ (R.mask K S g) v := congrArg _ Mv
    rw [← hf', ← pull_ρ, ← f.map_ρ]
    change extract _ _ ℓ (f _) y ∈ _
    rw [(hf i).ai.extract_apply_apply (hf i).ss, hf']
    exact (Z S).smul_mem _ (Submodule.subset_span ⟨g,rfl⟩)

/-! ## Dimension formula and pure vectors -/

variable [∀ i, T2Space (G i)] [∀ i, LocallyCompactSpace (G i)]
  [∀ i, TotallyDisconnectedSpace (G i)]

theorem slice_dim (hc : Adapted K C) :
    Module.Finite ℂ (π.slice σ C) ∧ finrank ℂ (π.slice σ C) = ∏ᶠ i, finrank ℂ (C i) := by
  classical
  refine ⟨slice_finite hp hK hf hc,?_⟩
  obtain ⟨B,hb,hp',hl⟩ := exists_line_slice hp hK hf
  obtain ⟨S,he⟩ : ∃ S : Finset ι, ∀ i, i ∉ S → C i = B i := by
    have : {i | C i ≠ B i}.Finite := (hc.almost.and hb.almost).mono fun _ h => h.1.trans h.2.symm
    exact ⟨this.toFinset, by simp⟩
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) (fun i hi => by
    by_contra h; exact hi (show finrank ℂ (C i) = 1 from he i h ▸ hl i))]
  induction S using Finset.induction_on generalizing C with
  | empty =>
    rw [Finset.prod_empty, show C = B from funext fun i => he i (by simp)]
    exact slice_line hp hK hf hl (nontrivial_of_finrank_pos hp')
  | @insert i S hi ih =>
    have := hb.finite i
    have hd := hc.update i (B i)
    have he' (j) (hj : j ∉ S) : Function.update C i (B i) j = B j := by
      rcases eq_or_ne j i with rfl|h
      · exact Function.update_self ..
      · rw [Function.update_of_ne h]
        exact he j (by simp [h,hj])
    rw [slice_ratio hp hK hf hc hd i (fun _ h => (Function.update_of_ne h ..).symm)
      (by rw [Function.update_self,hl]), ih hd he', Finset.prod_insert hi]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]

theorem exists_pure {u : ∀ i, σ i} (hu : ∀ i, u i ≠ 0)
    (he : ∀ᶠ i in cofinite, u i ∈ (σ i).Fixed (K i)) :
    ∃ v : π, v ≠ 0 ∧ ∀ i, ∃ f : (σ i).Hom' (π.pull (R.single K i)), f (u i) = v := by
  let C i := ℂ ∙ u i
  have hc (i) : finrank ℂ (C i) = 1 := finrank_span_singleton (hu i)
  have ha : Adapted K C := by
    refine ⟨fun i => inferInstanceAs (Module.Finite ℂ (ℂ ∙ u i)), ?_⟩
    filter_upwards [he, eventually_spherical_line hp hK hf] with i h hi
    have := (hf i).ai.adm.finite _ (hK i).isOpen
    exact Submodule.eq_of_le_of_finrank_le (show C i ≤ _ from (Submodule.span_singleton_le_iff_mem ..).mpr h)
      (by rw [hi,hc])
  have : Nontrivial (π.slice σ C) := nontrivial_of_finrank_pos (R := ℂ) (by
    simp [(slice_dim hp hK hf ha).2, hc])
  obtain ⟨v,hv⟩ := exists_ne (0 : π.slice σ C)
  refine ⟨v,fun e => hv (Subtype.ext e),fun i => ?_⟩
  obtain ⟨ℓ,hℓ⟩ := Projective.exists_dual_eq_one ℂ (hu i)
  exact ⟨_, line_extract hf v.property i le_rfl hℓ⟩

variable (hu : ∀ i, (U i).IsCO) (he : ∀ᶠ i in cofinite, U i = K i)
include he

theorem eventually_fixed_line :
    ∀ᶠ i in cofinite, finrank ℂ ((σ i).Fixed (U i)) = 1 := by
  filter_upwards [he,eventually_spherical_line hp hK hf] with i e h
  rwa [e]

include hu

theorem finrank_fixed_box :
    finrank ℂ (π.Fixed (R.box K U)) = ∏ᶠ i, finrank ℂ ((σ i).Fixed (U i)) := by
  rw [fixed_eq_slice hp.smooth hK hf]
  exact (slice_dim hp hK hf (adapted_fixed hf hu he)).2

theorem fixed_box_ne_bot :
    π.Fixed (R.box K U) ≠ ⊥ ↔ ∀ i, (σ i).Fixed (U i) ≠ ⊥ := by
  have := openFact hK
  have := hp.adm.finite _ (R.box_co K U he hu).isOpen
  have hi (i) : (σ i).Fixed (U i) ≠ ⊥ ↔ finrank ℂ ((σ i).Fixed (U i)) ≠ 0 := by
    have := (hf i).ai.adm.finite _ (hu i).isOpen
    rw [← Nat.pos_iff_ne_zero, finrank_pos_iff, Submodule.nontrivial_iff_ne_bot]
  rw [← Submodule.nontrivial_iff_ne_bot, ← finrank_pos_iff (R := ℂ),
    Nat.pos_iff_ne_zero, finrank_fixed_box hp hK hf hu he]
  exact ⟨fun h i => (hi i).mpr fun e => h
           (finprod_eq_zero _ i e (eventually_fixed_line hp hK hf he)),
         fun h => finprod_ne_zero fun i => (hi i).mp (h i)⟩

end ProductPf

end Rep
