module

public import OAI.NumberTheory.Transcendence.Exponential.CM.Label

/-!
# A single type generating the CM torus

Let K be a large Galois CM field containing i. Choose the CM type above
i, **flipped at the identity place**.

* Its Galois translates span the whole space of balanced functions
  (pair sums constant) over ℚ or ℂ. This will mean the associated
  Hodge cocharacters generate the full torus allowed by polarization.
* Its labels, varying the distinguished embedding, span all CM labels
  on this field.

The reason is elementary: by translation we can put the single flip
at any place, then undo the flip by averaging (provided [K:ℚ] ≠ 4).

This will let us contain every finite set of CM periods, up to monomial
relations, by the periods of a **single** CM abelian variety for which
upper bounds on both comparison and Galois images are given by ordinary
pairing alone.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential

open NumberField InfinitePlace
open scoped Classical

namespace CMType

variable {E R : Type*} [Field E] [Field R]

/-- The indicator as a vector. -/
def indicator (p : CMType E) (R : Type*) [Field R] (x : E →+* ℂ) : R := p.delta x

lemma indicator_apply (p : CMType E) (x) :
    p.indicator R x = if x ∈ p then 1 else 0 := by
  unfold indicator delta; split <;> simp

@[simp] lemma indicator_star (p : CMType E) (x) :
    p.indicator R (star x) = 1 - p.indicator R x := by simp [indicator]

@[simp] lemma indicator_compl (p : CMType E) :
    pᶜ.indicator R = 1 - p.indicator R := by ext; simp [indicator]

lemma indicator_flip_sub (p : CMType E) (i x) :
    (p.flip i).indicator R x - p.indicator R x =
      if InfinitePlace.mk x = i then 1 - 2 * p.indicator R x else 0 := by
  by_cases InfinitePlace.mk x = i <;> by_cases x ∈ p <;>
    simp [indicator_apply, mem_flip, *]
  ring

variable [NumberField E]

lemma sum_indicator_flip_sub (p : CMType E) :
    (∑ i, (p.flip i).indicator R) - 1 =
      ((Fintype.card (InfinitePlace E) : R) - 2) • p.indicator R := by
  ext x
  have h := Fintype.sum_ite_eq (InfinitePlace.mk x) (fun _ => 1 - 2 * p.indicator R x)
  simp_rw [← indicator_flip_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h
  simp only [Pi.sub_apply, Pi.one_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination h

lemma balanced_expand (p : CMType E) (f : (E →+* ℂ) → R) (t)
    (h : ∀ x, f x + f (star x) = t) :
    t • p.indicator R +
      ∑ i, f (star (p.equivPlace.symm i).1) • ((p.flip i).indicator R - p.indicator R)
    = f := by
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, indicator_flip_sub,
    smul_eq_mul, mul_ite, mul_zero, Fintype.sum_ite_eq]
  by_cases hx : x ∈ p
  · have : p.equivPlace.symm (InfinitePlace.mk x) = ⟨x, hx⟩ :=
      p.equivPlace.symm_apply_apply ⟨x, hx⟩
    rw [indicator_apply, ite_eq_left hx, this]
    linear_combination - h x
  · have hx' := (p.star_mem_iff _).mpr hx
    have : p.equivPlace.symm (InfinitePlace.mk x) = ⟨_, hx'⟩ := by
      rw [← mk_conjugate_eq x]
      exact p.equivPlace.symm_apply_apply ⟨_, hx'⟩
    simp [indicator_apply, hx, this]

lemma balanced_mem_of_flip [CharZero R] [IsTotallyComplex E]
    (large : 4 < Module.finrank ℚ E)
    (p : CMType E) (V : Submodule R ((E →+* ℂ) → R)) (one : 1 ∈ V)
    (flip : ∀ i, (p.flip i).indicator R ∈ V)
    (f) (t) (h : ∀ x, f x + f (star x) = t) : f ∈ V := by
  have two : 2 < Fintype.card (InfinitePlace E) := by
    rw [IsTotallyComplex.finrank] at large
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces]
    omega
  have ne : (Fintype.card (InfinitePlace E) : R) - 2 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast two.ne')
  have hp : p.indicator R ∈ V := by
    apply (V.smul_mem_iff ne).mp
    rw [← sum_indicator_flip_sub]
    exact V.sub_mem (V.sum_mem (fun i _ => flip i)) one
  rw [← balanced_expand p f t h]
  exact V.add_mem (V.smul_mem _ hp) (V.sum_mem (fun i _ =>
    V.smul_mem _ (V.sub_mem (flip i) hp)))

omit [NumberField E] in
lemma mem_flip_equiv (p : CMType E) (f : (E →+* ℂ) → (E →+* ℂ))
    (hf : Function.Injective f) (hs : ∀ x, f (star x) = star (f x))
    (hp : ∀ x, f x ∈ p ↔ x ∈ p) (y x) :
    f x ∈ p.flip (InfinitePlace.mk (f y)) ↔ x ∈ p.flip (InfinitePlace.mk y) := by
  rw [mem_flip, mem_flip, hp, mk_eq_iff, mk_eq_iff]
  change ((_ ∨ star (f x) = f y) ↔ _) ↔ ((_ ∨ star x = y) ↔ _)
  rw [← hs, hf.eq_iff, hf.eq_iff]

variable [IsCMField E]

/-- Flag after postcomposing. -/
def shift (p : CMType E) (g : GQ) : CMType E where
  carrier := {x | actEmb g x ∈ p}
  star_mem_iff_carrier x := by simp [actEmb_star]

@[simp] lemma mem_shift (p : CMType E) (g x) : x ∈ p.shift g ↔ actEmb g x ∈ p := Iff.rfl

@[simp] lemma delta_shift (p : CMType E) (g x) :
    (p.shift g).delta x = p.delta (actEmb g x) := by simp [delta]

lemma label_eq_delta_shift (p : CMType E) (x g) :
    p.label x g = (p.shift g).delta x := by rw [label_apply, delta_shift]

@[simp] lemma shift_one (p : CMType E) : p.shift 1 = p := by ext; simp

lemma shift_conj (p : CMType E) :
    p.shift (galRes (Complex.conjAe.restrictScalars ℚ)) = pᶜ := by ext; simp

lemma one_mem_of_shifts (p : CMType E)
    (V : Submodule R ((E →+* ℂ) → R)) (h : ∀ g, (p.shift g).indicator R ∈ V) :
    1 ∈ V := by
  have h' := V.add_mem (h (galRes (Complex.conjAe.restrictScalars ℚ))) (h 1)
  simpa [shift_conj] using h'

lemma one_mem_span_label (p : CMType E) :
    1 ∈ Submodule.span ℚ (Set.range p.label) := by
  obtain ⟨x⟩ : Nonempty (E →+* ℂ) := inferInstance
  nth_rw 1 [← sub_add_cancel 1 (p.label x), ← p.label_star]
  exact Submodule.add_mem _
    (Submodule.subset_span (Set.mem_range_self _))
    (Submodule.subset_span (Set.mem_range_self _))

end CMType

namespace GiantField

open CMType
variable (G : GiantField)

/-- Distinguished embedding. -/
abbrev inc : G.K →+* ℂ := G.K.val.toRingHom

/-- i. -/
def ii : G.K := ⟨Complex.I, G.I_mem⟩

@[simp] lemma inc_ii : G.inc G.ii = Complex.I := rfl

lemma star_pos_iff (x : G.K →+* ℂ) :
    star x G.ii = Complex.I ↔ x G.ii ≠ Complex.I := by
  rw [RingHom.star_apply]
  have sq : G.ii ^ 2 = -1 := Subtype.ext Complex.I_sq
  have hsq : x G.ii ^ 2 = Complex.I ^ 2 := by rw [← map_pow, sq, Complex.I_sq]; simp
  have ne : -Complex.I ≠ Complex.I := fun e => by
    have := congrArg Complex.im e
    norm_num at this
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h <;> simp [h, ne]

/-- The imprimitive type above i. -/
def positive : CMType G.K :=
  ⟨{x | x G.ii = Complex.I}, G.star_pos_iff⟩

lemma mem_positive (x) : x ∈ G.positive ↔ x G.ii = Complex.I := Iff.rfl

lemma inc_mem_positive : G.inc ∈ G.positive := rfl

/-- Distinguished type. -/
def giant : CMType G.K :=
  G.positive.flip (InfinitePlace.mk G.inc)

lemma exists_shift_giant (i) : ∃ g, G.giant.shift g = G.positive.flip i := by
  obtain ⟨⟨y, hy⟩, rfl⟩ := G.positive.equivPlace.surjective i
  obtain ⟨g, hg⟩ := surjective_actEmb y G.inc
  change actEmb g y = _ at hg
  use g
  unfold giant
  rw [← hg]
  ext x
  rw [mem_shift]
  apply mem_flip_equiv _ (actEmb g) _ (actEmb_star g)
  · intro z
    rw [mem_positive, mem_positive]
    calc
      _ ↔ actEmb g z G.ii = actEmb g y G.ii := by rw [hg, inc_ii]
      _ ↔ z G.ii = y G.ii := by
        rw [actEmb_apply, actEmb_apply, Subtype.coe_inj, g.injective.eq_iff,
          ← Subtype.coe_inj, coe_toQbar, coe_toQbar]
      _ ↔ _ := by rw [(G.mem_positive _).mp hy]
  · exact Function.LeftInverse.injective (g := actEmb g⁻¹)
      (fun x => by rw [← actEmb_mul, inv_mul_cancel, actEmb_one])

/-- Shifted flags span all balanced functions. -/
lemma mem_span_shift {R : Type*} [Field R] [CharZero R]
    (f : (G.K →+* ℂ) → R) (t) (h : ∀ x, f x + f (star x) = t) :
    f ∈ Submodule.span R (Set.range (fun g => (G.giant.shift g).indicator R)) := by
  refine balanced_mem_of_flip G.large G.positive _
    (one_mem_of_shifts G.giant _ (fun g => Submodule.subset_span (Set.mem_range_self g)))
    ?_ _ _ h
  intro i
  obtain ⟨g, hg⟩ := G.exists_shift_giant i
  rw [← hg]
  exact Submodule.subset_span (Set.mem_range_self g)

/-- All embeddings via precomposition, by normality. -/
lemma exists_inc_comp (y : G.K →+* ℂ) :
    ∃ σ : Gal(G.K/ℚ), G.inc.comp σ = y := by
  obtain ⟨g, rfl⟩ := surjective_actEmb G.inc y
  exact ⟨_, (actEmb_eq_restrictK G.K g).symm⟩

lemma exists_pull_giant (i) : ∃ σ : G.K →+* G.K, G.giant.pull σ = G.positive.flip i := by
  obtain ⟨⟨y, hy⟩, rfl⟩ := G.positive.equivPlace.surjective i
  obtain ⟨σ, hσ⟩ := G.exists_inc_comp y
  let f : G.K →+* G.K := σ.symm
  have e : y.comp f = G.inc := by
    ext; simp [← hσ, f]
  have fi : f G.ii = G.ii := y.injective <|
    (RingHom.congr_fun e G.ii).trans ((G.mem_positive _).mp hy).symm
  use f
  unfold giant
  rw [← e]
  ext x
  rw [mem_pull]
  apply mem_flip_equiv _ (fun x => x.comp f) _ (fun _ => rfl)
  · intro z
    rw [mem_positive, mem_positive, RingHom.comp_apply, fi]
  · intro x y h
    ext r
    obtain ⟨r, rfl⟩ := σ.symm.surjective r
    exact RingHom.congr_fun h r

/-- All labels are spanned by the labels of the distinguished type. -/
lemma label_mem_span (p : CMType G.K) (x) :
    p.label x ∈ Submodule.span ℚ (Set.range G.giant.label) := by
  let L : ((G.K →+* ℂ) → ℚ) →ₗ[ℚ] (GQ → ℚ) := {
    toFun := fun f g => f (actEmb g x)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let V := Submodule.span ℚ (Set.range G.giant.label)
  change p.indicator ℚ ∈ V.comap L
  refine balanced_mem_of_flip G.large G.positive _ (one_mem_span_label G.giant)
    ?_ _ 1 (fun x => by simp)
  intro i
  obtain ⟨σ, hσ⟩ := G.exists_pull_giant i
  rw [← hσ]
  change (G.giant.pull σ).label x ∈ V
  rw [label_pull]
  exact Submodule.subset_span (Set.mem_range_self _)

end GiantField
end OAI.NumberTheory.Transcendence.Exponential
