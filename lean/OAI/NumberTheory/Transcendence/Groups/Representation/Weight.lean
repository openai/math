module

public import OAI.NumberTheory.Transcendence.Groups.Representation.Basic
public import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Characters and diagonalizable group representations

* Linear independence, weight projections, weight decomposition criterion.
* `Diagonalizable`: coordinates spanned by characters. Every regular finite-dimensional
  representation splits as a direct sum of weight spaces.
* Applies to ℂˣ, giving cocharacter weights indexed by ℤ.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Function Matrix Module

section Abstract

variable {k G V W : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {ρ : Representation k G V} {σ : Representation k G W}

/-- Scalar function of a character. -/
def charFn : (G →* kˣ) →* (G → k) where
  toFun χ g := χ g
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem charFn_apply (χ : G →* kˣ) (g : G) : charFn χ g = χ g := rfl

theorem linearIndependent_charFn :
    LinearIndependent k (charFn : (G →* kˣ) → (G → k)) :=
  (linearIndependent_monoidHom G k).comp (fun χ => (Units.coeHom k).comp χ)
    (fun _ _ h => MonoidHom.ext fun g => Units.ext (DFunLike.congr_fun h g))

variable (k G) in
def charSpan : Submodule k (G → k) :=
  Submodule.span k (Set.range charFn)

theorem mem_charSpan (χ : G →* kˣ) : charFn χ ∈ charSpan k G :=
  Submodule.subset_span (Set.mem_range_self _)

/-- Coefficient on the character span (totalized to all functions). -/
def charCoeff (χ : G →* kˣ) : Dual k (G → k) :=
  (Finsupp.lapply χ).comp (linearIndependent_charFn.repr.exists_extend.choose)

theorem charCoeff_eq_repr (χ : G →* kˣ) {f : G → k} (hf : f ∈ charSpan k G) :
    charCoeff χ f = linearIndependent_charFn.repr ⟨f, hf⟩ χ :=
  DFunLike.congr_fun
    (DFunLike.congr_fun linearIndependent_charFn.repr.exists_extend.choose_spec ⟨f, hf⟩) χ

@[simp]
theorem charCoeff_charFn (χ : G →* kˣ) : charCoeff χ (charFn χ) = 1 := by
  rw [charCoeff_eq_repr _ (mem_charSpan _),
    linearIndependent_charFn.repr_eq_single χ _ rfl, Finsupp.single_eq_same]

theorem charCoeff_charFn_of_ne {χ ψ : G →* kˣ} (h : χ ≠ ψ) :
    charCoeff χ (charFn ψ) = 0 := by
  rw [charCoeff_eq_repr _ (mem_charSpan _),
    linearIndependent_charFn.repr_eq_single ψ _ rfl, Finsupp.single_eq_of_ne h]

theorem eq_zero_of_charCoeff {f : G → k} (hf : f ∈ charSpan k G)
    (h : ∀ χ, charCoeff χ f = 0) : f = 0 := by
  simp_rw [charCoeff_eq_repr _ hf] at h
  simpa [show linearIndependent_charFn.repr ⟨f, hf⟩ = 0 from Finsupp.ext h] using
    (linearIndependent_charFn.linearCombination_repr ⟨f, hf⟩).symm

theorem charCoeff_translate (χ : G →* kˣ) {f : G → k} (hf : f ∈ charSpan k G) (g : G) :
    charCoeff χ (fun x => f (g * x)) = (χ g : k) • charCoeff χ f := by
  let t : (G → k) →ₗ[k] (G → k) := LinearMap.pi fun x => LinearMap.proj (g * x)
  change charCoeff χ (t f) = _
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨ψ, rfl⟩ := hf
    have ht : t (charFn ψ) = (ψ g : k) • charFn ψ := by ext; simp [t]
    rw [ht, map_smul]
    by_cases h : χ = ψ
    · rw [h]
    · rw [charCoeff_charFn_of_ne h, smul_zero, smul_zero]
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add, map_add, map_add, smul_add, hx, hy]
  | smul _ _ _ hx => rw [map_smul, map_smul, map_smul, hx, smul_comm]

/-! ## Weight projections -/

section Proj

variable [FiniteDimensional k V]

def weightProj (ρ : Representation k G V) (χ : G →* kˣ) : End k V :=
  (evalEquiv k V).symm.toLinearMap.comp <|
    LinearMap.mk₂ k (fun v (l : Dual k V) => charCoeff χ (fun g => l (ρ g v)))
      (fun v w l => by simp_rw [map_add]; exact map_add _ _ _)
      (fun c v l => by simp_rw [map_smul]; exact map_smul (charCoeff χ) c (fun g => l (ρ g v)))
      (fun _ _ _ => map_add _ _ _) (fun c v l => map_smul (charCoeff χ) c (fun g => l (ρ g v)))

theorem dual_weightProj (ρ : Representation k G V) (χ : G →* kˣ) (v : V) (l : Dual k V) :
    l (weightProj ρ χ v) = charCoeff χ (fun g => l (ρ g v)) := by
  unfold weightProj
  exact DFunLike.congr_fun ((evalEquiv k V).apply_symm_apply _) l

theorem weightProj_mem_of_coeff (v : V)
    (hv : ∀ l : Dual k V, (fun g => l (ρ g v)) ∈ charSpan k G) (χ : G →* kˣ) :
    weightProj ρ χ v ∈ charWeight ρ χ := by
  intro g
  rw [← sub_eq_zero, ← forall_dual_apply_eq_zero_iff k]
  intro l
  rw [map_sub, sub_eq_zero, map_smul, dual_weightProj, ← charCoeff_translate χ (hv l) g]
  rw [← LinearMap.comp_apply, dual_weightProj]
  simp only [map_mul, End.mul_apply, LinearMap.comp_apply]

theorem map_weightProj [FiniteDimensional k W] (f : V →ₗ[k] W)
    (he : ∀ g v, f (ρ g v) = σ g (f v)) (χ : G →* kˣ) (v : V) :
    f (weightProj ρ χ v) = weightProj σ χ (f v) := by
  rw [← sub_eq_zero, ← forall_dual_apply_eq_zero_iff k]
  intro l
  rw [map_sub, sub_eq_zero, dual_weightProj, ← LinearMap.comp_apply, dual_weightProj]
  simp only [LinearMap.comp_apply, he]

theorem RepStable.weightProj_mem {P : Submodule k V} (hp : RepStable ρ P)
    (χ : G →* kˣ) {v : V} (hv : v ∈ P) :
    weightProj ρ χ v ∈ P := by
  have e := map_weightProj (ρ := ρ.subrepresentation P hp.le_comap) (σ := ρ)
    P.subtype (fun _ _ => rfl) χ ⟨v, hv⟩
  exact e ▸ (Submodule.coe_mem _)

end Proj

theorem coeff_of_weight {χ : G →* kˣ} {v : V} (hv : v ∈ charWeight ρ χ) (l : Dual k V) :
    (fun g => l (ρ g v)) = l v • charFn χ := by
  ext g
  rw [hv g, map_smul, Pi.smul_apply, charFn_apply, smul_eq_mul, smul_eq_mul, mul_comm]

theorem weightProj_eq_self [FiniteDimensional k V] {χ : G →* kˣ} {v : V}
    (hv : v ∈ charWeight ρ χ) : weightProj ρ χ v = v := by
  rw [← sub_eq_zero, ← forall_dual_apply_eq_zero_iff k]
  intro l
  rw [map_sub, sub_eq_zero, dual_weightProj, coeff_of_weight hv, map_smul, charCoeff_charFn,
    smul_eq_mul, mul_one]

theorem weightProj_eq_zero [FiniteDimensional k V] {χ ψ : G →* kˣ} (hne : χ ≠ ψ) {v : V}
    (hv : v ∈ charWeight ρ ψ) : weightProj ρ χ v = 0 := by
  rw [← forall_dual_apply_eq_zero_iff k]
  intro l
  rw [dual_weightProj, coeff_of_weight hv, map_smul, charCoeff_charFn_of_ne hne, smul_zero]

theorem independent_charWeight (ρ : Representation k G V) : iSupIndep (charWeight ρ) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum χ hχ
  rw [← forall_dual_apply_eq_zero_iff k]
  intro l
  have he : ∑ ψ ∈ s, l (v ψ) • charFn ψ = 0 := by
    ext g
    rw [Finset.sum_apply, Pi.zero_apply]
    calc
      _ = ∑ ψ ∈ s, l (ρ g (v ψ)) := Finset.sum_congr rfl fun ψ hψ =>
        congrFun (coeff_of_weight (hv ψ hψ) l).symm g
      _ = 0 := by rw [← map_sum, ← map_sum, hsum, map_zero, map_zero]
  have he' := congrArg (charCoeff χ) he
  rw [map_sum, Finset.sum_eq_single_of_mem χ hχ, map_smul, charCoeff_charFn, smul_eq_mul,
    mul_one, map_zero] at he'
  · exact he'
  · intro ψ _ hne
    rw [map_smul, charCoeff_charFn_of_ne (Ne.symm hne), smul_zero]

theorem finite_charWeight [FiniteDimensional k V] (ρ : Representation k G V) :
    Set.Finite {χ | charWeight ρ χ ≠ ⊥} := by
  let := (independent_charWeight ρ).fintypeNeBotOfFiniteDimensional
  change Finite {χ // charWeight ρ χ ≠ ⊥}
  infer_instance

theorem repStable_charWeight (ρ : Representation k G V) (χ : G →* kˣ) :
    RepStable ρ (charWeight ρ χ) :=
  fun g _ hv => (hv g).symm ▸ (charWeight ρ χ).smul_mem _ hv

/-- A representation split into weight spaces. -/
def SplitWeights (ρ : Representation k G V) : Prop :=
  ⨆ χ, charWeight ρ χ = ⊤

namespace SplitWeights

theorem internal [DecidableEq (G →* kˣ)] (h : SplitWeights ρ) : DirectSum.IsInternal (charWeight ρ) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (independent_charWeight _) h

theorem ssRep (h : SplitWeights ρ) : ρ.IsSemisimpleRepresentation := by
  refine ssRep_of_iSup _ (repStable_charWeight _) (fun χ => ssRep_of_scalar fun g => ?_) h
  exact ⟨χ g, fun v => Subtype.ext (v.property g)⟩

@[elab_as_elim]
theorem induction (h : SplitWeights ρ) {motive : V → Prop} (v : V)
    (weight : ∀ χ v, v ∈ charWeight ρ χ → motive v)
    (add : ∀ v w, motive v → motive w → motive (v + w)) : motive v :=
  Submodule.iSup_induction (motive := motive) (charWeight ρ)
    (h.symm ▸ Submodule.mem_top) weight (weight 1 _ (Submodule.zero_mem _)) add

theorem coeff_mem (h : SplitWeights ρ) (v : V) (l : Dual k V) :
    (fun g => l (ρ g v)) ∈ charSpan k G := by
  induction v using h.induction with
  | weight χ v hv =>
    rw [coeff_of_weight hv]
    exact (charSpan k G).smul_mem _ (mem_charSpan χ)
  | add _ _ hv hw =>
    simp_rw [map_add]
    exact (charSpan k G).add_mem hv hw

theorem proj_mem [FiniteDimensional k V] (h : SplitWeights ρ) (χ : G →* kˣ) (v : V) :
    weightProj ρ χ v ∈ charWeight ρ χ :=
  weightProj_mem_of_coeff v (h.coeff_mem v) χ

theorem of_coeff_mem [FiniteDimensional k V]
    (h : ∀ v (l : Dual k V), (fun g => l (ρ g v)) ∈ charSpan k G) :
    SplitWeights ρ := by
  let P := ⨆ χ, charWeight ρ χ
  refine top_unique fun v _ => (Submodule.Quotient.mk_eq_zero P).mp ?_
  rw [← forall_dual_apply_eq_zero_iff k]
  intro l
  let p := l.comp P.mkQ
  have he : (fun g => p (ρ g v)) = 0 := by
    apply eq_zero_of_charCoeff (h v p)
    intro χ
    rw [← dual_weightProj]
    have hv : P.mkQ (weightProj ρ χ v) = 0 :=
      (Submodule.Quotient.mk_eq_zero P).mpr <|
        (le_iSup (charWeight ρ) χ) (weightProj_mem_of_coeff v (h v) χ)
    exact (congrArg l hv).trans (map_zero l)
  change p v = 0
  simpa using congrFun he 1

/-- Truncation to any finite set supporting all nonzero weight spaces gives the
weight decomposition. The lemma allows reindexing weights, e.g. by integers. -/
theorem sum_proj [FiniteDimensional k V] (h : SplitWeights ρ)
    {ι : Type*} (s : Finset ι) (f : ι → G →* kˣ) (hi : Set.InjOn f s)
    (hs : ∀ χ, charWeight ρ χ ≠ ⊥ → χ ∈ f '' (s : Set ι))
    (v : V) :
    ∑ i ∈ s, weightProj ρ (f i) v = v := by
  induction v using h.induction with
  | weight χ v hv =>
    by_cases hχ : charWeight ρ χ = ⊥
    · rw [hχ, Submodule.mem_bot] at hv
      simp [hv]
    · obtain ⟨i, his, rfl⟩ := hs χ hχ
      rw [Finset.sum_eq_single_of_mem i his, weightProj_eq_self hv]
      exact fun j hj hji => weightProj_eq_zero (fun he => hji (hi hj his he)) hv
  | add _ _ hx hy => simp [Finset.sum_add_distrib, hx, hy]

end SplitWeights

/-- Choose a basis adapted to a spanning family of subspaces. -/
theorem exists_basis_of_iSup {ι n : Type*} (P : ι → Submodule k V) (ht : ⨆ i, P i = ⊤)
    (b₀ : Basis n k V) :
    ∃ (b : Basis n k V) (w : n → ι), ∀ j, b j ∈ P (w j) := by
  have hs : ⊤ ≤ Submodule.span k {v | ∃ i, v ∈ P i} := by
    rw [← ht]
    exact iSup_le fun i _ hv => Submodule.subset_span ⟨i, hv⟩
  let b := Basis.ofSpan hs
  let e := b.indexEquiv b₀
  have h (j) : ∃ i, b.reindex e j ∈ P i := by
    rw [Basis.reindex_apply]
    exact Basis.ofSpan_subset hs (Set.mem_range_self (e.symm j))
  choose w hw using h
  exact ⟨_, w, hw⟩

theorem SplitWeights.exists_basis (h : SplitWeights ρ) {n : Type*} (b₀ : Basis n k V) :
    ∃ (b : Basis n k V) (χ : n → G →* kˣ), ∀ j, b j ∈ charWeight ρ (χ j) :=
  exists_basis_of_iSup _ h b₀

theorem splitWeights_of_basis {n : Type*} (b : Basis n k V) (χ : n → G →* kˣ)
    (hb : ∀ j, b j ∈ charWeight ρ (χ j)) : SplitWeights ρ :=
  top_unique <| b.span_eq ▸ Submodule.span_le.mpr
    (Set.range_subset_iff.mpr fun j => (le_iSup (charWeight ρ) (χ j)) (hb j))

theorem maps_weight (f : V →ₗ[k] W) (he : ∀ g v, f (ρ g v) = σ g (f v))
    {χ : G →* kˣ} {v : V} (hv : v ∈ charWeight ρ χ) :
    f v ∈ charWeight σ χ :=
  fun g => by rw [← he, hv g, map_smul]

end Abstract

/-! ## Regular characters -/

variable {X Y : Type} [Group X] [Group Y] [Preaffine X] [Preaffine Y]

/-- The character group. -/
def characters (X : Type) [Group X] [Preaffine X] : Subgroup (X →* ℂˣ) where
  carrier := {χ | Regular χ}
  one_mem' := regular_monoidHom_one
  mul_mem' := Regular.monoidHom_mul
  inv_mem' := Regular.monoidHom_inv

theorem mem_characters {χ : X →* ℂˣ} : χ ∈ characters X ↔ Regular χ := Iff.rfl

theorem regular_charFn [RegularInv X] (χ : X →* ℂˣ) :
    Regular (charFn χ) ↔ Regular χ :=
  (regular_units_hom_iff χ).symm

theorem Regular.charFn {χ : X →* ℂˣ} (h : Regular χ) : Regular (charFn χ) :=
  h.units_val

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ X V}

theorem CoeffRegular.regular_weight [RegularInv X] (hr : CoeffRegular ρ)
    {χ : X →* ℂˣ} (h : charWeight ρ χ ≠ ⊥) : Regular χ := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨l, hl⟩ := Projective.exists_dual_eq_one ℂ hv0
  have e := coeff_of_weight hv l
  rw [hl, one_smul] at e
  rw [← regular_charFn, ← e]
  exact hr v l

section

variable {G : Type} [Group G]

def charAlg (A : Subgroup (G →* ℂˣ)) : Subalgebra ℂ (G → ℂ) :=
  Algebra.adjoin ℂ (charFn '' (A : Set (G →* ℂˣ)))

theorem charAlg_le {A : Subgroup (G →* ℂˣ)} {S : Subalgebra ℂ (G → ℂ)} :
    charAlg A ≤ S ↔ ∀ χ ∈ A, charFn χ ∈ S :=
  Algebra.adjoin_le_iff.trans Set.image_subset_iff

theorem charAlg_span (A : Subgroup (G →* ℂˣ)) :
    (charAlg A).toSubmodule = Submodule.span ℂ (charFn '' (A : Set (G →* ℂˣ))) := by
  let M := A.toSubmonoid.map charFn
  rw [charAlg, Algebra.adjoin_eq_span]
  change Submodule.span ℂ (Submonoid.closure (M : Set (G → ℂ)) : Set (G → ℂ)) = _
  rw [Submonoid.closure_eq]
  rfl

theorem charFn_mem_charAlg {A : Subgroup (G →* ℂˣ)} {χ : G →* ℂˣ} :
    charFn χ ∈ charAlg A ↔ χ ∈ A := by
  change charFn χ ∈ (charAlg A).toSubmodule ↔ _
  rw [charAlg_span]
  exact ⟨fun h => by_contra fun hn => linearIndependent_charFn.notMem_span_image hn h,
    fun h => Submodule.subset_span ⟨_, h, rfl⟩⟩

theorem charAlg_mono : Monotone (charAlg (G := G)) :=
  fun _ _ h => charAlg_le.mpr fun _ hχ => charFn_mem_charAlg.mpr (h hχ)

end

theorem charAlg_le_coords : charAlg (characters X) ≤ coords X :=
  charAlg_le.mpr fun _ h => (mem_characters.mp h).charFn.mem_coords

theorem characters_le {A : Subgroup (X →* ℂˣ)} (h : coords X ≤ charAlg A) :
    characters X ≤ A :=
  fun _ hχ => charFn_mem_charAlg.mp (h (charAlg_le_coords (charFn_mem_charAlg.mpr hχ)))

/-- Diagonalizability: coordinates spanned by characters. -/
def Diagonalizable (X : Type) [Group X] [Preaffine X] : Prop :=
  charAlg (characters X) = coords X

theorem diagonalizable_of_le (h : coords X ≤ charAlg (characters X)) :
    Diagonalizable X :=
  le_antisymm charAlg_le_coords h

namespace Diagonalizable

theorem split [FiniteDimensional ℂ V] (h : Diagonalizable X) (hr : CoeffRegular ρ) :
    SplitWeights ρ := by
  refine .of_coeff_mem fun v l => ?_
  have := (hr v l).mem_coords
  rw [← h] at this
  rw [← Subalgebra.mem_toSubmodule, charAlg_span] at this
  exact Submodule.span_mono (Set.image_subset_range _ _) this

theorem reductive (h : Diagonalizable X) : Reductive X := by
  intro _ _ _ _ _ hr
  exact (h.split hr).ssRep

theorem zInducing (h : Diagonalizable X) :
    ZInducing (fun x (χ : characters X) => charFn χ.val x) := by
  rw [zInducing_pi_complex_iff]
  have he : Set.range (fun χ : characters X => charFn χ.val) =
      charFn '' (characters X : Set (X →* ℂˣ)) :=
    (Set.image_eq_range _ _).symm
  rw [he]
  exact h

theorem ext [ZSeparated X] (h : Diagonalizable X) {x y : X}
    (e : ∀ χ : X →* ℂˣ, Regular χ → χ x = χ y) : x = y :=
  h.zInducing.injective (funext fun χ => congrArg Units.val (e χ.val χ.prop))

theorem commute [ZSeparated X] (h : Diagonalizable X) (x y : X) : _root_.Commute x y :=
  h.ext fun χ _ => by rw [map_mul, map_mul, mul_comm]

end Diagonalizable

def precomposeChar (f : X →* Y) : (Y →* ℂˣ) →* (X →* ℂˣ) where
  toFun χ := χ.comp f
  map_one' := rfl
  map_mul' _ _ := rfl

theorem Regular.precomposeChar {f : X →* Y} (hf : Regular f) :
    (characters Y).map (precomposeChar f) ≤ characters X := by
  rintro _ ⟨χ, h, rfl⟩
  exact (mem_characters.mp h).monoidHom_comp hf

namespace Diagonalizable

omit [Preaffine X] in
theorem pull_le (h : Diagonalizable Y) (f : X →* Y) {A : Subgroup (X →* ℂˣ)}
    (ha : (characters Y).map (precomposeChar f) ≤ A) :
    (coords Y).map (functionPull f) ≤ charAlg A := by
  rw [← h, Subalgebra.map_le, charAlg_le]
  exact fun χ hχ => charFn_mem_charAlg.mpr (ha ⟨_, hχ, (rfl : precomposeChar f χ = _)⟩)

theorem of_zInducing (h : Diagonalizable Y) (f : X →* Y) (hf : ZInducing f) :
    Diagonalizable X := by
  apply diagonalizable_of_le
  rw [hf]
  exact h.pull_le f hf.regular.precomposeChar

theorem subgroup (h : Diagonalizable X) (H : Subgroup X) : Diagonalizable H :=
  h.of_zInducing H.subtype zInducing_subtype_val

theorem characters_of_zInducing (h : Diagonalizable Y) (f : X →* Y) (hf : ZInducing f) :
    (characters Y).map (precomposeChar f) = characters X := by
  refine le_antisymm hf.regular.precomposeChar (characters_le ?_)
  rw [hf]
  exact h.pull_le f le_rfl

theorem prod (hx : Diagonalizable X) (hy : Diagonalizable Y) :
    Diagonalizable (X × Y) :=
  diagonalizable_of_le (sup_le
    (hx.pull_le (MonoidHom.fst X Y) regular_monoidHom_fst.precomposeChar)
    (hy.pull_le (MonoidHom.snd X Y) regular_monoidHom_snd.precomposeChar))

theorem pi {ι : Type} {A : ι → Type} [∀ i, Group (A i)] [∀ i, Preaffine (A i)]
    (h : ∀ i, Diagonalizable (A i)) :
    Diagonalizable (∀ i, A i) := by
  apply diagonalizable_of_le
  refine iSup_le fun i => (h i).pull_le (Pi.evalMonoidHom A i) ?_
  exact Regular.precomposeChar (regular_apply i)

end Diagonalizable

theorem SplitWeights.coeffRegular (h : SplitWeights ρ)
    (hw : ∀ χ, charWeight ρ χ ≠ ⊥ → Regular χ) : CoeffRegular ρ := by
  intro v l
  induction v using h.induction with
  | weight χ v hv =>
    by_cases hχ : charWeight ρ χ = ⊥
    · rw [hχ, Submodule.mem_bot] at hv
      simp only [hv, map_zero]
      exact regular_const
    rw [coeff_of_weight hv]
    exact (regular_const (y := l v)).smul (hw χ hχ).charFn
  | add _ _ hx hy =>
    simp_rw [map_add]; exact hx.add hy

section Model

variable {G : Type} [Group G] (A : Subgroup (G →* ℂˣ))

private theorem charModel_inv :
    letI : Preaffine G := ⟨charAlg A⟩
    RegularInv G := by
  let : Preaffine G := ⟨charAlg A⟩
  constructor
  rw [regular_iff_le_comap]
  refine charAlg_le.mpr fun χ hχ => ?_
  change (fun x => (χ x⁻¹ : ℂ)) ∈ charAlg A
  rw [show _ = charFn (χ⁻¹) from funext fun x => congrArg Units.val (map_inv χ x)]
  exact charFn_mem_charAlg.mpr (A.inv_mem hχ)

theorem pull_GL_le_charAlg {n : Type} [Fintype n] [DecidableEq n]
    (f : G →* GL n ℂ) (hs : SplitWeights (toRep f))
    (hw : ∀ χ, charWeight (toRep f) χ ≠ ⊥ → χ ∈ A) :
    (coords (GL n ℂ)).map (functionPull f) ≤ charAlg A := by
  let : Preaffine G := ⟨charAlg A⟩
  have : RegularInv G := charModel_inv A
  apply regular_iff_map_le.mp
  rw [regular_iff_coeff_toRep]
  refine hs.coeffRegular fun χ hχ => ?_
  rw [← regular_charFn, regular_iff]
  exact charFn_mem_charAlg.mpr (hw χ hχ)

theorem pull_units_le_charAlg (χ : G →* ℂˣ) (hχ : χ ∈ A) :
    (coords ℂˣ).map (functionPull χ) ≤ charAlg A := by
  let : Preaffine G := ⟨charAlg A⟩
  have : RegularInv G := charModel_inv A
  apply regular_iff_map_le.mp
  rw [← regular_charFn, regular_iff]
  exact charFn_mem_charAlg.mpr hχ

end Model

section Stable

variable {k G H V : Type*} [Field k] [Group G] [Group H] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} {σ : Representation k H V}

theorem repStable_span_singleton (v : V) :
    RepStable ρ (k ∙ v) ↔ ∃ χ, v ∈ charWeight ρ χ := by
  constructor
  · intro h
    by_cases hv : v = 0
    · exact ⟨1, hv ▸ Submodule.zero_mem _⟩
    choose f hf using fun g => Submodule.mem_span_singleton.mp
      (h g (Submodule.mem_span_singleton_self v))
    let χ : G →* k := {
      toFun := f
      map_one' := smul_left_injective k hv (by simp [hf])
      map_mul' := fun g g' => smul_left_injective k hv (by
        dsimp only
        rw [hf, map_mul, End.mul_apply, mul_comm (f g), mul_smul, hf, ← map_smul, hf])
    }
    exact ⟨χ.toHomUnits, fun g => (hf g).symm⟩
  · rintro ⟨χ, hv⟩ g w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul, hv g, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩

theorem SplitWeights.transfer (h : SplitWeights ρ)
    (he : ∀ P, RepStable ρ P → RepStable σ P) : SplitWeights σ := by
  apply top_unique
  rw [← h]
  refine iSup_le fun χ v hv => ?_
  obtain ⟨ψ, hv'⟩ := (repStable_span_singleton v).mp
    (he _ ((repStable_span_singleton v).mpr ⟨χ, hv⟩))
  exact (le_iSup (charWeight σ) ψ) hv'

end Stable

section Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

theorem diagonalizable_iff_split (G : Subgroup (GL n ℂ)) :
    Diagonalizable G ↔ SplitWeights (tautRep G) :=
  ⟨fun h => h.split (coeffRegular_taut _), fun h => diagonalizable_of_le
    (pull_GL_le_charAlg _ G.subtype h (fun _ => (coeffRegular_taut G).regular_weight))⟩

theorem Diagonalizable.of_dense_GL {G : Subgroup (GL n ℂ)}
    (h : Diagonalizable X) (f : X →* G) (hf : Regular f)
    (hd : zClosure (Set.range f) = Set.univ) :
    Diagonalizable G :=
  (diagonalizable_iff_split G).mpr
    ((h.split ((coeffRegular_taut G).comp hf)).transfer
      fun P => ((coeffRegular_taut G).repStable_comp_of_dense f hd P).mp)

theorem Diagonalizable.range_GL (h : Diagonalizable X)
    (f : X →* GL n ℂ) (hf : Regular f) :
    Diagonalizable f.range :=
  h.of_dense_GL f.rangeRestrict (regular_subtype_iff.mpr hf)
    (by rw [f.rangeRestrict_surjective.range_eq]; simp)

theorem Diagonalizable.subgroup_GL {G H : Subgroup (GL n ℂ)}
    (hd : Diagonalizable G) (h : H ≤ G) :
    Diagonalizable H :=
  hd.of_zInducing (Subgroup.inclusion h) (zInducing_inclusion h)

end Matrix

/-! ## Cocharacters -/

theorem coords_units_le_charAlg {A : Subgroup (ℂˣ →* ℂˣ)}
    (ha : MonoidHom.id ℂˣ ∈ A) : coords ℂˣ ≤ charAlg A := by
  rw [zInducing_id (X := ℂˣ)]
  exact pull_units_le_charAlg A (MonoidHom.id _) ha

theorem diagonalizable_units : Diagonalizable ℂˣ :=
  diagonalizable_of_le (coords_units_le_charAlg regular_monoidHom_id)

theorem characters_units : characters ℂˣ = Subgroup.zpowers (MonoidHom.id ℂˣ) :=
  le_antisymm (characters_le <| coords_units_le_charAlg <| Subgroup.mem_zpowers _)
    (Subgroup.zpowers_le.mpr regular_monoidHom_id)

theorem regular_iff_zpowGroupHom (χ : ℂˣ →* ℂˣ) :
    Regular χ ↔ ∃ i, zpowGroupHom i = χ := by
  rw [← mem_characters, characters_units, Subgroup.mem_zpowers_iff]
  have he (i : ℤ) : MonoidHom.id ℂˣ ^ i = zpowGroupHom i :=
    MonoidHom.ext fun _ => MonoidHom.zpow_apply _ _ _
  simp_rw [he]

section CharZero

variable {k V : Type*} [Field k] [CharZero k]

theorem two_zpow_injective : Injective (fun i : ℤ => (2 : k) ^ i) := by
  intro i j h
  have : (2 : ℚ) ^ i = (2 : ℚ) ^ j := (Rat.cast_injective (α := k)) (by simpa using h)
  exact (zpow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective this

theorem zpowGroupHom_injective : Injective (zpowGroupHom (α := kˣ)) := by
  intro i j h
  apply two_zpow_injective (k := k)
  simpa using congrArg Units.val (DFunLike.congr_fun h (Units.mk0 2 (by norm_num)))

variable [AddCommGroup V] [Module k V]

theorem independent_cocharWeight (ρ : Representation k kˣ V) :
    iSupIndep (cocharWeight ρ) :=
  (independent_charWeight ρ).comp zpowGroupHom_injective

variable [FiniteDimensional k V]

theorem finite_cocharWeight (ρ : Representation k kˣ V) :
    Set.Finite {i | cocharWeight ρ i ≠ ⊥} :=
  (finite_charWeight ρ).preimage zpowGroupHom_injective.injOn

def cocharSupport (ρ : Representation k kˣ V) : Finset ℤ :=
  (finite_cocharWeight ρ).toFinset

theorem mem_cocharSupport (ρ : Representation k kˣ V) (i : ℤ) :
    i ∈ cocharSupport ρ ↔ cocharWeight ρ i ≠ ⊥ :=
  Set.Finite.mem_toFinset _

end CharZero

namespace CoeffRegular

variable [FiniteDimensional ℂ V] {τ : Representation ℂ ℂˣ V}

theorem split_cochar (h : CoeffRegular τ) : SplitWeights τ :=
  diagonalizable_units.split h

theorem iSup_cocharWeight (h : CoeffRegular τ) :
    ⨆ i, cocharWeight τ i = ⊤ := by
  apply top_unique
  rw [← h.split_cochar]
  refine iSup_le fun χ => ?_
  by_cases hχ : charWeight τ χ = ⊥
  · exact hχ ▸ bot_le
  obtain ⟨i, rfl⟩ := (regular_iff_zpowGroupHom χ).mp (h.regular_weight hχ)
  exact le_iSup (cocharWeight τ) i

theorem internal_cocharWeight (h : CoeffRegular τ) :
    DirectSum.IsInternal (cocharWeight τ) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (independent_cocharWeight τ) h.iSup_cocharWeight

@[elab_as_elim]
theorem cochar_induction (h : CoeffRegular τ) {motive : V → Prop} (v : V)
    (weight : ∀ i v, v ∈ cocharWeight τ i → motive v)
    (add : ∀ v w, motive v → motive w → motive (v + w)) : motive v :=
  Submodule.iSup_induction (motive := motive) (cocharWeight τ)
    (h.iSup_cocharWeight.symm ▸ Submodule.mem_top) weight (weight 0 _ (Submodule.zero_mem _)) add

theorem exists_basis_cochar (h : CoeffRegular τ) {n : Type*} (b₀ : Basis n ℂ V) :
    ∃ (b : Basis n ℂ V) (w : n → ℤ), ∀ j, b j ∈ cocharWeight τ (w j) :=
  exists_basis_of_iSup _ h.iSup_cocharWeight b₀

theorem cocharProj_mem (h : CoeffRegular τ) (i : ℤ) (v : V) :
    weightProj τ (zpowGroupHom i) v ∈ cocharWeight τ i :=
  h.split_cochar.proj_mem _ _

theorem sum_cocharProj (h : CoeffRegular τ) {s : Finset ℤ}
    (hs : cocharSupport τ ⊆ s) (v : V) :
    ∑ i ∈ s, weightProj τ (zpowGroupHom i) v = v := by
  refine h.split_cochar.sum_proj s zpowGroupHom zpowGroupHom_injective.injOn ?_ v
  intro χ hχ
  obtain ⟨i, rfl⟩ := (regular_iff_zpowGroupHom χ).mp (h.regular_weight hχ)
  exact ⟨i, hs ((mem_cocharSupport _ _).mpr hχ), rfl⟩

theorem cochar_apply (h : CoeffRegular τ) {s : Finset ℤ}
    (hs : cocharSupport τ ⊆ s) (t : ℂˣ) (v : V) :
    τ t v = ∑ i ∈ s, (t : ℂ) ^ i • weightProj τ (zpowGroupHom i) v := by
  calc
    _ = τ t (∑ i ∈ s, weightProj τ (zpowGroupHom i) v) := by rw [h.sum_cocharProj hs]
    _ = _ := (map_sum ..).trans <| Finset.sum_congr rfl fun i _ =>
      mem_cocharWeight.mp (h.cocharProj_mem i v) t

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {σ : Representation ℂ ℂˣ W}

/-- Weight spaces with an equivariant map. -/
theorem map_cocharWeight (h : CoeffRegular τ) (f : V →ₗ[ℂ] W)
    (he : ∀ t v, f (τ t v) = σ t (f v)) (i : ℤ) :
    (cocharWeight τ i).map f = cocharWeight σ i ⊓ LinearMap.range f := by
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨maps_weight f he hv, ⟨v, rfl⟩⟩
  · rintro _ ⟨hw, v, rfl⟩
    exact ⟨_, h.cocharProj_mem i v, (map_weightProj f he _ _).trans (weightProj_eq_self hw)⟩

end CoeffRegular

end OAI.NumberTheory.Transcendence.Groups
