module

public import OAI.NumberTheory.Transcendence.Modularity.Seed.Types
public import OAI.NumberTheory.Transcendence.Modularity.CNL.Coeff
import OAI.NumberTheory.Transcendence.Modularity.CNL.Trdeg
import OAI.NumberTheory.Transcendence.Modularity.CNL.BaseChangePS

/-!
# Explicit local charts

A convenient method for constructing a chart (`Def.Chart`) for a
family of representations:
* Choose a strictly flat, absolutely integral parameter ring S.
* For a set of tagged elements (sufficiently exhaustive), express the
  matrices over S.
* Check the formulas capture all points.
* Check low transcendence degree generically for the tagged entries.

Then take the topological image ring (absolute integral, low dimension);
all untagged entries can be filled in by compactness.

Here we also give two applications: unramified representations
and the regular model.
-/


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity.Seed
open Arith Arith.Local Filter Topology IsLocalRing
open Nat (Primes)

variable {p q : Primes}


namespace Atlas

open CNL
open scoped Matrix MvPowerSeries.WithPiTopology
open Function

/-! ### Topological image -/

section

open MvPowerSeries
variable {O : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O]

lemma image {S : CNL O} (h : S.Strict) {I : Type} (x : I → S)
    (hx : (Set.range x).Finite) :
    ∃ (R : CNL O) (f : R →ₐ[O] S) (y : I → R),
      Injective f ∧ (∀ i, f (y i) = x i) ∧
      Dense (Algebra.adjoin O (Set.range y) : Set R) := by
  let σ := Set.range x
  have : Finite σ := hx
  choose c hc using (fun a : σ ↦ h a.val)
  obtain ⟨g,-,hg⟩ := exists_evalPS (Algebra.ofId O S) _ hc
  have := isNoetherianRing_of_surjective _ _ g.rangeRestrict.toRingHom g.rangeRestrict_surjective
  have := IsLocalRing.of_surjective' g.rangeRestrict.toRingHom g.rangeRestrict_surjective
  have : CompactSpace g.range :=
    isCompact_iff_compactSpace.mp (isCompact_range (CNL.continuous g))
  let z (a : σ) := g.rangeRestrict (X a) + algebraMap O g.range (c a)
  let y i := z ⟨_, i, rfl⟩
  have : IsTopologicalRing g.range := inferInstanceAs (IsTopologicalRing g.range.toSubring)
  refine ⟨of O g.range, g.range.val, y, Subtype.val_injective, fun i ↦ ?_, ?_⟩
  · exact sub_eq_iff_eq_add.mp (hg ⟨_, i, rfl⟩).symm |>.symm
  refine (dense_adjoin_image g.rangeRestrict (CNL.continuous _)
    g.rangeRestrict_surjective (dense_adjoin_X _ _)).mono (Algebra.adjoin_le ?_)
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  have hza : z a ∈ Set.range y := by
    obtain ⟨_, i, rfl⟩ := a
    exact ⟨i,rfl⟩
  rw [← add_sub_cancel_right (g.rangeRestrict _) (algebraMap O _ (c a))]
  exact sub_mem (Algebra.subset_adjoin hza) (Subalgebra.algebraMap_mem _ _)

end

section

abbrev Quad := Fin 2 × Fin 2

def InField {K : Type} [Field K] (E : Subfield K) (m : M₂ K) : Prop :=
  ∀ i j, m i j ∈ E

variable {O : Type} [CommRing O] {I : Type} {S : CNL O}

/-- The tagged entries are generated rationally by four parameters. -/
def Thin (S : CNL O) (m : I → M₂ S) : Prop :=
  ∀ (K : Type) [Field K] [Algebra O K] (j : S →ₐ[O] K), Injective j →
    ∃ u : Quad → K, ∀ E : Subfield K, (∀ a, algebraMap O K a ∈ E) → (∀ i, u i ∈ E) →
      ∀ t, InField E (j.toRingHom.mapMatrix (m t))

def entries {A : Type} (m : I → M₂ A) (i : I × Quad) := m i.1 i.2.1 i.2.2

variable [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O]
  [IsTopologicalRing O] [CompactSpace O] [T2Space O]

lemma Thin.image {m : I → M₂ S} (h : Thin S m)
    (ha : S.AbsDomain) (hf : (Set.range m).Finite) :
    ∃ (R : CNL O) (f : R →ₐ[O] S) (n : I → M₂ R),
      (∀ i, f.toRingHom.mapMatrix (n i) = m i) ∧
      R.AbsDomain ∧
      ringKrullDim R ≤ 5 ∧
      Dense (Algebra.adjoin O (Set.range (entries n)) : Set R) := by
  have he : (Set.range (entries m)).Finite := by
    refine ((hf.prod (Set.finite_univ (α := Quad))).image (entries id)).subset ?_
    rintro _ ⟨⟨i, z⟩, rfl⟩
    exact ⟨⟨m i,z⟩, ⟨⟨_,rfl⟩, trivial⟩,rfl⟩
  obtain ⟨R, f, y, hi, hy, hd⟩ := Atlas.image ha.strict (entries m) he
  have hr := ha.of_injective f hi
  refine ⟨R,f,fun i ↦ Matrix.of fun a b ↦ y (i,a,b),
    fun i ↦ Matrix.ext fun a b ↦ hy (i,a,b), hr, ?_, hd⟩
  have := hr.torsionFree
  have := ha.domain
  let j := IsScalarTower.toAlgHom O S (FractionRing S)
  have hj : Injective j := IsFractionRing.injective _ _
  obtain ⟨u,hu⟩ := h _ j hj
  refine (dim_le_of_dense_algebraic R hd (j.comp f) (hj.comp hi) u ?_).trans ?_
  · rintro _ ⟨⟨i,a,b⟩, rfl⟩
    rw [AlgHom.comp_apply, hy]
    let E := Subfield.closure (Set.range (algebraMap O (FractionRing S)) ∪ Set.range u)
    refine isAlgebraic_algebraMap (R := E) ⟨_, hu E
      (fun x ↦ Subfield.subset_closure (Or.inl ⟨x,rfl⟩))
      (fun z ↦ Subfield.subset_closure (Or.inr ⟨z,rfl⟩)) i a b⟩
  · rw [IsDiscreteValuationRing.ringKrullDim_eq_one]
    norm_num [Quad]

end

/-! ### Filling in untagged entries -/

variable {ρ : Res p} {B : RepO p q → Prop} {F : CoeffField p}

abbrev Fiber (ρ : Res p) (B : RepO p q → Prop) :=
  {s // Point ρ B s}

def Covered (ρ : Res p) (B : RepO p q → Prop) (F : CoeffField p) : Prop :=
  ∃ c : Def.Chart F q, c.Tame ρ B

lemma cover_or_empty
    (h : (∃ s, Point ρ B s) → ∀ᶠ F in largeCoeff p, Covered ρ B F) :
    Def.GoodAt ρ q B := by
  by_cases he : ∃ s, Point ρ B s
  · exact h he
  filter_upwards [largeCoeff_fd p] with F hF
  refine ⟨⟨_, absDomain_base (integers F), fun _ ↦ 1⟩, ?_, ?_,
    fun r _ _ hc hr hb ↦ (he ⟨r,hc,hr,hb⟩).elim⟩
  · change ringKrullDim (integers F) ≤ _
    rw [IsDiscreteValuationRing.ringKrullDim_eq_one]
    norm_num
  · intro x
    exact subset_closure (Subalgebra.algebraMap_mem _ x)

variable {I : Type}

def Enough (ρ : Res p) (B : RepO p q → Prop) (tag : I → GQp q) : Prop :=
  ∀ (H : Subgroup (GQp q)), IsClosed (H : Set (GQp q)) →
    (∀ g, (∀ s : Fiber ρ B, s.val g = 1) → g ∈ H) →
    (∀ i, tag i ∈ H) → ∀ g, g ∈ H

lemma cover [FiniteDimensional ℚ_[p] F] (hb : Steady B) (he : ∃ s, Point ρ B s)
    {tag : I → GQp q} (ht : Injective tag) (hh : Enough ρ B tag)
    (S : CNL (integers F)) (ha : S.AbsDomain) (m : I → M₂ S)
    (hf : (Set.range m).Finite) (h : Thin S m)
    (hv : ∀ s, Point ρ B s → ∃ f : S →ₐ[integers F] OBar p,
      ∀ i, f.toRingHom.mapMatrix (m i) = (s (tag i)).val) :
    Covered ρ B F := by
  obtain ⟨R, f, n, hn, hr, hd, hdense⟩ := h.image ha hf
  choose k hk using (fun s : Fiber ρ B ↦ hv _ s.prop)
  let j s := (k s).comp f
  have hj s i : (j s).toRingHom.mapMatrix (n i) = (s.val (tag i)).val := by
    rw [← hk, ← hn]
    rfl
  have hu i : IsUnit (n i) := by
    let s : Fiber ρ B := ⟨_, he.choose_spec⟩
    have := isLocalHom_OBar (j s).toRingHom
    rw [Matrix.isUnit_iff_isUnit_det, ← isUnit_map_iff (j s).toRingHom,
      RingHom.map_det, hj, ← Matrix.isUnit_iff_isUnit_det]
    exact Units.isUnit _
  let eval := MonoidHom.pi fun s ↦
    Matrix.GeneralLinearGroup.map (n := Fin 2) (j s).toRingHom
  let reps := MonoidHom.pi fun s : Fiber ρ B ↦ s.val
  have cev : Continuous eval := continuous_pi fun s ↦
    Units.continuous_map (continuous_matrix fun _ _ ↦
      (continuous_OBar (j s)).comp (by fun_prop))
  have : CompactSpace (M₂ R) := inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → R))
  have creps : Continuous reps := continuous_pi fun s ↦ s.prop.continuous
  let u i := (hu i).unit
  have ev i : eval (u i) = reps (tag i) := funext fun s ↦ Units.ext (hj s i)
  have hex : ∀ g, ∃ x, eval x = reps g :=
    hh (eval.range.comap reps) ((isCompact_range cev).isClosed.preimage creps)
      (fun g hg ↦ ⟨1, (map_one _).trans (funext hg).symm⟩)
      (fun i ↦ ⟨_, ev i⟩)
  choose x hx using hex
  let mat := extend tag u x
  have em g : eval (mat g) = reps g := by
    unfold mat
    by_cases e : ∃ i, tag i = g
    · obtain ⟨i,rfl⟩ := e
      rw [ht.extend_apply, ev]
    · rw [extend_apply' _ _ _ e, hx]
  refine ⟨⟨R,hr,mat⟩, hd, hdense.mono (Algebra.adjoin_mono ?_), ?_⟩
  · rintro _ ⟨⟨i, a, b⟩, rfl⟩
    refine ⟨(tag i,a,b), ?_⟩
    change mat (tag i) a b = _
    unfold mat
    rw [ht.extend_apply]
    rfl
  · intro s y χ hc _ hs _ hcχ huχ hrχ e
    let t : Fiber ρ B :=
      ⟨_, GR.continuous_twist (GR.continuous_change hc y) hcχ, e, hb hs y χ huχ hrχ⟩
    exact ⟨j t, fun g ↦ congrFun (em g) t⟩

/-! ### Rationality -/

namespace InField

variable {K : Type} [Field K] {E : Subfield K} {x y : M₂ K}

lemma one (E : Subfield K) : InField E 1 := by
  intro i j
  rw [Matrix.one_apply]
  split <;> simp

lemma add (hx : InField E x) (hy : InField E y) : InField E (x + y) :=
  fun i j ↦ add_mem (hx i j) (hy i j)

lemma sub (hx : InField E x) (hy : InField E y) : InField E (x - y) :=
  fun i j ↦ sub_mem (hx i j) (hy i j)

lemma mul (hx : InField E x) (hy : InField E y) : InField E (x * y) := by
  intro i j
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ ↦ mul_mem (hx i k) (hy k j)

lemma smul (hx : InField E x) {a} (ha : a ∈ E) : InField E (a • x) :=
  fun i j ↦ mul_mem ha (hx i j)

lemma inv (hx : InField E x) : InField E x⁻¹ := by
  rw [Matrix.inv_def, Matrix.det_fin_two, Matrix.adjugate_fin_two, Ring.inverse_eq_inv]
  refine smul ?_ (inv_mem (sub_mem (mul_mem (hx ..) (hx ..)) (mul_mem (hx ..) (hx ..))))
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hx _ _]

end InField

/-! ### Tame criterion -/

lemma Frob_out (q : Primes) : Frob q ∉ inertia q := by
  rw [← absDegree_eq_one, absDegree_Frob]
  exact one_ne_zero (α := ZHat)

lemma full (H : Subgroup (GQp q)) (hc : IsClosed (H : Set (GQp q)))
    (hf : Frob q ∈ H) (hi : inertia q ≤ H) (g) : g ∈ H := by
  refine closure_minimal ?_ hc (dense_Frob q g)
  rintro _ ⟨n,i,hi',rfl⟩
  exact mul_mem (zpow_mem hf _) (hi hi')

section

variable {O : Type} [CommRing O]

def ThinPair (S : CNL O) (f n : M₂ S) : Prop :=
  ∀ (K : Type) [Field K] [Algebra O K] (j : S →ₐ[O] K), Injective j →
    ∃ u : Quad → K, ∀ E : Subfield K, (∀ a, algebraMap O K a ∈ E) → (∀ i, u i ∈ E) →
      InField E (j.toRingHom.mapMatrix f) ∧ InField E (j.toRingHom.mapMatrix n)

end

lemma cover_tame [FiniteDimensional ℚ_[p] F] (hb : Steady B) (he : ∃ s, Point ρ B s)
    (ht : ∀ s, Point ρ B s → Tame s)
    (S : CNL (integers F)) (ha : S.AbsDomain) (f n : M₂ S)
    (h : ThinPair S f n)
    (hv : ∀ s, Point ρ B s → ∃ j : S →ₐ[integers F] OBar p,
      j.toRingHom.mapMatrix f = phi s ∧ j.toRingHom.mapMatrix n = N s) :
    Covered ρ B F := by
  refine cover hb he (tag := fun b ↦ cond b (tau q) (Frob q)) ?_ ?_ S ha
    (fun b ↦ cond b (n + 1) f) (Set.finite_range _) ?_ ?_
  · have hne : Frob q ≠ tau q := ne_of_mem_of_not_mem (tau_mem q) (Frob_out q) |>.symm
    rintro (_|_) (_|_) <;> simp [hne,hne.symm]
  · intro H hc hzero hh
    refine full H hc (hh false) (fun g hg ↦ ?_)
    obtain ⟨y,hy,hw⟩ := tau_wild hg
    rw [← div_mul_cancel g y]
    refine mul_mem (hzero _ (fun s ↦ (ht _ s.prop).wild _ hw))
      (closure_minimal ?_ hc hy)
    rintro _ ⟨k,rfl⟩
    exact pow_mem (hh true) _
  · intro K _ _ j hj
    obtain ⟨u,hu⟩ := h K j hj
    refine ⟨u,fun E ho hu' ↦ ?_⟩
    obtain ⟨hf,hn⟩ := hu E ho hu'
    rintro (_|_)
    · exact hf
    · simp only [Bool.cond_true, map_add, map_one]
      exact hn.add (.one E)
  · intro s hs
    obtain ⟨j,hf,hn⟩ := hv s hs
    refine ⟨j, ?_⟩
    rintro (_|_)
    · exact hf
    · rw [Bool.cond_true, map_add, map_one, hn, N, sub_add_cancel, Bool.cond_true]

/-! ### Power series around a center -/

abbrev Ambient (F : CoeffField p) [FiniteDimensional ℚ_[p] F] (σ : Type) [Finite σ] :=
  (base (integers F)).ps σ

lemma ambient_abs (F : CoeffField p) [FiniteDimensional ℚ_[p] F] (σ : Type) [Finite σ] :
    (Ambient F σ).AbsDomain :=
  (absDomain_base _).ps σ

section

open MvPowerSeries

variable {σ O : Type} [CommRing O]

def coords (center : σ → O) (i : σ) : MvPowerSeries σ O :=
  C (center i) + X i

lemma eval_center [FiniteDimensional ℚ_[p] F] [Finite σ]
    (center : σ → integers F) (x : σ → OBar p)
    (h : ∀ i, residue _ (x i) = residue _ (algebraMap _ (OBar p) (center i))) :
    ∃ j : (Ambient F σ) →ₐ[integers F] OBar p,
      ∀ i, j (coords center i) = x i := by
  obtain ⟨j,hC,hX⟩ := exists_evalPS_OBar (base (integers F)) (Algebra.ofId _ _)
    (fun i ↦ x i - algebraMap _ (OBar p) (center i))
    (fun i ↦ (residue_eq_zero_iff _).mp (by rw [map_sub, h, sub_self]))
  exact ⟨j,fun i ↦ by rw [coords, map_add, hC, hX, Algebra.ofId_apply, add_sub_cancel]⟩

end

lemma center_large {σ : Type} [Finite σ] (x : σ → OBar p) :
    ∀ᶠ (F : CoeffField p) in largeCoeff p, ∃ c : σ → integers F, ∀ i, algebraMap _ (OBar p) (c i) = x i := by
  filter_upwards [eventually_all.mpr fun i ↦ largeCoeff_mem_int (x i)] with F h
  exact Classical.skolem.mp h

/-! ### Unramified -/

lemma unram (ρ : Res p) : Def.GoodAt ρ q GR.Unram := by
  refine cover_or_empty fun he ↦ ?_
  obtain ⟨s₀, hs₀⟩ := he
  filter_upwards [largeCoeff_fd p, center_large (fun i : Quad ↦ phi s₀ i.1 i.2)]
    with F hF ⟨c,hc⟩
  let f := Matrix.of fun i j ↦ coords c (i,j)
  refine cover_tame steady_unram ⟨s₀,hs₀⟩ (fun _ hs ↦ .of_unram hs.good)
    _ (ambient_abs F Quad) f 0 ?_ ?_
  · intro K _ _ j _
    refine ⟨fun z ↦ j (f z.1 z.2), fun E _ hu ↦ ⟨fun i k ↦ hu (i,k), ?_⟩⟩
    rw [map_zero]
    exact fun _ _ ↦ zero_mem _
  · intro s hs
    obtain ⟨j,hj⟩ := eval_center c (fun z ↦ phi s z.1 z.2) (fun z ↦ by
      rw [hc]
      exact congrArg (fun r ↦ phi r z.1 z.2) (hs.reduce.trans hs₀.reduce.symm))
    exact ⟨j, Matrix.ext (fun i k ↦ hj (i,k)), by
      rw [map_zero, N, hs.good _ (tau_mem q), Units.val_one, sub_self]⟩

/-! ### The regular model -/

variable {x : GR (GQp q) ℤ_[p]}

lemma finite_inertia (hx : Base x) (hl : ¬Light x) :
    (Set.range fun g : inertia q ↦ (x g.val).val).Finite := by
  let t (m : GL (Fin 2) (ZMod p)) :=
    {y | ∃ g ∈ inertia q, red x g = m ∧ y = (x g).val}
  have ht m : (t m).Finite := by
    rcases (t m).eq_empty_or_nonempty with e|⟨_,g,hg,rfl,rfl⟩
    · rw [e]; exact Set.finite_empty
    refine (Set.toFinite ({(x g).val, -(x g).val} : Set _)).subset ?_
    rintro _ ⟨k,hk,h,rfl⟩
    obtain ⟨a,ha,e⟩ := hx.scalar hl (div_mem hk hg)
      (by rw [map_div, h, div_self'])
    rw [← div_mul_cancel k g, map_mul, Units.val_mul, e, smul_mul_assoc, one_mul]
    rcases sq_eq_one_iff.mp ha with rfl | rfl <;> simp
  refine (Set.finite_iUnion ht).subset ?_
  rintro _ ⟨g,rfl⟩
  exact Set.mem_iUnion.mpr ⟨_, g, g.prop, rfl, rfl⟩

lemma map_inv_mat {A D : Type} [CommRing A] [CommRing D] (f : A →+* D) (m : M₂ A)
    (h : IsUnit (Matrix.det m)) :
    f.mapMatrix m⁻¹ = (f.mapMatrix m)⁻¹ :=
  (Matrix.inv_eq_left_inv (by rw [← map_mul, Matrix.nonsing_inv_mul m h, map_one])).symm

lemma cover_regular [FiniteDimensional ℚ_[p] F] (hx : Base x) (hl : ¬Light x)
    (he : ∃ s, Point ρ (InType x) s)
    (S : CNL (integers F)) (ha : S.AbsDomain) (C Z : M₂ S)
    (h : ThinPair S C Z)
    (hv : ∀ s, Point ρ (InType x) s →
      ∃ (j : S →ₐ[integers F] OBar p) (u z : GL (Fin 2) (OBar p)),
        j.toRingHom.mapMatrix C = u.val ∧ j.toRingHom.mapMatrix Z = z.val ∧
        s (Frob q) = u * (up x (Frob q) * z) * u⁻¹ ∧
        ∀ g ∈ inertia q, s g = u * up x g * u⁻¹) :
    Covered ρ (InType x) F := by
  have hC : IsUnit (Matrix.det C) := by
    obtain ⟨j,u,_,e,-⟩ := hv _ he.choose_spec
    have := isLocalHom_OBar j.toRingHom
    rw [← isUnit_map_iff j.toRingHom, RingHom.map_det, e, ← Matrix.isUnit_iff_isUnit_det]
    exact u.isUnit
  let b := (algebraMap (integers F) S).comp (algebraMap ℤ_[p] _)
  let t g := b.mapMatrix (x g).val
  let tag (i : Option (inertia q)) := i.elim (Frob q) Subtype.val
  let m i := C * (t (tag i) * i.elim Z (fun _ ↦ 1)) * C⁻¹
  refine cover (steady_in x) he (tag := tag) ?_ ?_ S ha m ?_ ?_ ?_
  · have e (g : inertia q) : g.val ≠ Frob q :=
      ne_of_mem_of_not_mem g.prop (Frob_out q)
    rintro (_|g) (_|k) h
    · rfl
    · exact (e k h.symm).elim
    · exact (e g h).elim
    · exact congrArg some (Subtype.ext h)
  · intro H hc _ hh
    exact full H hc (hh none) (fun g hg ↦ hh (some ⟨g,hg⟩))
  · refine (((finite_inertia hx hl).image (fun v ↦ C * (b.mapMatrix v * 1) * C⁻¹)).insert
      (m none)).subset ?_
    rintro _ ⟨(_|g), rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨_, ⟨g,rfl⟩, rfl⟩
  · intro K _ _ j hj
    obtain ⟨u,hu⟩ := h K j hj
    refine ⟨u,fun E ho hE i ↦ ?_⟩
    obtain ⟨hc,hz⟩ := hu E ho hE
    unfold m
    rw [map_mul, map_mul, map_mul, map_inv_mat _ C hC]
    refine (hc.mul (InField.mul ?_ ?_)).mul hc.inv
    · intro a d
      change j (algebraMap _ _ _) ∈ E
      rw [j.commutes]
      apply ho
    · cases i with
      | none => exact hz
      | some _ => rw [Option.elim_some, map_one]; exact .one E
  · intro s hs
    obtain ⟨j,u,z,hc,hz,hf,hi⟩ := hv s hs
    have ht g : j.toRingHom.mapMatrix (t g) = (up x g).val := by
      refine Matrix.ext fun a d ↦ ?_
      exact (j.commutes _).trans (IsScalarTower.algebraMap_apply ℤ_[p] ..).symm
    refine ⟨j,fun i ↦ ?_⟩
    unfold m tag
    rw [map_mul, map_mul, map_mul, map_inv_mat _ C hC, hc, ← Matrix.coe_units_inv, ht]
    cases i with
    | none => rw [Option.elim_none, Option.elim_none, hf, hz]; rfl
    | some g => rw [Option.elim_some, Option.elim_some, hi _ g.prop, map_one, mul_one]; rfl

lemma regular (hx : Base x) (hl : ¬Light x) (hed : red x = ρ.loc q) :
    Def.GoodAt ρ q (InType x) := by
  have hr := hx.up_regular hl
  obtain ⟨P,hP⟩ := hr.exists_gauge
  refine cover_or_empty fun he ↦ ?_
  filter_upwards [largeCoeff_fd p, center_large (fun z : Quad × Quad ↦
    P (Matrix.single z.1.1 z.1.2 1) z.2.1 z.2.2)] with F hF ⟨c,hc⟩
  let S := Ambient F Quad
  let m : M₂ S := Matrix.of fun i j ↦ coords 0 (i,j)
  let t : M₂ S := Matrix.of fun a b ↦ ∑ i, ∑ j, m i j * algebraMap _ _ (c ((i,j),a,b))
  refine cover_regular hx hl he S (ambient_abs ..) (1 + m - t) (1+t) ?_ ?_
  · intro K _ _ j _
    refine ⟨fun z ↦ j (m z.1 z.2), fun E ho hu ↦ ?_⟩
    rw [map_sub, map_add, map_add, map_one]
    have ht : InField E (j.toRingHom.mapMatrix t) := by
      intro a b
      simp only [t, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sum, map_mul, j.commutes]
      exact sum_mem fun i _ ↦ sum_mem fun k _ ↦ mul_mem (hu (i,k)) (ho _)
    exact ⟨((InField.one E).add (fun a b ↦ hu (a,b))).sub ht, (InField.one E).add ht⟩
  · intro s hs
    obtain ⟨d,u,z,hd,hu,hz,h⟩ := gauge_chart hr hP hs.continuous
      (by rw [hs.reduce, up_red, hed]; rfl) hs.good
    obtain ⟨j,hj⟩ := eval_center (F := F) 0 (fun a : Quad ↦ d a.1 a.2) (by
      intro a
      rw [Pi.zero_apply, map_zero, map_zero]
      exact congrArg (fun y ↦ y a.1 a.2) hd)
    have j' a b : j (m a b) = d a b := hj (a,b)
    have jm : j.toRingHom.mapMatrix m = d := Matrix.ext j'
    have jt : j.toRingHom.mapMatrix t = P d := by
      rw [lin_eq_sum P d]
      refine Matrix.ext fun a b ↦ ?_
      have ja e : j (algebraMap (integers F) S e) = algebraMap _ _ e := j.commutes e
      simp only [t, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sum, map_mul, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, j', ja, hc]
    refine ⟨j,u,z,?_,?_,h⟩
    · rw [map_sub, map_add, map_one, jm, jt, hu]
    · rw [map_add, map_one, jt, hz]

end Atlas

end OAI.NumberTheory.Transcendence.Modularity.Seed
