module

public import OAI.NumberTheory.Transcendence.Modularity.CNL.PS
public import OAI.NumberTheory.Transcendence.Modularity.Galois.Coeff
import OAI.NumberTheory.Transcendence.Modularity.Compact

/-!
# Coefficient-ring valued points

For a compact Hausdorff Noetherian local ring, any ring map to
the integers in the algebraic closure of ℚp is automatically
local, continuous and valued in a finite extension.
As elsewhere, open `OAI.NumberTheory.Transcendence.Arith.Local` for instances.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CNL

open Filter Function Topology IsLocalRing
open Arith Arith.Local

variable {p : Nat.Primes}
section
variable {R M : Type*} [CommRing R] [IsLocalRing R]

lemma kBar_torsion (x : (kBar p)ˣ) : IsOfFinOrder x := by
  obtain ⟨F, hF, y, hy⟩ := ((largeCoeff_fd p).and (largeCoeff_mem_res x)).exists
  have hu : IsUnit y :=
    isUnit_iff_ne_zero.2 (fun h ↦ x.ne_zero (by rw [← hy, h, map_zero]))
  obtain ⟨n, hn, he⟩ := (isOfFinOrder_of_finite hu.unit).exists_pow_eq_one
  have : y ^ n = 1 := congrArg Units.val he
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Units.ext ?_⟩
  change x.val ^ n = 1
  rw [← hy, ← map_pow, this, map_one]

lemma isLocalHom_OBar [FunLike M R (OBar p)] [RingHomClass M R (OBar p)] (f : M) :
    IsLocalHom f :=
  isLocalHom_of_torsion f kBar_torsion

variable [IsNoetherianRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [T2Space R]

lemma continuous_of_nilpotent {S : Type*} [CommRing S] [TopologicalSpace S]
    [IsTopologicalRing S] [IsLinearTopology S S]
    [FunLike M R S] [RingHomClass M R S] (f : M)
    (h : ∀ x ∈ maximalIdeal R, IsTopologicallyNilpotent (f x)) :
    Continuous f := by
  apply continuous_of_tendsto_nhds_zero
  rw [((isAdic R).hasBasis_nhds_zero.tendsto_iff IsLinearTopology.hasBasis_ideal)]
  intro I hI
  have le : maximalIdeal R ≤ (I.comap f).radical := by
    intro x hx
    obtain ⟨n, hn⟩ := ((h x hx).eventually hI).exists
    exact Ideal.mem_radical_iff.mpr ⟨n, by rw [Ideal.mem_comap, map_pow]; exact hn⟩
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg le (IsNoetherian.noetherian _)
  exact ⟨n, trivial, hn⟩

variable [FunLike M R (OBar p)] [RingHomClass M R (OBar p)] (f : M)

theorem continuous_OBar : Continuous f := by
  have : IsLinearTopology (OBar p) (OBar p) := by
    obtain ⟨x, h0, h1⟩ := NormedField.exists_norm_lt_one (Qpbar p)
    let y : OBar p := ⟨x, h1.le⟩
    exact IsLinearTopology.mk_of_hasBasis _
      (isAdic_span (x := y) (norm_pos_iff.mp h0) h1).hasBasis_nhds_zero
  apply continuous_of_nilpotent
  intro x hx
  have : f x ∈ maximalIdeal (OBar p) := fun hu ↦ hx ((isLocalHom_OBar f).map_nonunit _ hu)
  exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one (mem_maximalIdeal_iff_norm.mp this)

theorem eventually_mem_range_OBar :
    ∀ᶠ (F : CoeffField p) in largeCoeff p, ∀ x, f x ∈ Set.range (algebraMap (integers F) (OBar p)) := by
  let g : R →+* Qpbar p := (algebraMap (OBar p) _).comp (RingHomClass.toRingHom f)
  let G : Rˣ →* Matrix Unit Unit (Qpbar p) :=
    ((Matrix.scalar Unit).comp g).toMonoidHom.comp (Units.coeHom _)
  have hG (x : Rˣ) : G x () () = g x :=
    Matrix.diagonal_apply_eq (fun _ ↦ g x) ()
  have hc : Continuous G := by
    refine continuous_matrix fun _ _ ↦ ?_
    simp_rw [hG]
    exact continuous_subtype_val.comp ((continuous_OBar f).comp Units.continuous_val)
  obtain ⟨F, hfd, h⟩ := finite_field_matrix G hc
  have hu (x) (hx : IsUnit x) : g x ∈ F := by
    simpa [hG] using h hx.unit () ()
  filter_upwards [largeCoeff_ge F] with K hK x
  rw [range_algebraMap_integers_iff]
  change g x ∈ K
  apply hK
  rcases isUnit_or_isUnit_one_sub_self x with hx|hx
  · exact hu _ hx
  · simpa using F.sub_mem (hu 1 isUnit_one) (hu _ hx)

end

variable {O : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O]
    [Algebra O (OBar p)]

/-- Factor a finite family through one compact coefficient algebra. -/
theorem factor_OBar {I : Type*} [Finite I] (S : I → CNL O)
    (f : ∀ i, S i →ₐ[O] OBar p) {J : Type*} [Finite J] (y : J → OBar p) :
    ∃ (T : CNL O) (g : T →ₐ[O] OBar p), Injective g ∧ (∀ j, y j ∈ Set.range g) ∧
      ∀ i, ∃ h : S i →ₐ[O] T, g.comp h = f i := by
  obtain ⟨F, hfd, ho, hy, hf⟩ := ((largeCoeff_fd p).and <|
    (eventually_mem_range_OBar (algebraMap O (OBar p))).and <|
    (eventually_all.mpr fun j ↦ largeCoeff_mem_int (y j)).and
      (eventually_all.mpr fun i ↦ eventually_mem_range_OBar (f i))).exists
  let inc := algebraMap (integers F) (OBar p)
  have hinj : Injective inc := fun _ _ h ↦ by
    have hh := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext hh)
  let e := RingEquiv.ofLeftInverse (leftInverse_invFun hinj)
  let base := e.symm.toRingHom.comp ((algebraMap O (OBar p)).codRestrict inc.range ho)
  let := base.toAlgebra
  let g : integers F →ₐ[O] OBar p :=
    ⟨inc, fun a ↦ congrArg Subtype.val (e.apply_symm_apply ⟨_, ho a⟩)⟩
  refine ⟨of O (integers F), g, hinj, hy, fun i ↦ ?_⟩
  let e := AlgEquiv.ofInjective g hinj
  exact ⟨e.symm.toAlgHom.comp ((f i).codRestrict _ (hf i)),
    AlgHom.ext fun x ↦ congrArg Subtype.val (e.apply_symm_apply _)⟩

open MvPowerSeries

theorem exists_evalPS_OBar {σ : Type*} [Finite σ] (R : CNL O)
    (f : R →ₐ[O] OBar p) (x : σ → OBar p) (hx : ∀ i, x i ∈ maximalIdeal (OBar p)) :
    ∃ g : MvPowerSeries σ R →ₐ[O] OBar p, (∀ a, g (C a) = f a) ∧ ∀ i, g (X i) = x i := by
  obtain ⟨T, g, -, hy, h⟩ := factor_OBar (fun _ : Unit ↦ R) (fun _ ↦ f) x
  choose y he using hy
  have hm (i) : y i ∈ maximalIdeal T :=
    fun hu ↦ hx i ((he i) ▸ hu.map g)
  obtain ⟨k, hk⟩ := h ()
  exact ⟨g.comp (evalPS k y hm),
    fun a ↦ by rw [AlgHom.comp_apply, evalPS_C, ← AlgHom.comp_apply, hk],
    fun i ↦ by rw [AlgHom.comp_apply, evalPS_X, he]⟩

end OAI.NumberTheory.Transcendence.Modularity.CNL
