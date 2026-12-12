module

public import OAI.NumberTheory.Transcendence.Geo.Betti.PD
import OAI.NumberTheory.Transcendence.Geo.Betti.Units
public import Mathlib.LinearAlgebra.Trace

/-!
# A Lefschetz difference formula

We need to compare two holomorphic correspondences of compact
complex curves (not necessarily connected) with simple fixed points.
Compute by integrating the diagonal class. Work with hypotheses
cancelling the contributions in degrees 0 and 2, leaving the middle
contribution: the negative of a trace on H¹.

Also: pulling orientation back to finite support; computing the
degree of a map by testing on general points.
-/

@[expose] public section
noncomputable section

open Set Function Filter Topology

namespace OAI.NumberTheory.Transcendence.Modularity.JL.Lefschetz

open Analytic Betti

variable {X Y : Type}
  [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  {d : ℕ} {S : Set X}

/-! ## Orientation on finite support -/

omit [Plots X] in
lemma near_singleton [T1Space X] (h : S.Finite) {x} (hx : x ∈ S) :
    S =ᶠ[𝓝 x] ({x} : Set X) := by
  filter_upwards [h.sdiff.isClosed.isOpen_compl.mem_nhds
    (show x ∈ (S \ {x})ᶜ from fun a => a.2 rfl)] with y hy
  change (y ∈ S) = (y = x)
  exact propext ⟨fun z => by_contradiction fun ne => hy ⟨z, ne⟩,
    fun e => e.symm ▸ hx⟩

lemma finite_support (h : S.Finite) (regX : BettiRegular X) (dimX : PureDim X d) :
    PureSupport d S := by
  have := regX.t2
  have := h.to_subtype
  refine ⟨regX, .discrete, h.isClosed, fun x hx => ?_⟩
  obtain ⟨z, hz⟩ := PureNormal.singleton (dimX x) x rfl
  exact ⟨z, hz.congr_support (near_singleton h hx).symm⟩

lemma finite_theta [ThetaPurity] (regX : BettiRegular X) (dimX : PureDim X d)
    [Fintype S] :
    theta ℂ d S =
      ∑ y : S, subForget ℂ (compl_subset_compl.mpr
        (singleton_subset_iff.mpr y.property)) _ (theta ℂ d {y.val}) := by
  classical
  have := regX.t2
  have finite : S.Finite := Set.toFinite _
  have supp := finite_support finite regX dimX
  apply ThetaPurity.detected supp
  intro x hx
  let U := (S \ {x})ᶜ
  have hU : IsOpen U := finite.sdiff.isClosed.isOpen_compl
  let T := subVal U ⁻¹' S
  have suppT : PureSupport d T := supp.subtype hU
  have eq : subVal U ⁻¹' {x} = T :=
    Set.ext fun z => ⟨fun (e : z.val = x) => show z.val ∈ S from e.symm ▸ hx,
      fun hz => by_contradiction fun ne => z.property ⟨hz, ne⟩⟩
  refine ⟨U, hU, fun a => a.2 rfl, ?_⟩
  rw [map_sum, Finset.sum_eq_single_of_mem (⟨x, hx⟩:S) (Finset.mem_univ _)]
  · rw [subPull_subForget]
    have singleton := PureSupport.singleton regX (dimX x)
    exact (suppT.subPull_theta ℂ supp (supp.normal.transverse_subVal hU)).trans
      (suppT.subPull_theta ℂ singleton
        (singleton.normal.transverse eq
          fun z _ => .subtype_val (hU.mem_nhds z.2))).symm
  · intro y _ ne
    rw [subPull_subForget]
    let V := subVal U ⁻¹' {y.val}
    have singleton := PureSupport.singleton regX (dimX y.val)
    have suppV : PureSupport d V := singleton.subtype hU
    have hn (z) (hz : z ∈ V) : False := by
      have e : z.val = y.val := hz
      exact z.property ⟨e.symm ▸ y.property,
        fun q => ne (Subtype.ext (e.symm.trans q))⟩
    have vz : theta ℂ d V = 0 := ThetaPurity.detected suppV (fun z hz => (hn z hz).elim)
    have sub : Tᶜ ⊆ Vᶜ := fun z _ => hn z
    have tr := singleton.normal.transverse_subVal hU
    refine (subForget_subPull ℂ sub (subVal U) tr.compl _).symm.trans ?_
    rw [suppV.subPull_theta ℂ singleton tr, vz, map_zero]

section
variable [TracePurity] [CompactSpace X]

abbrev orient (d : ℕ) (S : Set X) := πH ℂ _ _ (theta ℂ d S)

lemma integrate_preimage (regX : BettiRegular X) (dimX : PureDim X d)
    (hS : S.Finite) {T : Set Y} (suppT : PureSupport d T) {f : C(X, Y)}
    (tr : Transverse d S T f) :
    compactTrace ℂ X d (pullH ℂ f _ (orient d T)) = Nat.card S := by
  let := hS.fintype
  rw [orient, ← πH_subPull f tr.compl,
    (finite_support hS regX dimX).subPull_theta ℂ suppT tr,
    finite_theta regX dimX, map_sum, map_sum]
  have hs (x : S) : MapsTo (ContinuousMap.id X) Sᶜ {x.val}ᶜ :=
    compl_subset_compl.mpr (singleton_subset_iff.mpr x.property)
  calc
    _ = ∑ _ : S, (1 : ℂ) := Finset.sum_congr rfl fun x _ => by
      change compactTrace ℂ X d
        (πH ℂ (subVal Sᶜ) _ (subPull ℂ (ContinuousMap.id X) (hs x) _ (theta ℂ d {x.val}))) = 1
      rw [πH_subPull, pullH_id, LinearMap.id_apply]
      exact compactTrace_theta ℂ regX dimX x.val
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, ← Nat.card_eq_fintype_card]

variable [CompactSpace Y]

lemma orient_joined (regY : BettiRegular Y) (dimY : PureDim Y d)
    {y z : Y} (h : Joined y z) : orient d {y} = orient d {z} := by
  have p := CompactPair.absolute regY dimY
  have e (x) : _ = orient d {x} := p.πH_point ℂ dimY x .id
  rw [← e y, ← e z, p.point_joined ℂ h]

lemma degree_by_fibers (regX : BettiRegular X) (dimX : PureDim X d)
    (regY : BettiRegular Y) (dimY : PureDim Y d)
    (f : C(X, Y)) (n : ℕ)
    (h : ∀ y, ∃ z, Joined y z ∧ (f ⁻¹' {z}).Finite ∧ Nat.card (f ⁻¹' {z}) = n ∧
      ∀ x ∈ f ⁻¹' {z}, HolIsoAt f x)
    (a : cohom ℂ Y (2 * d)) :
    compactTrace ℂ X d (pullH ℂ f _ a) = n * compactTrace ℂ Y d a := by
  have e : compactTrace ℂ X d ∘ₗ pullH ℂ f _ = (n : ℂ) • compactTrace ℂ Y d := by
    refine LinearMap.ext_on_range (span_theta ℂ regY dimY) fun y => ?_
    obtain ⟨z, hz, hf, card, iso⟩ := h y
    rw [LinearMap.smul_apply, compactTrace_theta ℂ regY dimY, smul_eq_mul, mul_one,
      LinearMap.comp_apply]
    have supp := PureSupport.singleton regY (dimY z)
    change compactTrace ℂ X d (pullH ℂ f _ (orient d {y})) = _
    rw [orient_joined regY dimY hz,
      integrate_preimage regX dimX hf supp (supp.normal.transverse rfl iso), card]
  exact DFunLike.congr_fun e a

end

/-! ## Simple crossings -/

/-- At each coincidence, the coordinate difference (in some common
chart on the target) gives local coordinates on the source. -/
def Cross (d : ℕ) (r p : C(X, Y)) : Prop :=
  ∀ x, r x = p x → ∃ c : Y → Cn d, HolIsoAt c (r x) ∧
    HolIsoAt (fun t => c (p t) - c (r t)) x

def points (r p : C(X, Y)) := {x | r x = p x}

variable {r p : C(X, Y)}

lemma Cross.isolates (h : Cross d r p) (x : X) (hx : r x = p x) :
    ({x} : Set X) =ᶠ[𝓝 x] points r p := by
  obtain ⟨c, _, hc⟩ := h x hx
  obtain ⟨s, hs, hinj⟩ := hc.holImmersionAt.injOn
  filter_upwards [hs] with t ht
  change (t = x) = (r t = p t)
  exact propext ⟨fun e => e.symm ▸ hx,
    fun e => hinj ht (mem_of_mem_nhds hs) (by simp [e, hx])⟩

lemma Cross.finite [CompactSpace X] [T2Space Y] (h : Cross d r p) :
    (points r p).Finite := by
  have ck : IsCompact (points r p) := (isClosed_eq r.continuous p.continuous).isCompact
  apply ck.finite
  exact isDiscrete_iff_nhdsWithin.mpr fun x hx => by
    rw [nhdsWithin_eq_iff_eventuallyEqSet.mpr (h.isolates x hx).symm,
      nhdsWithin_singleton]

lemma Cross.transverse (h : Cross d r p) :
    Transverse d (points r p) (diagonal Y) (r.prodMk p) := by
  refine ⟨rfl, fun x (hx : r x = p x) => ?_⟩
  obtain ⟨c, hc, iso⟩ := h x hx
  refine ⟨fun u => c u.2 - c u.1, ?_, (NormalCoord.singleton iso (by simp [hx])).congr_support
    (h.isolates x hx)⟩
  simpa [hx] using NormalCoord.diagonal hc

lemma Cross.count [CompactSpace X] [TracePurity] (h : Cross d r p)
    (regX : BettiRegular X) (dimX : PureDim X d)
    (regY : BettiRegular Y) (dimY : PureDim Y d) :
    compactTrace ℂ X d (pullH ℂ (r.prodMk p) _ (orient d (diagonal Y))) =
      Nat.card (points r p) := by
  have := regY.t2
  exact integrate_preimage regX dimX h.finite (.diagonal regY dimY) h.transverse

/-! ## Trace computation -/

open TensorProduct

lemma tensor_trace {M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (b : M →ₗ[ℂ] N →ₗ[ℂ] ℂ)
    (t : M ⊗[ℂ] N) (h : TensorProduct.IsInverse b t)
    (T : Module.End ℂ M) :
    TensorProduct.lift (b ∘ₗ T) t = LinearMap.trace ℂ M T := by
  have := h.finite_left
  obtain ⟨k, x, y, rfl⟩ := exists_sum_tmul_eq t
  have e : ∑ i, (b.flip (y i)).smulRight (T (x i)) = T := by
    refine LinearMap.ext fun z => ?_
    conv_rhs => rw [← h.left z]
    simp
  conv_rhs => rw [← e]
  simp [LinearMap.trace_smulRight]

-- Match the grading syntax used by PD.
local notation "two" => 2 * (↑(1:ℕ):ℤ)

lemma both : 1 + 1 = two := rfl

abbrev pairing :=
  (cupH both).compr₂ (compactTrace ℂ X 1)

/-- The comparison data to compute the difference between the two
fixed point counts (# points for (r, p) minus # points for (s, p)). -/
structure Compare (r s p : C(X, Y)) (T : Module.End ℂ (cohom ℂ Y 1)) : Prop where
  -- H⁰
  low : pullH ℂ r 0 = pullH ℂ s 0
  lift : ∀ a, ∃ b, pullH ℂ p 0 a = pullH ℂ r 0 b
  -- H²
  high : ∀ a, compactTrace ℂ X 1 (pullH ℂ r _ a) = compactTrace ℂ X 1 (pullH ℂ s _ a)
  -- H¹
  mid : ∀ a b,
    pairing (pullH ℂ r 1 a) (pullH ℂ p 1 b) -
      pairing (pullH ℂ s 1 a) (pullH ℂ p 1 b) =
    pairing (T a) b

variable {s : C(X, Y)} {T : Module.End ℂ (cohom ℂ Y 1)}
  (h : Compare r s p T)
include h

lemma Compare.other {i j : ℤ} (e : i+j = two) (hne : 1 ≠ i)
    (a : cohom ℂ Y i) (b : cohom ℂ Y j) :
    compactTrace ℂ X 1 (cupH e (pullH ℂ r i a) (pullH ℂ p j b)) =
      compactTrace ℂ X 1 (cupH e (pullH ℂ s i a) (pullH ℂ p j b)) := by
  rcases show i < 0 ∨ j < 0 ∨ i=0 ∨ j=0 by omega with neg | neg | rfl | rfl
  · have : Subsingleton (cohom ℂ Y i) := cohom_subsingleton_neg neg
    rw [Subsingleton.elim a 0]; simp
  · have : Subsingleton (cohom ℂ Y j) := cohom_subsingleton_neg neg
    rw [Subsingleton.elim b 0, map_zero, map_zero, map_zero, map_zero, map_zero]
  · rw [h.low]
  · obtain ⟨c, eq⟩ := h.lift b
    rw [eq, ←pullH_cupH, h.low, ←pullH_cupH, h.high]

lemma Compare.integrate (fy : MVFinite Y) (z : cohom ℂ (Y × Y) two) :
    compactTrace ℂ X 1 (pullH ℂ (r.prodMk p) _ z) -
      compactTrace ℂ X 1 (pullH ℂ (s.prodMk p) _ z) =
    TensorProduct.lift (pairing ∘ₗ T) ((fy.kunneth ℂ).component both z) := by
  induction z using (fy.kunneth ℂ).induction_on with
  | zero => simp only [map_zero, sub_self]
  | add _ _ ha hb => simp only [map_add]; rw [add_sub_add_comm, ha, hb]
  | cup i j e a b =>
    erw [prodMk_extCupH e a b, prodMk_extCupH e a b]
    by_cases eq : 1 = i
    · subst i; obtain rfl : j = 1 := by omega
      rw [Cx.Pairing.Kunneth.component_H, TensorProduct.lift.tmul]
      exact h.mid a b
    · rw [Cx.Pairing.Kunneth.component_H_ne _ both e eq, map_zero,
        h.other e eq, sub_self]

theorem Compare.count [Poincare] [CompactSpace X] [CompactSpace Y]
    (regX : BettiRegular X) (dimX : PureDim X 1)
    (regY : BettiRegular Y) (dimY : PureDim Y 1) (fy : MVFinite Y)
    (hr : Cross 1 r p) (hs : Cross 1 s p) :
    (Nat.card (points r p) : ℂ) - Nat.card (points s p) = -LinearMap.trace ℂ _ T := by
  rw [← hr.count regX dimX regY dimY, ← hs.count regX dimX regY dimY,
    h.integrate fy]
  have e := tensor_trace pairing _ (isInverse_compact ℂ regY dimY fy both) T
  rw [Cx.sign_one, neg_one_zsmul, map_neg] at e
  exact neg_eq_iff_eq_neg.mp e

end OAI.NumberTheory.Transcendence.Modularity.JL.Lefschetz
