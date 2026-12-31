module

public import OAI.NumberTheory.Langlands.WDRoots
public import OAI.NumberTheory.Langlands.TraceSpectra
public import OAI.NumberTheory.Langlands.FRep.TensorGenerated.Defs
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.Order
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic
import OAI.NumberTheory.Langlands.SameRoots

/-!
# A field containing every eigenvalue
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Mixed

open Extensions

open FRep

open WeilDegree

variable {k W : Type} [Field k] [Group W]
variable {ι : AlgClosure ℚ →+* k} {E D : IntermediateField ℚ (AlgClosure ℚ)}
variable {X Y : FRep k W}

def AllRoots (ι : AlgClosure ℚ →+* k) (E : IntermediateField ℚ (AlgClosure ℚ))
    (X : FRep k W) : Prop :=
  ∀ g, ∀ x ∈ X.roots g, ∃ y ∈ E, ι y = x

lemma AllRoots.mono (h : AllRoots ι E X) (e : E ≤ D) : AllRoots ι D X :=
  fun g x hx => let ⟨_, hy, hy'⟩ := h g x hx; ⟨_, e hy, hy'⟩

lemma AllRoots.comp (h : AllRoots ι E X) {G : Type} [Group G] (f : G →* W) :
    AllRoots ι E (X.comp f) :=
  fun g => h (f g)

variable [IsAlgClosed k]

lemma AllRoots.transfer (h : AllRoots ι E X) (t : X.TensorGenerated Y) : AllRoots ι E Y := by
  intro g
  induction t with
  | self => exact h g
  | one =>
    rw [roots_one]
    simpa using (show ∃ y ∈ E, ι y = 1 from ⟨1, E.one_mem, ι.map_one⟩)
  | prod _ _ a b =>
    rw [roots_prod]
    exact fun x hx => (Multiset.mem_add.mp hx).elim (a x) (b x)
  | tensor _ _ a b =>
    rw [roots_tensor]
    intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Multiset.mem_tensor.mp hx
    obtain ⟨u, huD, rfl⟩ := a u hu
    obtain ⟨v, hvD, rfl⟩ := b v hv
    exact ⟨_, E.mul_mem huD hvD, map_mul _ _ _⟩
  | dual _ a =>
    rw [roots_dual]
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨u, huD, rfl⟩ := a u hu
    exact ⟨_, E.inv_mem huD, map_inv₀ _ _⟩
  | sub _ e a =>
    exact fun x hx => a x (Multiset.mem_of_le (e.roots_le g) hx)

open IntermediateField

lemma allRoots_field [CharZero k] [TopologicalSpace W] [WeilDegree W]
    (ι : AlgClosure ℚ →+* k) (h : X.OpenKer)
    (ha : ∀ g, ∀ x ∈ X.roots g, IsAlgebraic ℚ x) :
    ∃ E : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ E ∧ AllRoots ι E X := by
  obtain ⟨n, hn, hp⟩ := h.roots_common_power
  let φ := frob W
  let S := ι ⁻¹' {x | x ∈ X.roots φ} ∪ {x | x ∈ Polynomial.nthRoots n 1}
  have : Finite S := ((Multiset.finite_toSet _).preimage ι.injective.injOn |>.union
    (Multiset.finite_toSet _)).to_subtype
  let D := adjoin ℚ S
  refine ⟨D, finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _), ?_⟩
  intro g x hx
  obtain ⟨x, rfl⟩ := (range_emb_iff ι x).mpr (ha g x hx)
  have he := hp g φ
  rw [deg_frob, one_mul] at he
  obtain ⟨y, hy, he'⟩ := Multiset.mem_map.mp (he ▸ Multiset.mem_map.mpr ⟨_, hx, rfl⟩)
  obtain ⟨y, rfl⟩ := (range_emb_iff ι y).mpr (ha φ y hy)
  let z := y ^ deg g
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hy
    exact X.zero_notMem_roots φ hy
  have hz : z ≠ 0 := zpow_ne_zero _ hy0
  have hzD : z ∈ D := zpow_mem (subset_adjoin ℚ S (.inl hy)) _
  have hz' : z ^ n = x ^ n := ι.injective (by
    rw [map_pow, map_pow, map_zpow₀, ← zpow_natCast, ← zpow_mul, he', zpow_natCast])
  refine ⟨x, ?_, rfl⟩
  rw [← div_mul_cancel₀ x hz]
  exact D.mul_mem (subset_adjoin ℚ S (.inr ((Polynomial.mem_nthRoots hn).mpr (by
    rw [div_pow, ← hz', div_self (pow_ne_zero _ hz)])))) hzD
