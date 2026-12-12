module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Degrees
public import OAI.NumberTheory.Transcendence.Geo.Betti.FinitePt
public import Mathlib.LinearAlgebra.FreeModule.PID
import OAI.NumberTheory.Transcendence.Shared.Rank
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Surface lattices

Structure, primitive ranks and bases. We use finite generation and flat
base change for Betti cohomology, so our convention in real cohomology
is precisely integral mod torsion and ranks can be computed over ℝ.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Module Function
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface
open Betti

variable [Cell.HBFinite]

namespace lattice
variable (X : SchFT ℂ)

lemma finite (P : Submodule ℤ (H2 X)) (h : P ≤ lattice X) :
    Module.Finite ℤ P := by
  have := finite_pt ℤ X idC 2
  have : Module.Finite ℤ (lattice X) :=
    Module.Finite.of_surjective (extendH ℤ ℝ (X.pt idC) 2).rangeRestrict
      (fun ⟨y, x, e⟩ => ⟨x, Subtype.ext e⟩)
  exact Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

lemma basis (P : Submodule ℤ (H2 X)) (h : P ≤ lattice X) {k} (hk : finrank ℤ P = k) :
    Nonempty (Basis (Fin k) ℤ P) := by
  have := finite X P h
  subst k
  have : IsTorsionFree ℤ (H2 X) := IsTorsionFree.trans ℝ
  exact ⟨finBasis ℤ P⟩

lemma span : Submodule.span ℝ (lattice X : Set (H2 X)) = ⊤ := by
  have h := isBaseChange_extendH_pt ℤ ℝ X idC 2
  rw [eq_top_iff]
  rintro y -
  obtain ⟨z,rfl⟩ := h.equiv.surjective y
  induction z with
  | add _ _ i j => rw [map_add]; exact Submodule.add_mem _ i j
  | tmul _ _ =>
    rw [h.equiv_tmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)

lemma independent_init {ι : Type} {x : ι → cohom ℤ (X.pt idC) 2} (h : LinearIndependent ℤ x) :
    LinearIndependent ℝ (extendH ℤ ℝ _ 2 ∘ x) := by
  have b := isBaseChange_extendH_pt ℤ ℝ X idC 2
  have hb :=
    (Module.Flat.linearIndependent_one_tmul (S := ℝ) h).map' b.equiv.toLinearMap
      (LinearMap.ker_eq_bot.mpr b.equiv.injective)
  convert hb using 1
  funext i
  exact ((b.equiv_tmul 1 (x i)).trans (one_smul ℝ _)).symm

lemma independent {ι : Type} {y : ι → H2 X} (hy : ∀ i, y i ∈ lattice X)
    (hi : LinearIndependent ℤ y) : LinearIndependent ℝ y := by
  choose x hx using hy
  have e : extendH ℤ ℝ _ 2 ∘ x = y := funext hx
  subst y
  exact independent_init _ (LinearIndependent.of_comp _ hi)

lemma kernel (x : cohom ℤ (X.pt idC) 2) :
    extendH ℤ ℝ _ 2 x = 0 ↔ ∃ m : ℤ, m ≠ 0 ∧ m • x = 0 := by
  constructor
  · intro hx
    by_contra! h
    have hi : LinearIndependent ℤ (fun _ : Unit ↦ x) := by
      rw [Fintype.linearIndependent_iff]
      intro f hf i
      simpa using not_imp_comm.mp (h (f i)) (by simpa using hf)
    exact (independent_init _ hi).ne_zero () hx
  · rintro ⟨m,hm,h⟩
    have h' := congrArg (extendH ℤ ℝ _ 2) h
    rw [map_smul, map_zero, ← Int.cast_smul_eq_zsmul ℝ] at h'
    exact (smul_eq_zero.mp h').resolve_left (by exact_mod_cast hm)

variable {X} {P : Submodule ℤ (H2 X)} {ι : Type}

omit [Cell.HBFinite] in
lemma basis_span_Z (b : Basis ι ℤ P) :
    Submodule.span ℤ (Set.range (P.subtype ∘ b)) = P := by
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq,
    Submodule.map_top, Submodule.range_subtype]

omit [Cell.HBFinite] in
lemma basis_span (b : Basis ι ℤ P) :
    Submodule.span ℝ (Set.range (P.subtype ∘ b)) =
      Submodule.span ℝ (P : Set (H2 X)) := by
  nth_rw 1 [← Submodule.span_span_of_tower ℤ]
  rw [basis_span_Z]

lemma basis_indep (h : P ≤ lattice X) (b : Basis ι ℤ P) :
    LinearIndependent ℝ (P.subtype ∘ b) :=
  independent X (fun i ↦ h (b i).prop) (b.linearIndependent.map' _ (Submodule.ker_subtype _))

lemma finrank (h : P ≤ lattice X) :
    Module.finrank ℝ (Submodule.span ℝ (P : Set (H2 X))) = Module.finrank ℤ P := by
  obtain ⟨b⟩ := basis X P h rfl
  rw [← basis_span b, finrank_span_eq_card (basis_indep h b), Fintype.card_fin]

end lattice

namespace Deg
variable (n : Deg) (s : n.Space)

/-- Primitive Néron–Severi lattice. -/
def ns0 : Submodule ℤ (H2 (n.X s)) :=
  NS _ ⊓ (LinearMap.ker (n.wt s)).restrictScalars ℤ

namespace GeoFacts
variable {n s} (G : n.GeoFacts s)
include G

omit [Cell.HBFinite] in
lemma ns0_mem {x} :
    x ∈ n.ns0 s ↔ x ∈ n.primitive s ∧ x ∈ hdg _ := by
  change (x ∈ NS _ ∧ n.wt s x = 0) ↔ _
  rw [G.mem_NS, and_right_comm]
  rfl

omit [Cell.HBFinite] in
lemma ns_lattice : NS (n.X s) ≤ lattice _ := fun _ h ↦ (G.mem_NS.mp h).1

omit [Cell.HBFinite] in
lemma ns0_lattice : n.ns0 s ≤ lattice _ := le_trans inf_le_left G.ns_lattice

omit [Cell.HBFinite] in
lemma scale_ns0 {x} (h : x ∈ NS (n.X s)) :
    (n.d : ℝ) • n.prim s x ∈ n.ns0 s :=
  G.ns0_mem.mpr ⟨G.scale_primitive (G.ns_lattice h),
    (hdg _).smul_mem _ (G.prim_hdg.mpr (G.mem_NS.mp h).2)⟩

omit [Cell.HBFinite] G in
private lemma primitive_span_aux (P Q : Submodule ℤ (H2 (n.X s))) (h : Q ≤ P)
    (w : ∀ x ∈ Q, n.wt s x = 0)
    (f : ∀ x ∈ P, (n.d : ℝ) • n.prim s x ∈ Q) :
    Submodule.span ℝ (Q : Set (H2 (n.X s))) =
      Submodule.span ℝ (P : Set (H2 (n.X s))) ⊓ LinearMap.ker (n.wt s) := by
  refine le_antisymm (le_inf (Submodule.span_mono h) (Submodule.span_le.mpr w)) ?_
  have hi : Submodule.span ℝ (P : Set (H2 (n.X s))) ≤
      (Submodule.span ℝ (Q : Set (H2 (n.X s)))).comap (n.prim s) :=
    Submodule.span_le.mpr fun x hx ↦ show n.prim s x ∈ Submodule.span ℝ _ from
      (Submodule.smul_mem_iff _ n.d_pos.ne').mp (Submodule.subset_span (f _ hx))
  rintro x ⟨hx,hx'⟩
  rw [← n.prim_fixed s hx']
  exact hi hx

private lemma rank_aux (P : Submodule ℝ (H2 (n.X s))) (Q : Submodule ℤ (H2 (n.X s)))
    (hp : n.hyperplane s ∈ P) (hq : Q ≤ lattice _)
    (eq : Submodule.span ℝ (Q : Set (H2 (n.X s))) = P ⊓ LinearMap.ker (n.wt s)) :
    finrank ℝ P = 1 + finrank ℤ Q := by
  have : Module.Finite ℝ (H2 (n.X s)) := finite_pt ℝ (n.X s) _ 2
  have hm : P.map (n.wt s) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    refine ⟨_,P.smul_mem (x / n.d) hp,?_⟩
    rw [map_smul, G.square, smul_eq_mul, div_mul_cancel₀ _ n.d_pos.ne']
  rw [← LinearMap.finrank_map_add_finrank_inf_ker (n.wt s) P, hm,
    finrank_top, finrank_self, ← eq, lattice.finrank hq]

lemma picard_eq : picard (n.X s) = 1 + finrank ℤ (n.ns0 s) := by
  rw [picard, ← lattice.finrank G.ns_lattice]
  exact G.rank_aux _ _ (Submodule.subset_span G.hyper_NS) G.ns0_lattice
    (primitive_span_aux _ _ inf_le_left (fun _ hx ↦ hx.2) fun _ ↦ G.scale_ns0)

lemma primitive_span :
    Submodule.span ℝ ((n.primitive s) : Set (H2 (n.X s))) = LinearMap.ker (n.wt s) := by
  rw [primitive_span_aux (lattice _) (n.primitive s) inf_le_left (fun _ hx ↦ hx.2)
    (fun _ ↦ G.scale_primitive), lattice.span, top_inf_eq]

lemma primitive_rank [Geometry] (v : Variation) : finrank ℤ (n.primitive s) = n.b := by
  have h := G.rank_aux ⊤ (n.primitive s) trivial inf_le_left
    (by rw [top_inf_eq, G.primitive_span])
  rw [finrank_top, n.rank_H v G.good] at h
  omega

end GeoFacts

/-- Primitive integral coordinates. -/
structure Frame where
  f : n.V →ₗ[ℝ] H2 (n.X s)
  inj : Injective f
  range : LinearMap.range f = LinearMap.ker (n.wt s)
  primitive (x) : f x ∈ n.primitive s ↔ ∃ z : Fin n.b → ℤ, (fun i ↦ (z i : ℝ)) = x

lemma GeoFacts.frame {n : Deg} {s} [Geometry] (G : n.GeoFacts s) (v : Variation) :
    Nonempty (n.Frame s) := by
  obtain ⟨b⟩ := lattice.basis _ (n.primitive s) inf_le_left (G.primitive_rank v)
  let a := (n.primitive s).subtype ∘ b
  let f := Fintype.linearCombination ℝ a
  have hi : Injective f := (lattice.basis_indep inf_le_left b).fintypeLinearCombination_injective
  refine ⟨⟨f,hi,?_,?_⟩⟩
  · rw [Fintype.range_linearCombination, lattice.basis_span, G.primitive_span]
  · have e (z : Fin n.b → ℤ) :
        f (fun i ↦ z i) = Fintype.linearCombination ℤ a z := by
      simp [f, Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul]
    have hr : LinearMap.range (Fintype.linearCombination ℤ a) = n.primitive s := by
      rw [Fintype.range_linearCombination, lattice.basis_span_Z]
    intro x
    rw [← hr]
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨z,hi ((e z).trans hz)⟩
    · rintro ⟨z,rfl⟩
      exact ⟨z,(e z).symm⟩

namespace Frame
variable {n s} (F : n.Frame s)
omit [Cell.HBFinite]

lemma wt (x) : n.wt s (F.f x) = 0 :=
  (F.range.le (LinearMap.mem_range_self F.f x))

lemma preimage {y} (hy : n.wt s y = 0) : ∃ x, F.f x = y :=
  F.range.ge hy

def move [Geometry] {t} (T : n.inter.Move s t) : n.Frame t where
  f := T.e.toLinearMap.comp F.f
  inj := T.e.injective.comp F.inj
  range := by
    ext y
    obtain ⟨y,rfl⟩ := T.e.surjective y
    rw [LinearMap.mem_ker, T.wt]
    have : (∃ x, F.f x = y) ↔ _ := ⟨fun h ↦ F.range.le h, fun h ↦ F.range.ge h⟩
    change (∃ x, T.e (F.f x) = T.e y) ↔ _
    simp only [EmbeddingLike.apply_eq_iff_eq]
    exact this
  primitive x := (T.primitive _).trans (F.primitive x)

end Frame
end Deg
end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface
