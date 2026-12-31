module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Topology.Compactification.StoneCech

/-!
# Sky of sites

Given a bundle of discrete sets `S` over an ultrafilter `U`, take the **sky**: all
ultrafilters on the total space projecting to `U`. Clopens include all observations
of internal regions (i.e. arbitrary subsets of the total space), respecting finite
Boolean logic, with emptiness exactly when the fibres are empty a.e.

Allows speaking about open supports covered by basic pieces (automatically using
finite unions on each clopen) and working with offers locally on this compact space.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.UFrame
open Topology Set Filter

variable {I : Type*} {S R : I → Type*}

/-- Ultrafilters on the total space projecting to `U`. -/
def Sky (U : UFrame I) (S : I → Type*) :=
  {x : Ultrafilter (Σ i, S i) // x.map Sigma.fst = U.ultra}

namespace Sky

variable {U : UFrame I}

instance : TopologicalSpace (U.Sky S) := by unfold Sky; infer_instance

def ultra (x : U.Sky S) := x.1

abbrev f (x : U.Sky S) : Filter (Σ i, S i) := x.ultra

lemma map_fst (x : U.Sky S) : x.f.map Sigma.fst = U.f :=
  congrArg (fun y : Ultrafilter I => (y : Filter I)) x.2

lemma tendsto (x : U.Sky S) : Tendsto Sigma.fst x.f U.f := x.map_fst.le

lemma inducing_ultra : IsInducing (ultra (U := U) (S := S)) := ⟨rfl⟩

lemma continuous_ultra : Continuous (ultra (U := U) (S := S)) :=
  inducing_ultra.continuous

instance : T2Space (U.Sky S) := by
  exact inferInstanceAs (T2Space {x : Ultrafilter (Σ i, S i) // x.map Sigma.fst = U.ultra})

lemma continuous_mapUltrafilter {X Y : Type*} (g : X → Y) :
    Continuous (fun x : Ultrafilter X => x.map g) := by
  rw [ultrafilterBasis_is_basis.continuous_iff]
  rintro _ ⟨t,rfl⟩
  exact ultrafilter_isOpen_basic (g ⁻¹' t)

instance : CompactSpace (U.Sky S) :=
  isCompact_iff_compactSpace.mp (isClosed_eq (continuous_mapUltrafilter Sigma.fst) (continuous_const (y := U.ultra))).isCompact

/-- Limit of a compact-valued reading. -/
noncomputable def read {X : Type*} [TopologicalSpace X]
    (x : U.Sky S) (r : (Σ i, S i) → X) := Ultrafilter.extend r x.ultra

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]

lemma tendsto_read (x : U.Sky S) (r : (Σ i, S i) → X) :
    Tendsto r x.f (𝓝 (x.read r)) :=
  ultrafilter_extend_eq_iff.mp rfl

lemma continuous_read (r : (Σ i, S i) → X) :
    Continuous (fun x : U.Sky S => x.read r) :=
  (continuous_ultrafilter_extend r).comp continuous_ultra

end Sky

variable (U : UFrame I)

/-- Observe an internal region. -/
def sees (s : Set (Σ i, S i)) : Set (U.Sky S) := {x | s ∈ x.f}

lemma isClopen_sees (s : Set (Σ i, S i)) : IsClopen (U.sees s) :=
  ⟨(ultrafilter_isClosed_basic s).preimage Sky.continuous_ultra,
   (ultrafilter_isOpen_basic s).preimage Sky.continuous_ultra⟩

variable {s t : Set (Σ i, S i)}

lemma sees_basis {x : U.Sky S} {a : Set (U.Sky S)} (ha : a ∈ 𝓝 x) :
    ∃ s, x ∈ U.sees s ∧ U.sees s ⊆ a := by
  obtain ⟨_,⟨_,⟨s,rfl⟩,rfl⟩,h⟩ :=
    (ultrafilterBasis_is_basis.induced Sky.ultra).mem_nhds_iff.mp ha
  exact ⟨s,h⟩

@[simp] lemma sees_empty : U.sees (∅ : Set (Σ i, S i)) = ∅ := by ext; simp [sees]
@[simp] lemma sees_univ : U.sees (univ : Set (Σ i, S i)) = univ := by ext; simp [sees]
@[simp] lemma sees_compl : U.sees sᶜ = (U.sees s)ᶜ := by ext; exact Ultrafilter.compl_mem_iff_notMem
@[simp] lemma sees_union : U.sees (s ∪ t) = U.sees s ∪ U.sees t := by ext; exact Ultrafilter.union_mem_iff
@[simp] lemma sees_inter : U.sees (s ∩ t) = U.sees s ∩ U.sees t := by ext; exact inter_mem_iff

/-- `sees` preserves and reflects validity. -/
lemma sees_univ_iff :
    U.sees s = univ ↔ ∀ᶠ i in U.f, ∀ a, (⟨i,a⟩ : Σ i, S i) ∈ s := by
  constructor
  · intro h
    by_contra hc
    let F := Filter.comap Sigma.fst U.f ⊓ 𝓟 sᶜ
    have : F.NeBot := by
      apply inf_principal_neBot_iff.mpr
      rintro p ⟨t,ht,htp⟩
      by_contra hn
      exact hc (mem_of_superset ht fun i hi a =>
        by_contra fun ha => hn ⟨_,htp hi,ha⟩)

    let x : U.Sky S := ⟨Ultrafilter.of F, by
      apply Ultrafilter.coe_inj.mp
      apply U.ultra.unique
      exact map_le_iff_le_comap.mpr ((Ultrafilter.of_le F).trans inf_le_left)⟩
    have hx : x ∈ U.sees sᶜ :=
      le_principal_iff.mp ((Ultrafilter.of_le F).trans inf_le_right)
    rwa [sees_compl, h, compl_univ] at hx
  · intro h
    exact eq_univ_of_forall fun x => mem_of_superset (x.tendsto h) (fun y hy => hy y.2)

lemma sees_subset_iff :
    U.sees s ⊆ U.sees t ↔ ∀ᶠ i in U.f, ∀ a, (⟨i,a⟩ : Σ i, S i) ∈ s → ⟨i,a⟩ ∈ t := by
  simpa [eq_univ_iff_forall, ← Classical.not_imp, subset_def, ← imp_iff_not_or] using (U.sees_univ_iff (s := sᶜ ∪ t))

lemma sees_mono (h : s ⊆ t) : U.sees s ⊆ U.sees t :=
  (U.sees_subset_iff).mpr (.of_forall fun _ _ ha => h ha)

lemma compact_induction {K : Set (U.Sky S)} (k : IsCompact K)
    (p : Set (Σ i, S i) → Prop)
    (empty : p ∅)
    (union : ∀ ⦃s t⦄, p s → p t → p (s ∪ t))
    (locality : ∀ x ∈ K, ∃ s, x ∈ U.sees s ∧ p s) :
    ∃ s, K ⊆ U.sees s ∧ p s := by
  apply k.induction_on (p := fun K => ∃ s, K ⊆ U.sees s ∧ p s)
  · exact ⟨_, empty_subset _, empty⟩
  · rintro _ _ h ⟨s,g,e⟩
    exact ⟨_,h.trans g,e⟩
  · rintro _ _ ⟨s,h,e⟩ ⟨t,g,d⟩
    exact ⟨_, by rw [sees_union]; exact union_subset_union h g, union e d⟩
  · intro x hx
    obtain ⟨s,g,e⟩ := locality x hx
    exact ⟨_, mem_nhdsWithin_of_mem_nhds ((U.isClopen_sees s).isOpen.mem_nhds g), _, subset_rfl,e⟩

lemma exists_sees_eq {K : Set (U.Sky S)} (k : IsClopen K) :
    ∃ s, U.sees s = K := by
  obtain ⟨s,h,e⟩ := U.compact_induction k.isClosed.isCompact (fun s => U.sees s ⊆ K)
    (by simp) (by simp; exact fun _ _ h g => ⟨h,g⟩)
    (fun _ x => U.sees_basis (k.isOpen.mem_nhds x))
  exact ⟨_,e.antisymm h⟩
end OAI.NumberTheory.Langlands.UFrame
