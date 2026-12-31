module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Torus
public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Tiny
public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Moment
import OAI.NumberTheory.Langlands.LAG.Char

/-!
# Most eigenvalues near identity
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Degree

open LAG GM Filter Topology
variable {k : Type} [NormedField k] [IsUltrametricDist k] [CharZero k] [IsAlgClosed k]
  {G : Type} [Group G] [TopologicalSpace G] [Coord k G] [RegularGroup k G]
  [CompatibleTopology k G] {X : FRep k G}

theorem open_full {P : Type} [Group P] [TopologicalSpace P]
    {r : P →* G} (cr : Continuous r)
    (dense : ∀ {U}, IsOpen U → (1 : P) ∈ U → ZDense k (r '' U))
    (h : X.Algebraic) :
    ∃ V, IsOpen V ∧ V.Nonempty ∧ ∀ g ∈ V, Stable X (r g) ∧ Most X (r g) := by
  obtain ⟨U,sub,o,one⟩ := mem_nhds_iff.mp ((cr.tendsto (1 : P)).eventually (by
    rw [map_one]; exact eventually_stable h.continuous))
  let n (g : G) := Nat.card (values X g)
  obtain ⟨s,hs⟩ : ∃ s, Most X s := by
    have : Finite (Set.range n) := (Set.finite_Iic X.dim).subset
      (by rintro _ ⟨x,rfl⟩; exact card_values_le)
    obtain ⟨⟨_,x,rfl⟩,hx⟩ := Finite.exists_max (fun x : Set.range n => x.val)
    exact ⟨x,fun g => hx ⟨_,g,rfl⟩⟩
  let f (g) := (moments X (n s) g).det
  have reg : Regular k f := (regular_matrix_iff.mpr fun _ _ =>
    h.regular_char.comp (regular_id.pow _)).matrix_det
  refine ⟨U ∩ {g | f (r g) ≠ 0}, o.inter
    (isOpen_ne_fun (reg.continuous_scalar.comp cr) continuous_const), ?_, ?_⟩
  · by_contra ne
    have z : f s = 0 := zClosure_minimal (by
      rintro _ ⟨g,hg,rfl⟩
      exact not_not.mp fun u => ne ⟨g,hg,u⟩)
      (zClosed_eq reg regular_const) ((dense o one).mem_zClosure s)
    exact moments_full z
  · exact fun g hg => ⟨sub hg.1,fun x => (hs x).trans (le_values_of_moments hg.2)⟩
