module

public import OAI.NumberTheory.Langlands.Plaque.Geo
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoTransversal
import OAI.NumberTheory.Langlands.Plaque.Rectangles

/-!
# Rectangular approximation for contact

Over a fixed small plaque, choose a small enough window of relative offsets.
Then pairs (anchor label, second label given by the offset) are well approximated in
area by rectangles with unambiguous reading in a common frame. This version takes
disjoint rectangles *inside* the prescription, with compact masks, offsets in the
interior, and arbitrarily small loss. One can impose ping-pong conditions separately
(e.g. via `OK.uniform_reads`, intersecting with its window).
-/

open MeasureTheory Set Filter Topology MulOpposite
open scoped Pointwise

namespace OAI.NumberTheory.Langlands.Plaque.Geo

open Topology.Langlands

variable {J D H : Type} [Group J] [MulAction Jᵐᵒᵖ D]
  [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
  [TopologicalSpace J] [TopologicalSpace D]
variable [Group H] [TopologicalSpace H]
  {G : Geo J D H} {K : Subgroup J} (ok : G.OK)

variable [IsTopologicalGroup J] [T2Space J] [LocallyCompactSpace J]
  [SecondCountableTopology J] [BorelSpace J]
  [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] [BorelSpace D]
  [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [BorelSpace H]
  [Nonempty D]

set_option linter.unusedSectionVars false

lemma enlarge (hK : IsCO K) {a : G.Foot} (ha : a.Reads K) (ok : G.OK) :
    ∃ B : Jordan G.ν, (⟨a.base,B⟩ : G.Foot).Reads K ∧
      ∀ᶠ h in 𝓝 (1:H), ∀ x ∈ a.mask, x*h ∈ B := by
  obtain ⟨B,op,sub,r⟩ := ok.widen_reads hK ha
  obtain ⟨_,_,_,v,u,h,w⟩ := generalized_tube_lemma a.mask.isJordan.compact
    (isCompact_singleton (x := (1:H))) (op.preimage continuous_mul) (by
      rintro ⟨x,y⟩ ⟨hx,hy⟩
      obtain rfl := mem_singleton_iff.mp hy
      simpa using sub hx)
  refine ⟨B,r,?_⟩
  filter_upwards [v.mem_nhds (h rfl)] with y hy x hx
  exact w (a := (x,y)) ⟨u (subset_closure hx),hy⟩

lemma sub_tube (d : D) (K : Subgroup J) {A B : Jordan G.ν} (h : A ≤ B) :
    (⟨d,A⟩ : G.Foot).tube K ⊆ (⟨d,B⟩ : G.Foot).tube K :=
  image_mono (Set.prod_mono h Subset.rfl)

lemma sub_reads {d : D} {A B : Jordan G.ν} (h : A ≤ B)
    (r : (⟨d,B⟩ : G.Foot).Reads K) : (⟨d,A⟩ : G.Foot).Reads K :=
  InjOn.mono (Set.prod_mono (closure_mono h) Subset.rfl) r

lemma intersect_mask {d : D} {A A' B : Jordan G.ν} (h : A ≤ B) (h' : A' ≤ B)
    (r : (⟨d,B⟩ : G.Foot).Reads K) {x}
    (hx : x ∈ (⟨d,A⟩ : G.Foot).tube K) (hx' : x ∈ (⟨d,A'⟩ : G.Foot).tube K) :
    ∃ y ∈ A, y ∈ A' := by
  obtain ⟨_,⟨ha,hb⟩,rfl⟩ := hx
  obtain ⟨_,⟨ha',hb'⟩,e⟩ := hx'
  obtain rfl := r ⟨subset_closure (h' ha'),hb'⟩ ⟨subset_closure (h ha),hb⟩ e
  exact ⟨_,ha,ha'⟩

include ok

/-- Disjoint rectangles for a small mask of relative offsets from a fixed anchor plaque. -/
public theorem OK.contact (hK : IsCO K) {s} (hs : G.Small s) (fix : Plaques.Fixed K s) :
    ∃ U ∈ 𝓝 (1:H), ∀ Ω : Jordan G.ν, (Ω : Set H) ⊆ U → ∀ ε : ℝ, 0 < ε →
    ∃ N, ∃ a b : Fin N → G.Foot,
      (∀ i, (a i).base = (b i).base ∧ (a i).Reads K ∧ (b i).Reads K ∧
        IsCompact ((a i).mask : Set H) ∧ IsCompact ((b i).mask : Set H) ∧
        ((a i).mask : Set H)⁻¹ * ((b i).mask : Set H) ⊆ interior (Ω : Set H) ∧
        (a i).tube K ⊆ s) ∧
      Pairwise (fun i j => Disjoint ((a i).tube K ×ˢ (b i).tube K)
                                      ((a j).tube K ×ˢ (b j).tube K)) ∧
      G.μ.real s / G.vol.real K * G.ν.real Ω ≤ ∑ i, (a i).area * (b i).area + ε := by
  let := ok.haar.haar
  obtain ⟨m,w,read,-,dj,eq,mass⟩ := ok.finite_tubes hK hs fix _ (fun _ => univ_mem)
  choose B r ev using fun i => enlarge hK (read i) ok
  refine ⟨_,eventually_all.mpr ev, ?_⟩
  intro Ω hΩ ε he
  obtain ⟨δ,hd,sm⟩ := (to_countable (univ : Set (Fin m))).exists_pos_forall_sum_le he
  have sub i : ((w i).mask : Set H) * (Ω : Set H) ⊆ B i := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact hΩ hy i x hx
  choose M R p d le using fun i => Rectangles.shear_inner _ _ _ (sub i) (δ i) (hd i)
  let T := (i : Fin m) × Fin (M i)
  let a : T → G.Foot := fun z => ⟨(w z.1).base,(R z.1 z.2).1⟩
  let b : T → G.Foot := fun z => ⟨(w z.1).base,(R z.1 z.2).2⟩
  have h (z : T) : (a z).tube K ⊆ (w z.1).tube K :=
    sub_tube _ _ (p _ _).1
  have pair : Pairwise (fun z z' => Disjoint ((a z).tube K ×ˢ (b z).tube K)
      ((a z').tube K ×ˢ (b z').tube K)) := by
    rintro ⟨i,k⟩ ⟨j,k'⟩ n
    refine disjoint_left.mpr ?_
    rintro ⟨x,y⟩ ⟨hx,hy⟩ ⟨hx',hy'⟩
    by_cases e : i = j
    · subst j
      obtain ⟨u,hu,hu'⟩ := intersect_mask (p i k).1 (p i k').1 (read i) hx hx'
      obtain ⟨v,hv,hv'⟩ := intersect_mask (p i k).2.1 (p i k').2.1 (r i) hy hy'
      have neq : k ≠ k' := by rintro rfl; exact n rfl
      exact disjoint_left.mp (d i neq) (show (u,v) ∈ Rectangles.box (R i k) from ⟨hu,hv⟩) ⟨hu',hv'⟩
    · exact disjoint_left.mp (dj e) (h ⟨i,k⟩ hx) (h ⟨j,k'⟩ hx')
  let e := (Fintype.equivFin T).symm
  refine ⟨_,fun i => a (e i),fun i => b (e i), ?_, fun _ _ n => pair (e.injective.ne n), ?_⟩
  · intro i
    obtain ⟨ha,hb,ca,cb,sub⟩ := p (e i).1 (e i).2
    exact ⟨rfl,sub_reads ha (read _), sub_reads hb (r _), ca,cb,sub,
      (h _).trans ((subset_iUnion _ (e i).1).trans eq.subset)⟩
  · rw [e.sum_comp (fun z => (a z).area * (b z).area), ← mass, Finset.sum_mul,
      Fintype.sum_sigma]
    have k := Finset.sum_le_sum (s := Finset.univ) (fun i _ => le i)
    rw [Finset.sum_add_distrib] at k
    exact k.trans (add_le_add le_rfl (sm _ (subset_univ _)))

end OAI.NumberTheory.Langlands.Plaque.Geo
