module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portrait
import Mathlib.MeasureTheory.Measure.Real
import OAI.NumberTheory.Langlands.LatticeModifications.GhostLine.Screen
import Mathlib.Algebra.Group.Action.Sum

/-!
# An auxiliary setting for bare markings

To absorb labels into a Chamber problem (`charge:compact`) without an invariant
probability assumption, extend by probability ghosts. Small plaques needn't see
ghosts at all. For example take labels to be the regular action: then a bounded marked
cycle itself can be represented, with no other translates in the family at label 1.

Options/data: arbitrary right set D and arbitrary notion of boundedness of label sets,
no closure/geometry needed except ideal axioms. Include **all** label tests smooth
(invariant under some identity neighborhood), and all smooth bounded tests as small.
The setting supports independent coloring (Portrait) whenever D has no pitch-zero loops.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.GhostLine

open Topology.Langlands

open MeasureTheory Function Set Filter TopologicalSpace MulOpposite _root_.Topology
open scoped Pointwise
open Wall

@[expose] public section

variable (G : Type) [Group G]

/-- Auxiliary invariant notion of boundedness. -/
structure Scope (D : Type) [MulAction Gᵐᵒᵖ D] where
  ok : Set D → Prop
  empty : ok ∅
  union : ∀ {s t}, ok s → ok t → ok (s ∪ t)
  mono : ∀ {s t}, s ⊆ t → ok t → ok s
  pull : ∀ {s}, ok s → ∀ g : G, ok ((op g • ·) ⁻¹' s)

def Smooth [TopologicalSpace G] {D : Type} [MulAction Gᵐᵒᵖ D] (s : Set D) : Prop :=
  ∀ᶠ g : G in 𝓝 1, (op g • ·) ⁻¹' s = s

/-- Extension of bare labels by ghost labels. -/
structure Wing (R : Roster) {D : Type} [MulAction R.JAllᵐᵒᵖ D]
    (b : Scope R.JAll D) where
  A : Setting R
  put : D → A.D
  inj : Injective put
  act : ∀ (g : R.JAll) x, put (op g • x) = op g • put x
  large : ∀ s, Smooth R.JAll s → put '' s ∈ A.plaques.large
  small_iff : ∀ s, s ∈ A.plaques.small ↔
    s ∈ A.plaques.large ∧ b.ok (put ⁻¹' s) ∧ s ⊆ range put
  null : A.plaques.μ (range put) = 0
  portrait : (∀ x : D, ∀ g : R.JAll, (∀ i, R.pitch (g i) = 0) →
      op g • x = x → g = 1) → A.Portrait

lemma Wing.small {R : Roster} {D : Type} [MulAction R.JAllᵐᵒᵖ D] {b : Scope R.JAll D}
    (w : Wing R b) {s} (h : Smooth R.JAll s) (hb : b.ok s) :
    w.put '' s ∈ w.A.plaques.small :=
  (w.small_iff _).mpr ⟨w.large _ h, by rwa [preimage_image_eq _ w.inj], image_subset_range ..⟩

end

section

variable {G : Type} [Group G]

/-- Map to ghosts, requiring equivariance only for the pitch-zero subgroup. -/
lemma compress {D X : Type} [MulAction Gᵐᵒᵖ D] [MulAction Gᵐᵒᵖ X]
    (y : X) (H : Subgroup G)
    (free : ∀ x : D, ∀ g ∈ H, op g • x = x → g = 1) :
    ∃ f : D ⊕ X → X, (∀ x, f (.inr x) = x) ∧
      ∀ g ∈ H, ∀ x, f (op g • x) = op g • f x := by
  let orbit (x : D) := {d | ∃ g ∈ H, op g • d = x}
  let get (s : Set D) (h : s.Nonempty) := h.choose
  have ne x : (orbit x).Nonempty := ⟨x, 1, H.one_mem, by simp⟩
  let root x := get (orbit x) (ne x)
  have sub g (hg : g ∈ H) x : orbit x ⊆ orbit (op g • x) := by
    rintro d ⟨k, hk, rfl⟩
    exact ⟨_, H.mul_mem hk hg, by rw [op_mul, mul_smul]⟩
  have same g (hg : g ∈ H) x : root (op g • x) = root x := by
    have e : orbit x = orbit (op g • x) := Subset.antisymm (sub _ hg x)
      (by simpa using sub _ (H.inv_mem hg) (op g • x))
    unfold root
    congr 1
    exact e.symm
  have ex x : ∃ g ∈ H, op g • root x = x := (ne x).choose_spec
  choose r m path using ex
  refine ⟨Sum.elim (fun x => op (r x) • y) id, fun _ => rfl, fun g hg x => ?_⟩
  cases x with
  | inr => rfl
  | inl x =>
    change op (r (op g • x)) • y = op g • (op (r x) • y)
    have e : r x * g = r (op g • x) := by
      apply mul_inv_eq_one.mp
      apply free (root x) _ (H.mul_mem (H.mul_mem (m x) hg) (H.inv_mem (m _)))
      rw [op_mul, mul_smul, op_mul, mul_smul, path]
      simpa [same g hg] using congrArg (op (r (op g • x))⁻¹ • ·) (path (op g • x)).symm
    rw [← e, op_mul, mul_smul]

variable [TopologicalSpace G]
variable (p : Screen G) (D : Type) [MulAction Gᵐᵒᵖ D]

def big : Set (Set (D ⊕ p.X)) :=
  {s | Smooth G s ∧ MeasurableSet (Sum.inr ⁻¹' s)}

lemma alg : IsSetAlgebra (big p D) where
  empty_mem := ⟨Eventually.of_forall fun _ => rfl, .empty⟩
  compl_mem _s h := by
    refine ⟨?_, h.2.compl⟩
    filter_upwards [h.1] with g hg using by rw [preimage_compl, hg]
  union_mem _s _t h k := by
    refine ⟨?_, h.2.union k.2⟩
    filter_upwards [h.1, k.1] with g hg kg using by rw [preimage_union, hg, kg]

lemma im {s : Set D} (h : Smooth G s) : Sum.inl '' s ∈ big p D := by
  have e (x : D) : (Sum.inl x : D ⊕ p.X) ∈ Sum.inl '' s ↔ x ∈ s :=
    Sum.inl_injective.mem_set_image
  have n (y : p.X) : Sum.inr y ∉ Sum.inl '' s := by simp
  refine ⟨?_, ?_⟩
  · filter_upwards [h] with g hg
    ext (x | y)
    · simpa [e] using Set.ext_iff.mp hg x
    · simp [n]
  · convert MeasurableSet.empty
    exact eq_empty_iff_forall_notMem.mpr n

variable {D} [IsTopologicalGroup G]

lemma pull {s} (h : s ∈ big p D) (g : G) : (op g • ·) ⁻¹' s ∈ big p D := by
  refine ⟨?_, (p.mp g).measurable h.2⟩
  have t : Tendsto (fun k => g⁻¹ * k * g) (𝓝 1) (𝓝 1) := by
    have c : Continuous (fun k => g⁻¹*k*g) := by fun_prop
    simpa using c.tendsto 1
  filter_upwards [t.eventually h.1] with k hk
  ext x
  simpa [← mul_smul, ← op_mul, ← mul_assoc] using Set.ext_iff.mp hk (op g • x)

def join (b : Scope G D) : Plaques G (D ⊕ p.X) where
  large := big p D
  small := {s | s ∈ big p D ∧ b.ok (Sum.inl ⁻¹' s) ∧ s ⊆ range Sum.inl}
  alg := alg p D
  ring := {
    empty_mem := ⟨(alg p D).empty_mem, b.empty, empty_subset _⟩
    union_mem := fun _ _ h k => ⟨(alg p D).union_mem h.1 k.1, b.union h.2.1 k.2.1,
      union_subset h.2.2 k.2.2⟩
    sdiff_mem := fun _ _ h k => ⟨(alg p D).sdiff_mem h.1 k.1,
      b.mono (preimage_mono sdiff_subset) h.2.1, sdiff_subset.trans h.2.2⟩
  }
  sub := fun _ h => h.1
  mono h k sub := ⟨h, b.mono (preimage_mono sub) k.2.1, sub.trans k.2.2⟩
  trans := pull p
  trans_small h g := by
    refine ⟨pull p h.1 g, b.pull h.2.1 g, ?_⟩
    rintro (x|y) hx
    · exact ⟨x, rfl⟩
    · obtain ⟨_, e⟩ := h.2.2 hx; cases e
  smooth h := h.1
  μ s := p.μ.real (Sum.inr ⁻¹' s)
  nonneg _ := measureReal_nonneg
  total := by simp
  add _ k d := measureReal_union (d.preimage _) k.2
  invariant h g := (p.mp g).measureReal_preimage h.2.nullMeasurableSet

lemma color (b : Scope G D) (H : Subgroup G) (free : ∀ x : D, ∀ g ∈ H, op g • x = x → g = 1)
    {K : Subgroup G} (hk : IsCO K) (le : K ≤ H) {O} (ho : IsCompact O) (sub : O ⊆ H) :
    (join p b).Colorable K (O \ K) := by
  obtain ⟨y⟩ := nonempty_of_isProbabilityMeasure p.μ
  obtain ⟨f, r, act⟩ := compress y H free
  obtain ⟨N, c, m, fx, ind⟩ := p.color K hk O ho
  let s (i : Fin N) := {x | c (f x) = i}
  have fs i : Plaques.Fixed K (s i) := by
    intro g hg
    ext
    simp only [s, mem_preimage, mem_ofPred, act g (le hg), fx g hg]
  refine ⟨N, s, fun i => ⟨⟨?_, ?_⟩, fs i, ?_⟩, ?_, ?_⟩
  · filter_upwards [hk.mem_nhds] with g hg using fs i g hg
  · simpa [preimage, s, r] using m (measurableSet_singleton i)
  · intro g hg
    refine disjoint_left.mpr (fun x (h : c (f x) = i) (k : c (f (op g • x)) = i) =>
      ind g hg (f x) ?_)
    rw [← act g (sub hg.1), k, h]
  · exact fun i j n => disjoint_left.mpr fun _ h k => n (h.symm.trans k)
  · exact eq_univ_of_forall fun _ => mem_iUnion.mpr ⟨_, rfl⟩

end

public theorem wing (R : Roster) [R.Valid] {D : Type} [MulAction R.JAllᵐᵒᵖ D]
    (b : Scope R.JAll D) : Nonempty (Wing R b) := by
  obtain ⟨p⟩ := screen R.JAll
  refine ⟨{
    A := { D := D ⊕ p.X, plaques := join p b }
    put := Sum.inl
    inj := Sum.inl_injective
    act := fun _ _ => rfl
    large := fun _ => im p D
    small_iff := fun _ => Iff.rfl
    null := ?_
    portrait := ?_
  }⟩
  · have e : (Sum.inr : p.X → D ⊕ p.X) ⁻¹' (range Sum.inl) = ∅ := by ext; simp
    exact (congrArg p.μ.real e).trans measureReal_empty
  · intro free K hk O ho sub
    let H : Subgroup R.JAll := {
      carrier := {g | ∀ i, R.pitch (g i) = 0}
      one_mem' := fun _ => R.pitch_one
      mul_mem' hx hy i := by rw [Pi.mul_apply, R.pitch_mul, hx, hy, add_zero]
      inv_mem' hx i := by rw [Pi.inv_apply, R.pitch_inv, hx, neg_zero]
    }
    exact color p b H free hk (fun _ => R.pitch_compact_coord hk.isCompact) ho (fun _ => sub _)

end OAI.NumberTheory.Langlands.LatticeModifications.GhostLine
