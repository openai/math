module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Portico
public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Averaging

/-!
# Enlarging a null-boundary set of offsets to a mask

The anchors theorem for a mask suffices even if asked for a set
merely bounded by a null frontier and with compact closure (not
assuming Borel). Indeed the recovery guarantee restricts to testing
only those offsets, without changing the interior for placing the
rectangles.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open Set

open _root_.MeasureTheory

lemma expand_mask {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [T1Space X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (s : Set X) (hc : IsCompact (closure s)) (hn : μ (frontier s) = 0) :
    ∃ t : Jordan μ, s ⊆ t ∧ interior (t : Set X) = interior s ∧ μ t = μ s := by
  let u := sᶜ
  obtain ⟨d, hct, hd⟩ := TopologicalSpace.exists_countable_dense u
  let D := Subtype.val '' d
  let t := closure s \ D
  have st : s ⊆ t := fun x hx =>
    ⟨subset_closure hx, by rintro ⟨y, _, rfl⟩; exact y.property hx⟩
  have cl : closure t = closure s :=
    le_antisymm (closure_minimal sdiff_subset isClosed_closure) (closure_mono st)
  have hsub : u ⊆ closure D := fun x hx =>
    image_closure_subset_closure_image continuous_subtype_val ⟨⟨x,hx⟩,hd _,rfl⟩
  have inside : interior t = interior s := by
    refine le_antisymm ?_ (interior_mono st)
    rw [← compl_le_compl_iff_le, ← closure_compl, ← closure_compl]
    exact closure_minimal (hsub.trans (closure_mono (fun _ hx ht => ht.2 hx))) isClosed_closure
  have meas : MeasurableSet t :=
    MeasurableSet.diff isClosed_closure.measurableSet (hct.image _).measurableSet
  have bd : frontier t = frontier s := by rw [frontier, cl, inside]; rfl
  refine ⟨⟨t,⟨⟨meas,by rw [bd]; exact hn⟩,cl.symm ▸ hc⟩⟩,st,inside,?_⟩
  refine le_antisymm ?_ (measure_mono st)
  have h : t ⊆ s ∪ frontier s := by
    intro x hx
    by_cases hs : x ∈ s
    · exact .inl hs
    · exact .inr ⟨hx.1,fun h => hs (interior_subset h)⟩
  exact (measure_mono h).trans ((measure_union_le ..).trans (by rw [hn,add_zero]))

lemma stencil {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    (s : Set (Offset S.n F))
    (hc : IsCompact (closure s))
    (hn : Offset.Haar S.n F S.b (frontier s) = 0) :
    ∃ t : Anchor.Plaque S, s ⊆ t ∧ interior (t : Set _) = interior s ∧
      Offset.Haar S.n F S.b t = Offset.Haar S.n F S.b s :=
  expand_mask _ _ hc hn

open PressureStat Filter _root_.Topology

variable {I E A B : Type*} {U : UFrame I}
  {L : A → I → E → ℝ} {L' : B → I → E → ℝ}

lemma pressure_restrict [Nonempty B] {m : I → Statistic E}
    (h : Regular U L m) (sub : ∀ b, ∃ a, L' b = L a) :
    Regular U L' m ∧ pressure U L' m ≤ pressure U L m := by
  have box (b) : ∀ᶠ i in U.f, Boxed (L' b i) := by
    obtain ⟨a,ha⟩ := sub b
    rw [ha]
    exact h.boxed a
  let x b i := (m i).mean (L' b i)
  have lim (b) : limUnder U.f (x b) ≤ pressure U L m ∧
      Tendsto (x b) U.f (𝓝 (limUnder U.f (x b))) := by
    obtain ⟨a,ha⟩ := sub b
    obtain ⟨r,hr,t⟩ := h.reached a
    rw [← ha] at t
    change Tendsto (x b) _ _ at t
    rw [t.limUnder_eq]
    exact ⟨hr,t⟩
  have le b := (lim b).1
  refine ⟨⟨box, fun b => ⟨_,?_,(lim b).2⟩,?_⟩,ciSup_le le⟩
  · exact le_ciSup ⟨_, Set.forall_mem_range.mpr le⟩ b
  intro c hc
  obtain ⟨b,hb⟩ := exists_lt_of_lt_ciSup hc
  exact ⟨b,_,hb,(lim b).2⟩

lemma Guarantee.restrict [Nonempty B] {z b g}
    (h : Guarantee U L z b g)
    (hb : 0 < b) (hg : Monotone g) (sub : ∀ a', ∃ a, L' a' = L a) :
    Guarantee U L' z b g where
  boxed := h.boxed
  pressure m := (pressure_restrict (h.pressure m) sub).1
  recovery m := by
    have le := (pressure_restrict (h.pressure m) sub).2
    filter_upwards [h.recovery m] with i hi w hw
    exact (mul_le_mul_of_nonneg_left (max_le_max (hg le) le_rfl)
      (sub_nonneg.mpr ((div_le_one (hb.trans hw)).mpr hw.le))).trans (hi w hw)

end OAI.NumberTheory.Langlands.LatticeModifications.Stack
