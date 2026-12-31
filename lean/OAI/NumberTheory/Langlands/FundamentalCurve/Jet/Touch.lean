module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Flag

/-!
# Matching cells from two flags

Paper 2 motion reconstruction. The mixed mass is the two-variable increment of
intersection length. Positive mass ⇒ some pair of labels touch (arbitrarily small
cells have positive mixed mass). Approximation of the same cut on both flags
then forces touching labels to match modulo all continuous lower tests.

Thus one does not need to form a category of balanced pairs or even construct
a matching measure.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

variable {S M : Type*} [Lattice S] [Lattice M]
open Profile Filter Topology

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]

variable {a b c d : S} {i j k l : Profile G}

def mixed (s : Subrank S) (a b c d : S) : ℝ :=
  (s (b ⊓ d) - s (a ⊓ d)) - (s (b ⊓ c) - s (a ⊓ c))

theorem mixed_eq (s : Subrank S) (hab : a ≤ b) (c d : S) :
    mixed s a b c d = s (grCut a b d) - s (grCut a b c) := by
  have h := s.grCut_sub hab d
  have g := s.grCut_sub hab c
  rw [inf_comm, inf_comm _ a] at h g
  unfold mixed
  linarith

@[simp] theorem mixed_self_left (s : Subrank S) (a c d : S) :
    mixed s a a c d = 0 := by simp [mixed]

@[simp] theorem mixed_self_right (s : Subrank S) (a b c : S) :
    mixed s a b c c = 0 := sub_self _

theorem mixed_add_left (s : Subrank S) (a m b c d : S) :
    mixed s a m c d + mixed s m b c d = mixed s a b c d := by unfold mixed; ring

theorem mixed_add_right (s : Subrank S) (a b c m d : S) :
    mixed s a b c m + mixed s a b m d = mixed s a b c d := by unfold mixed; ring

def Touch (s : Subrank S) (A B : Flag G S) (z w : TimeGroup G) : Prop :=
  ¬ ∀ᶠ j in edge B.D w, ∀ᶠ i in edge A.D z,
    mixed s (A.F i.2) (A.F i.1) (B.F j.2) (B.F j.1) ≤ 0

theorem exists_touch (s : Subrank S) (A B : Flag G S)
    (hi : A.D i) (hj : A.D j) (hij : i ≤ j) (hk : B.D k) (hl : B.D l) (hkl : k ≤ l)
    (hp : 0 < mixed s (A.F j) (A.F i) (B.F l) (B.F k)) :
    ∃ z ∈ tsupport (j - i), ∃ w ∈ tsupport (l - k), Touch s A B z w := by
  by_contra h
  apply not_le.mpr hp
  refine A.splits.induction_edge_on hi hj hij
    (fun i j => mixed s (A.F j) (A.F i) (B.F l) (B.F k) ≤ 0) (by simp) ?_ fun z hz => ?_
  · intro a b c _ _ _ _ _ f g
    rw [← mixed_add_left _ _ (A.F b)]
    exact add_nonpos g f
  refine B.splits.induction_edge_on hk hl hkl (fun k l =>
    ∀ᶠ i : Profile G × Profile G in edge A.D z, mixed s (A.F i.2) (A.F i.1) (B.F l) (B.F k) ≤ 0)
    (by simp) ?_ fun w hw => Classical.byContradiction fun ht => h ⟨z, hz, w, hw, ht⟩
  intro a b c _ _ _ _ _ f g
  refine (f.and g).mono fun i ⟨f, g⟩ => ?_
  rw [← mixed_add_right _ _ _ _ (B.F b)]
  exact add_nonpos g f

/-- Comparison on one flag. -/
structure MatchApprox (C : Scale S M) (x : M) (y : TimeGroup G → M) (A : Flag G S) : Prop where
  tight : ∀ ⦃i⦄, A.D i → C.Tight x (A.F i)
  flat : ∀ z, C.Flat (y z)
  small : ∀ z, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in edge A.D z,
    C.err x (y z) (A.F i.2) (A.F i.1) ≤ ε * (C.s (A.F i.1) - C.s (A.F i.2))

variable [IsModularLattice M] {C : Scale S M} {x : M} {y u : TimeGroup G → M}
  {A B : Flag G S}

/-- If a label-cylinder mismatch dominates `r` on all cells and everywhere in the support
of a column, then `r` times the mixed mass is bounded by row error against that cylinder. -/
theorem MatchApprox.column (hB : MatchApprox C x u B)
    (ha : C.Tight x a) (hb : C.Tight x b) (hab : a ≤ b)
    (hk : B.D k) (hl : B.D l) (hkl : k ≤ l)
    (v : M) (r : ℝ)
    (h : ∀ w ∈ tsupport (l - k), ∀ c d, c ≤ d → r * (C.s d - C.s c) ≤ C.err v (u w) c d) :
    r * mixed C.s a b (B.F l) (B.F k) ≤ C.err x v a b := by
  let q := grCut a b
  rw [mixed_eq _ hab]
  have qm : Monotone q := fun _ _ h => grCut_mono le_rfl le_rfl h
  let P (ε : ℝ) (c d : S) :=
    r * (C.s (q d) - C.s (q c)) - C.err x v (q c) (q d) ≤ ε * (C.s d - C.s c)
  apply le_trans _ (C.err_mono x v le_grCut (qm (B.anti hk hl hkl)) (grCut_le hab))
  rw [← sub_nonpos]
  apply le_zero_of_mul (s := C.s (B.F k) - C.s (B.F l))
  intro ε hε
  refine B.splits.induction_edge_on hk hl hkl (fun i j => P ε (B.F j) (B.F i)) ?_ ?_ ?_
  · unfold P
    simpa using C.err_nonneg x v (q (B.F k)) (q (B.F k))
  · intro i j k hi hj hk hij hjk f g
    unfold P at *
    linarith only [f, g, C.err_add x v (qm (B.anti hj hk hjk)) (qm (B.anti hi hj hij))]
  · intro w hw
    filter_upwards [hB.small w ε hε, edge_valid B.D w] with t ht ht'
    have hm := B.anti ht'.1 ht'.2.1 ht'.2.2
    refine le_trans ?_ ((C.err_grCut (hB.flat w) ha hb
      (hB.tight ht'.2.1) (hB.tight ht'.1) hm).trans ht)
    exact sub_le_iff_le_add'.mpr ((h w hw _ _ (qm hm)).trans (C.err_triangle ..))

theorem MatchApprox.row (hA : MatchApprox C x y A) (hB : MatchApprox C x u B)
    (hi : A.D i) (hj : A.D j) (hij : i ≤ j) (hk : B.D k) (hl : B.D l) (hkl : k ≤ l)
    (r : ℝ) (h : ∀ z ∈ tsupport (j - i), ∀ w ∈ tsupport (l - k),
      ∀ c d, c ≤ d → r * (C.s d - C.s c) ≤ C.err (y z) (u w) c d) :
    r * mixed C.s (A.F j) (A.F i) (B.F l) (B.F k) ≤ 0 := by
  apply le_zero_of_mul (s := C.s (A.F i) - C.s (A.F j))
  intro ε hε
  let P a b := r * mixed C.s a b (B.F l) (B.F k) ≤ ε * (C.s b - C.s a)
  have tr a b c (f : P a b) (g : P b c) : P a c := by
    unfold P at *
    rw [← mixed_add_left _ _ b]
    linarith only [f, g]
  refine A.splits.induction_edge_on hi hj hij (fun i j => P (A.F j) (A.F i)) (by simp [P])
    (fun _ _ _ _ _ _ _ _ f g => tr _ _ _ g f) fun z hz => ?_
  filter_upwards [hA.small z ε hε, edge_valid A.D z] with t ht ht'
  exact (hB.column (hA.tight ht'.2.1) (hA.tight ht'.1) (A.anti ht'.1 ht'.2.1 ht'.2.2)
    hk hl hkl (y z) r (h z hz)).trans ht

theorem Touch.test [RegularSpace (TimeGroup G)] {z w : TimeGroup G} (ht : Touch C.s A B z w)
    (hA : MatchApprox C x y A) (hB : MatchApprox C x u B)
    (f : TimeGroup G → TimeGroup G → ℝ) (hf : Continuous (Function.uncurry f))
    (h : ∀ z' w' c d, c ≤ d → f z' w' * (C.s d - C.s c) ≤ C.err (y z') (u w') c d) :
    f z w ≤ 0 := by
  by_contra! hp
  obtain ⟨r, hr, hr'⟩ := exists_between hp
  obtain ⟨U, hU, V, hV, hv⟩ := mem_nhds_prod_iff.mp
    (hf.continuousAt (x := (z, w)) (lt_mem_nhds hr'))
  apply ht
  filter_upwards [edge_tsupport B.D hV, edge_valid B.D w] with j hj kj
  filter_upwards [edge_tsupport A.D hU, edge_valid A.D z] with i hi ki
  apply nonpos_of_mul_nonpos_right _ hr
  refine hA.row hB ki.1 ki.2.1 ki.2.2 kj.1 kj.2.1 kj.2.2 r fun z' hz' w' hw' c d hcd =>
    le_trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (C.s.mono hcd))) (h z' w' c d hcd)
  have hv' : r < f z' w' := @hv (z', w') ⟨hi hz', hj hw'⟩
  exact hv'.le

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
