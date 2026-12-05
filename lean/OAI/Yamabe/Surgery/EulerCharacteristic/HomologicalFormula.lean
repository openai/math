module

public import OAI.Yamabe.Surgery.EulerCharacteristic.Valuation
public import Mathlib.Topology.Homotopy.Equiv
public import OAI.AlgebraicTopology.AugmentedSingular.EulerFactors
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

namespace OAI

/-!
# The Euler valuation agrees with singular homology on a compact space

Computes χ of one disk attachment via Mayer–Vietoris on the open cell and
the punctured space. Uses the Euler characteristic of singular chains.
-/

set_option autoImplicit false

public section

namespace Yamabe.Surgery.EulerCharacteristic

open Set Function Metric Topology TopologicalSpace

variable {X Y E F : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Set X} {t : Set Y} {e e' : ℤ}

/-! ## Retracting a punctured attachment

A closed cell contributes its open cell homeomorphically. When attached to a closed set
and punctured at center, the union deformation retracts radially onto the closed set.
-/

section

open scoped unitInterval
open ContinuousMap

noncomputable section

/-- Descent of continuity on any subset of a pushout of compact and closed spaces. -/
private lemma descend {Z : Type} [T2Space Y] [TopologicalSpace Z]
    (hs : IsCompact s) {q : X → Y} (hq : ContinuousOn q s)
    {a : Set Y} (ha : IsClosed a) (h : t ⊆ q '' s ∪ a)
    {g : Y → Z}
    (hdisk : ContinuousOn (g ∘ q) (s ∩ q ⁻¹' t))
    (hcl : ContinuousOn g (a ∩ t)) : ContinuousOn g t := by
  rw [continuousOn_iff_isClosed] at hdisk hcl ⊢
  intro v hv
  obtain ⟨d, cd, hd⟩ := hdisk v hv
  obtain ⟨b, cb, hb⟩ := hcl v hv
  refine ⟨q '' (s ∩ d) ∪ a ∩ b, ?_, ?_⟩
  · exact ((hs.inter_right cd).image_of_continuousOn
        (hq.mono inter_subset_left)).isClosed.union (ha.inter cb)
  refine Subset.antisymm ?_ ?_
  · rintro y ⟨hy, ht⟩
    refine ⟨?_, ht⟩
    rcases h ht with ⟨x, hx, rfl⟩ | h'
    · exact Or.inl ⟨_, ⟨hx, (hd.subset ⟨hy, hx, ht⟩).1⟩, rfl⟩
    exact Or.inr ⟨h', (hb.subset ⟨hy, h', ht⟩).1⟩
  · rintro y ⟨h', ht⟩
    refine ⟨?_, ht⟩
    rcases h' with ⟨x, ⟨hx, hx'⟩, rfl⟩ | ⟨hy, hy'⟩
    · exact (hd.symm.subset ⟨hx', hx, ht⟩).1
    exact (hb.symm.subset ⟨hy', hy, ht⟩).1

namespace Cell

variable {f : E → X} (hf : Cell f)

omit [NormedSpace ℝ E] in
private lemma mem {s : Set E} (hs : s ⊆ ball 0 1)
    (cf : Cell f) {x : E} (hx : x ∈ closedBall 0 1)
    (h : f x ∈ f '' s) : x ∈ s := by
  obtain ⟨y, hy, h'⟩ := h
  rwa [← cf.fiber (hs hy) hx h']

omit [NormedSpace ℝ E] in
private lemma inv {s : Set E} (hs : s ⊆ ball 0 1)
    (cf : Cell f) : LeftInvOn (invFunOn f s) f s :=
  InjOn.leftInvOn_invFunOn (fun _ hx _ hy => cf.fiber (hs hx) (ball_subset_closedBall (hs hy)))

include hf in
def homeo [T2Space X] [FiniteDimensional ℝ E]
    {s : Set E} (hs : s ⊆ ball 0 1) : s ≃ₜ (f '' s) where
  toFun x := ⟨f x.1, mem_image_of_mem _ x.2⟩
  invFun y := ⟨invFunOn f s y.1, (invFunOn_pos y.2).1⟩
  left_inv x := Subtype.ext (inv hs hf x.2)
  right_inv y := Subtype.ext (invFunOn_pos y.2).2
  continuous_toFun :=
    (hf.cont.mono (hs.trans ball_subset_closedBall)).domRestrict.subtype_mk _
  continuous_invFun := by
    let := FiniteDimensional.proper_real E
    have h : ContinuousOn (invFunOn f s) (f '' s) := by
      refine descend (isCompact_closedBall ..) hf.cont isClosed_empty
        ((image_mono (hs.trans ball_subset_closedBall)).trans subset_union_left)
        (continuousOn_id.congr (fun x hx => inv hs hf (mem hs hf hx.1 hx.2))) ?_
      rw [empty_inter]
      exact continuousOn_empty _
    exact h.domRestrict.subtype_mk _

private def slide (p : I × E) : E := (max ‖p.2‖ p.1.val / ‖p.2‖) • p.2

private lemma slide_continuous {u : Set (I × E)} (h : ∀ p ∈ u, p.2 ≠ 0) :
    ContinuousOn slide u :=
  (((continuous_snd.norm.max (continuous_subtype_val.comp continuous_fst)).continuousOn.div
    continuous_snd.norm.continuousOn (fun p hp => norm_ne_zero_iff.mpr (h p hp))).smul
      continuous_snd.continuousOn)

private lemma slide_eq (t : I) (x : E) (h : t.val ≤ ‖x‖) : slide (t, x) = x := by
  rcases eq_or_ne x 0 with rfl | hne
  · simp [slide]
  simp only [slide, max_eq_left h, div_self (norm_ne_zero_iff.mpr hne), one_smul]

private lemma slide_norm (p : I × E) (hne : p.2 ≠ 0) :
    ‖slide p‖ = max ‖p.2‖ p.1.val := by
  rw [slide, norm_smul, Real.norm_eq_abs, abs_of_nonneg
      (div_nonneg ((norm_nonneg _).trans (le_max_left ..)) (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne)]

private lemma slide_mem {p : I × E} (hp : p.2 ∈ closedBall 0 1) (hne : p.2 ≠ 0) :
    slide p ∈ closedBall 0 1 := by
  rw [mem_closedBall_zero_iff] at hp ⊢
  rw [slide_norm _ hne]
  exact max_le hp p.1.2.2

open Classical in
private def flow (f : E → X) (p : I × X) : X :=
  if p.2 ∈ f '' ball 0 1 then f (slide (p.1, invFunOn f (ball 0 1) p.2)) else p.2

variable {a : Set X} (hd : Disjoint (f '' ball 0 1) a)

include hd in
omit [TopologicalSpace X] in
private lemma flow_fix (t : I) {x : X} (hx : x ∈ a) : flow f (t, x) = x :=
  ite_eq_right (disjoint_right.mp hd hx)

include hf

private lemma flow_cell (t : I) {x : E} (hx : x ∈ closedBall 0 1) :
    flow f (t, f x) = f (slide (t, x)) := by
  unfold flow
  dsimp only
  split_ifs with h
  · rw [inv (Subset.refl _) hf (mem (Subset.refl _) hf hx h)]
  have : x ∉ ball 0 1 := fun hx => h (mem_image_of_mem _ hx)
  rw [mem_ball_zero_iff, not_lt] at this
  rw [slide_eq t x (le_trans t.2.2 this)]

private abbrev rest (f : E → X) (a : Set X) : Set X :=
  (f '' ball 0 1 ∪ a) \ {f 0}

variable [T2Space X] [FiniteDimensional ℝ E]

include hd in
private lemma flow_continuous (ha : IsClosed a) :
    ContinuousOn (flow f) (univ ×ˢ rest f a) := by
  let := FiniteDimensional.proper_real E
  refine descend (isCompact_univ.prod (isCompact_closedBall ..))
    (continuousOn_id.prodMap hf.cont) (isClosed_univ.prod ha) ?_ ?_
    (continuous_snd.continuousOn.congr (fun p hp => flow_fix hd p.1 hp.1.2))
  · rintro ⟨t, x⟩ ⟨-, (⟨y, hy, (rfl : f y = x)⟩ | hx), -⟩
    · exact Or.inl ⟨(t, y), ⟨mem_univ _, ball_subset_closedBall hy⟩, rfl⟩
    · exact Or.inr ⟨mem_univ _, hx⟩
  · refine (hf.cont.comp (slide_continuous ?_) ?_).congr (fun p hp => flow_cell hf p.1 hp.1.2)
    · exact fun p hp h => hp.2.2.2 (congr_arg f h)
    · exact fun p hp => slide_mem hp.1.2 (fun h => hp.2.2.2 (congr_arg f h))

include hd

private lemma flow_mem (hc : IsClosed (f '' ball 0 1 ∪ a)) (t : I)
    {x : X} (hx : x ∈ rest f a) :
    flow f (t, x) ∈ rest f a ∧ (t = 1 → flow f (t, x) ∈ a) := by
  rcases hx.1 with ⟨y, hy, rfl⟩ | h
  · have hn : y ≠ 0 := fun h => hx.2 (congr_arg f h)
    have hy' := ball_subset_closedBall hy
    rw [flow_cell hf t hy']
    have hslide : slide (t, y) ∈ closedBall 0 1 := slide_mem hy' hn
    have h : f (slide (t, y)) ∈ f '' ball 0 1 ∪ a :=
      closure_minimal subset_union_left hc (by rw [hf.closure_eq]; exact mem_image_of_mem _ hslide)
    refine ⟨⟨h, ?_⟩, ?_⟩
    · have hpos : 0 < ‖slide (t, y)‖ := by
        rw [slide_norm _ hn]
        exact (norm_pos_iff.mpr hn).trans_le (le_max_left ..)
      exact fun (he : f _ = _) => norm_pos_iff.mp hpos
        (hf.fiber (mem_ball_self zero_lt_one) hslide he.symm).symm
    · rintro rfl
      rcases h with h | h
      · have hl := mem (Subset.refl _) hf hslide h
        rw [mem_ball_zero_iff, slide_norm _ hn] at hl
        exact (not_lt_of_ge (le_max_right ..) hl).elim
      exact h
  · rw [flow_fix hd t h]
    exact ⟨hx, fun _ => h⟩

/-- Removing the center of the cell recovers the homotopy type of the pre-attachment space. -/
theorem retract (ha : IsClosed a) (hc : IsClosed (f '' ball 0 1 ∪ a)) :
    Nonempty (a ≃ₕ ↥((f '' ball 0 1 ∪ a) \ {f 0})) := by
  let i : C(a, rest f a) := ⟨fun x => ⟨x.1, Or.inr x.2, fun (h : x.1 = _) =>
    disjoint_right.mp hd x.2 ⟨0, mem_ball_self zero_lt_one, h.symm⟩⟩,
    continuous_subtype_val.subtype_mk _⟩
  let h : C(I × rest f a, X) := ⟨fun p => flow f (p.1, p.2.1),
    (flow_continuous hf hd ha).comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun p => ⟨mem_univ _, p.2.2⟩)⟩
  let j : C(rest f a, a) := ⟨fun x => ⟨h (1, x), (flow_mem hf hd hc 1 x.2).2 rfl⟩,
    (h.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨{ toFun := i, invFun := j, left_inv := ?_, right_inv := ?_ }⟩
  · rw [show j.comp i = ContinuousMap.id a from
      ContinuousMap.ext (fun x => Subtype.ext (flow_fix hd 1 x.2))]
  · refine Homotopic.symm ⟨{
      toFun := fun p => ⟨h p, (flow_mem hf hd hc p.1 p.2.2).1⟩
      continuous_toFun := h.continuous.subtype_mk _
      map_zero_left := ?_
      map_one_left := fun _ => rfl
    }⟩
    intro x
    apply Subtype.ext
    change flow f (0, x.1) = x.1
    rcases x.2.1 with ⟨y, hy, hyx⟩ | hx
    · rw [← hyx, flow_cell hf _ (ball_subset_closedBall hy), slide_eq _ _ (norm_nonneg _)]
    exact flow_fix hd _ hx

end Cell
end

end

/-! ## The Mayer–Vietoris computation -/

open AlgebraicTopology.AugmentedSingular AlgebraicTopology.AugmentedSingular.Suspension

def nest {a : Set s} {b : Set X} (hb : b ⊆ s)
    (h : ∀ x : s, x ∈ a ↔ x.val ∈ b) : b ≃ₜ a where
  toFun x := ⟨⟨x.1, hb x.2⟩, (h _).mpr x.2⟩
  invFun y := ⟨y.1.1, (h _).mp y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma room_puncture (n : ℕ) :
    EulerFactor ℚ (Punct (0 : EuclideanSpaceModel n)) (1 - (-1) ^ n) := by
  induction n with
  | zero =>
    let : IsEmpty (Punct (0 : EuclideanSpaceModel 0)) := ⟨fun x => x.2 (Subsingleton.elim _ _)⟩
    rw [pow_zero, sub_self]
    exact .empty
  | succ n ih =>
    rw [pow_succ, show 1 - (-1 : ℤ) ^ n * -1 = 2 - (1 - (-1) ^ n) by ring]
    exact EulerFactor.punctured_succ ih

/-- Puncturing a cell at any point. -/
lemma puncture [FiniteDimensional ℝ E] (f : E ≃ₜ s)
    {x : X} (hx : x ∈ s) :
    EulerFactor ℚ ↥(s \ {x}) (1 - (-1) ^ Module.finrank ℝ E) := by
  let y : s := ⟨x, hx⟩
  have h : ∀ z : s, z ∈ punct y ↔ z.1 ∈ s \ {x} :=
    fun z => ⟨fun hn => ⟨z.2, fun e => hn (Subtype.ext e)⟩,
      fun h e => h.2 (congr_arg Subtype.val e)⟩
  apply EulerFactor.homeomorph (nest sdiff_subset h).symm
  let L : EuclideanSpaceModel (Module.finrank ℝ E) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [EuclideanSpaceModel])
  let g := L.toHomeomorph.trans ((Homeomorph.addRight (f.symm y)).trans f)
  have h0 : g 0 = y := by
    change f (L 0 + f.symm y) = _
    rw [map_zero, zero_add, f.apply_symm_apply]
  exact EulerFactor.homeomorph (puncturedHomeomorph g h0) (room_puncture _)

variable [T2Space X] {a : Set X} {v : ℤ}

/-- MV on the open cell plus the punctured union; their intersection is
just the punctured cell. -/
private lemma attach [FiniteDimensional ℝ E] (f : E ≃ₜ s)
    (hd : Disjoint s a) (ha : IsClosed a)
    {x : X} (hx : x ∈ s)
    (h : HasEulerCharacteristic ℚ ↥((s ∪ a) \ {x}) v) :
    HasEulerCharacteristic ℚ ↥(s ∪ a) ((-1) ^ Module.finrank ℝ E + v) := by
  let A : Set ↥(s ∪ a) := Subtype.val ⁻¹' aᶜ
  let B : Set ↥(s ∪ a) := Subtype.val ⁻¹' {x}ᶜ
  have hA : ∀ z : ↥(s ∪ a), z ∈ A ↔ z.1 ∈ s :=
    fun z => ⟨fun hz => z.2.resolve_right hz, fun hz => disjoint_left.mp hd hz⟩
  have hB : ∀ z : ↥(s ∪ a), z ∈ B ↔ z.1 ∈ (s ∪ a) \ {x} :=
    fun z => ⟨fun hz => ⟨z.2, hz⟩, fun hz => hz.2⟩
  have hI : ∀ z : ↥(s ∪ a), z ∈ A ∩ B ↔ z.1 ∈ s \ {x} :=
    fun z => and_congr (hA z) Iff.rfl
  rw [show (-1) ^ Module.finrank ℝ E + v = 1 + v - (1 - (-1) ^ Module.finrank ℝ E) by ring]
  refine HasEulerCharacteristic.open_cover (A := A) (B := B) ?_
    (HasEulerCharacteristic.homeomorph (nest subset_union_left hA) (HasEulerCharacteristic.homeomorph f .contractible))
    (HasEulerCharacteristic.homeomorph (nest sdiff_subset hB) h)
    (HasEulerCharacteristic.homeomorph (nest (sdiff_subset.trans subset_union_left) hI) (puncture f hx).characteristic)
  have oA : IsOpen A := ha.isOpen_compl.preimage continuous_subtype_val
  have oB : IsOpen B := isClosed_singleton.isOpen_compl.preimage continuous_subtype_val
  rw [oA.interior_eq, oB.interior_eq]
  intro z _
  rcases eq_or_ne z.1 x with rfl | hz
  · exact Or.inl ((hA z).mpr hx)
  · exact Or.inr hz

/-- Interpreting the attachment certificate relative to the starting stage. -/
lemma EulerValuation.add (hs : EulerValuation s e) (hd : Disjoint s a) (ha : IsClosed a)
    (hc : IsClosed (s ∪ a)) (h : HasEulerCharacteristic ℚ a v) :
    HasEulerCharacteristic ℚ ↥(s ∪ a) (e + v) := by
  induction hs generalizing a v with
  | empty =>
    rwa [empty_union, zero_add]
  | @cell E _ _ _ f hf =>
    have hx : f 0 ∈ f '' ball 0 1 := mem_image_of_mem _ (mem_ball_self zero_lt_one)
    obtain ⟨r⟩ := hf.retract hd ha hc
    exact attach (Homeomorph.unitBall.trans (hf.homeo (Subset.refl _))) hd ha hx
      (HasEulerCharacteristic.homotopyEquiv r h)
  | @union s t e e' _ _ hst i j =>
    have hs : IsClosed (s ∪ a) := by
      apply isClosed_of_closure_subset
      rw [closure_union, ha.closure_eq]
      refine union_subset ?_ subset_union_right
      intro x hx
      rcases closure_minimal (subset_union_left.trans subset_union_left) hc hx
          with (hx | ht) | hx
      · exact Or.inl hx
      · exact (disjoint_left.mp hst hx ht).elim
      · exact Or.inr hx
    have d : Disjoint t (s ∪ a) :=
      (hst.symm.mono_right subset_closure).union_right (hd.mono_left subset_union_right)
    rw [union_comm s t, union_assoc] at hc ⊢
    rw [add_comm e, add_assoc]
    exact j d hs hc (i (hd.mono_left subset_union_left) ha hs h)

theorem EulerValuation.value (hs : EulerValuation (univ : Set X) e) :
    HasEulerCharacteristic ℚ X e := by
  have h := hs.add (disjoint_empty _) isClosed_empty
    (isClosed_univ.union isClosed_empty) HasEulerCharacteristic.empty
  rw [union_empty, add_zero] at h
  exact HasEulerCharacteristic.homeomorph (Homeomorph.Set.univ X) h

end Yamabe.Surgery.EulerCharacteristic

end

end OAI
