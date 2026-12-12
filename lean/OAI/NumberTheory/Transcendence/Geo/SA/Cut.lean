module

public import OAI.NumberTheory.Transcendence.Geo.SA.Topology
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Cubical format for triangulation

The **cuts** of a point of a finite cube are the strict superlevel sets,
for thresholds in `[0, 1)`. Our compact models will be cubical in the
following sense: "all points with every cut admissible", for some fixed
collection of admissible cuts.

This format builds in a very strong compatibility of the simplices,
making additional subdivision unnecessary. We prove the identification:
the cube embeds by its cut weights in the standard simplex on the power
set, with image the order complex (unions of faces corresponding to chains
of subsets). The positive coordinates are precisely the cuts. Thus our
model is the order complex on the admissible cuts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Geo.Cut

open Set Topology
open scoped unitInterval

variable {k : Set ℝ}

lemma zero_le_I (t : I) : 0 ≤ t := bot_le
lemma le_one_I (t : I) : t ≤ 1 := le_top
lemma proper_I : (0 : I) < 1 := show (0:ℝ) < 1 from zero_lt_one

section
variable {X : Type} [SACoord X] {f g : X → I}

@[scoped sadef] lemma sa_zero_I : SA k (fun _ : X => (0:I)) :=
  SA.subtype_iff.mpr SA.zero
@[scoped sadef] lemma sa_one_I : SA k (fun _ : X => (1:I)) :=
  SA.subtype_iff.mpr SA.one
@[scoped sadef] lemma sa_lt_I (hf : SA k f) (hg : SA k g) : SA k (fun x => f x < g x) :=
  hf.val.lt hg.val
@[scoped sadef] lemma sa_le_I (hf : SA k f) (hg : SA k g) : SA k (fun x => f x ≤ g x) :=
  hf.val.le hg.val
@[scoped sadef] lemma sa_min_I (hf : SA k f) (hg : SA k g) : SA k (fun x => min (f x) (g x)) :=
  SA.subtype_iff.mpr (hf.val.min hg.val)
@[scoped sadef] lemma sa_max_I (hf : SA k f) (hg : SA k g) : SA k (fun x => max (f x) (g x)) :=
  SA.subtype_iff.mpr (hf.val.max hg.val)
@[scoped sadef] lemma sa_mul_I (hf : SA k f) (hg : SA k g) : SA k (fun x => f x * g x) :=
  SA.subtype_iff.mpr (hf.val.mul hg.val)

variable {ι : Type} {f : X → ι → I}

@[scoped sadef] lemma sa_sup_I (hf : SA k f) (s : Finset ι) :
    SA k (fun x => s.sup (f x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sup_empty]; exact sa_zero_I
  | insert _ _ _ ih =>
    simp only [Finset.sup_insert]
    exact sa_max_I (hf.app _) ih

@[scoped sadef] lemma sa_inf_I (hf : SA k f) (s : Finset ι) :
    SA k (fun x => s.inf (f x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.inf_empty]; exact sa_one_I
  | insert _ _ _ ih =>
    simp only [Finset.inf_insert]
    exact sa_min_I (hf.app _) ih

end

variable {ι : Type}

def cut (x : ι → I) (t : I) : Set ι := {i | t < x i}

def cuts (x : ι → I) : Set (Set ι) := {P | ∃ t, t < 1 ∧ cut x t = P}

def support (x : ι → I) : Set ι := cut x 0

lemma support_mem (x : ι → I) : support x ∈ cuts x := ⟨_,proper_I,rfl⟩

lemma chain (x : ι → I) : IsChain (· ⊆ ·) (cuts x) := by
  rintro _ ⟨t,_,rfl⟩ _ ⟨s,_,rfl⟩ -
  exact (le_total s t).imp (fun h _ hi => h.trans_lt hi) fun h _ hi => h.trans_lt hi

lemma subset_support {x : ι → I} {P} (h : P ∈ cuts x) : P ⊆ support x := by
  obtain ⟨t,_,rfl⟩ := h
  exact fun _ hi => (zero_le_I t).trans_lt hi

lemma support_eq {x y : ι → I} (h : cuts x = cuts y) : support x = support y :=
  (subset_support (h ▸ support_mem x : support x ∈ cuts y)).antisymm
    (subset_support (h.symm ▸ support_mem y : support y ∈ cuts x))

/-- All cube points whose cuts are among the chosen vertices. -/
def realization (K : Set (Set ι)) : Set (ι → I) := {x | cuts x ⊆ K}

lemma mem_realization {K : Set (Set ι)} {x : ι → I} :
    x ∈ realization K ↔ ∀ t, t < 1 → cut x t ∈ K :=
  ⟨fun h _ ht => h ⟨_,ht,rfl⟩, by rintro h _ ⟨_,ht,rfl⟩; exact h _ ht⟩

section Weights

variable [Finite ι]

def roof (P : Set ι) (x : ι → I) : I :=
  P.toFinite.toFinset.inf x

def floor (P : Set ι) (x : ι → I) : I :=
  Pᶜ.toFinite.toFinset.sup x

@[sadef] lemma sa_roof (P : Set ι) : SA k (roof P) := sa_inf_I SA.self _
@[sadef] lemma sa_floor (P : Set ι) : SA k (floor P) := sa_sup_I SA.self _

@[fun_prop] lemma continuous_roof (P : Set ι) : Continuous (roof P) :=
  .finset_inf_apply (f := fun i (x : ι → I) => x i) fun i _ => continuous_apply i
@[fun_prop] lemma continuous_floor (P : Set ι) : Continuous (floor P) :=
  .finset_sup_apply (f := fun i (x : ι → I) => x i) fun i _ => continuous_apply i

variable {P : Set ι} {x : ι → I} {t : I}

lemma lt_roof (ht : t < 1) : t < roof P x ↔ P ⊆ cut x t := by
  simp [roof, Finset.lt_inf_iff (show t < ⊤ from ht), cut, Set.subset_def]

lemma floor_le : floor P x ≤ t ↔ cut x t ⊆ P := by
  simp only [floor, Finset.sup_le_iff, Set.Finite.mem_toFinset, mem_compl_iff]
  exact ⟨fun h i hi => of_not_not fun h' => (h i h').not_gt hi,
    fun h _ hi => le_of_not_gt fun h' => hi (h h')⟩

lemma le_roof : t ≤ roof P x ↔ ∀ i ∈ P, t ≤ x i := by simp [roof, Finset.le_inf_iff]

lemma cut_band :
    (floor P x ≤ t ∧ t < roof P x) ↔ t < 1 ∧ cut x t = P := by
  by_cases ht : t < 1
  · rw [floor_le, lt_roof ht, and_iff_right ht]
    exact subset_antisymm_iff.symm
  · exact iff_of_false (fun h => ht (h.2.trans_le (le_one_I _))) (fun h => ht h.1)

def width (x : ι → I) (P : Set ι) : ℝ :=
  max ((roof P x : ℝ) - floor P x) 0

@[sadef] lemma sa_width : SA k (width (ι := ι)) := by unfold width; sadef

@[fun_prop] lemma continuous_width : Continuous (width (ι := ι)) := by
  unfold width; fun_prop


lemma mem_cuts : P ∈ cuts x ↔ 0 < width x P := by
  rw [width, lt_max_iff, or_iff_left (lt_irrefl _), sub_pos]
  refine ⟨?_, fun h => ⟨_,cut_band.mp ⟨le_rfl,h⟩⟩⟩
  rintro ⟨_,ht,h⟩
  have h := cut_band.mpr ⟨ht,h⟩
  exact h.1.trans_lt h.2

open MeasureTheory in
lemma sum_width (x : ι → I) (s : Finset (Set ι)) (r : I)
    (h : ∀ t, t < 1 → (cut x t ∈ s ↔ t < r)) :
    ∑ P ∈ s, width x P = r := by
  let b := fun P => Ico (floor P x : ℝ) (roof P x)
  have sub (P) : b P ⊆ I := fun _ ht =>
    ⟨(floor P x).property.1.trans ht.1, ht.2.le.trans (roof P x).property.2⟩
  have cb (t : I) (P) : (t : ℝ) ∈ b P ↔ t < 1 ∧ cut x t = P := cut_band
  have hd : (s : Set (Set ι)).PairwiseDisjoint b := fun P _ Q _ h =>
    disjoint_left.mpr fun t hp hq =>
      h (((cb ⟨t,sub P hp⟩ _).mp hp).2.symm.trans ((cb ⟨t,sub P hp⟩ _).mp hq).2)

  have eq : ⋃ P ∈ s, b P = Ico 0 (r : ℝ) := by
    ext t
    rw [mem_iUnion₂]
    constructor
    · rintro ⟨P,hp,ht⟩
      have e := (cb ⟨t,sub P ht⟩ _).mp ht
      exact ⟨(sub P ht).1, (h _ e.1).mp (e.2.symm ▸ hp)⟩
    · rintro ⟨ht,ht'⟩
      have hi : t < 1 := ht'.trans_le r.property.2
      let u : I := ⟨t,ht,hi.le⟩
      exact ⟨_, (h u hi).mpr ht', (cb u _).mpr ⟨hi,rfl⟩⟩
  have hw (P) : width x P = volume.real (b P) := Real.volume_real_Ico.symm
  simp_rw [hw]
  rw [← measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ico)
      (fun _ _ => by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top),
    eq, Real.volume_real_Ico_of_le r.property.1, sub_zero]

/-- Positive coordinates of a simplex point. -/
def face {V : Type} [Fintype V] (w : barycentricSimplex V) : Set V := {i | 0 < w.val i}

variable [Fintype (Set ι)]

/-- Canonical cut coordinates. -/
def weights (x : ι → I) : barycentricSimplex (Set ι) :=
  ⟨width x, fun _ => le_max_right _ _, sum_width x _ 1 (by simp)⟩

@[sadef] lemma sa_weights : SA k (weights (ι := ι)) := SA.subtype_iff.mpr sa_width

lemma face_weights (x : ι → I) : face (weights x) = cuts x :=
  Set.ext fun _ => mem_cuts.symm

section Mass

variable {V : Type} [Fintype V] (w : barycentricSimplex V)

def mass (s : Set V) : I :=
  ⟨∑ i ∈ s.toFinite.toFinset, w.val i,
    Finset.sum_nonneg (fun i _ => w.property.1 i),
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => w.property.1 i)).trans
      w.property.2.le⟩

lemma mass_le {a b : Set V} (h : ∀ i ∈ a, i ∈ face w → i ∈ b) : mass w a ≤ mass w b := by
  classical
  let A := a.toFinite.toFinset
  let B := b.toFinite.toFinset
  have he : ∑ i ∈ A ∩ B, w.val i = ∑ i ∈ A, w.val i := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro i hi hi'
    apply le_antisymm _ (w.property.1 i)
    exact le_of_not_gt fun hp => hi' (Finset.mem_inter.mpr ⟨hi, by
      simpa [B] using h i (by simpa [A] using hi) hp⟩)
  exact he.ge.trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    fun i _ _ => w.property.1 i)

lemma mass_insert {a : Set V} {i} (hi : i ∉ a) :
    (mass w (insert i a) : ℝ) = w.val i + mass w a := by
  classical
  simp [mass, hi]

end Mass


/-- Barycenter of vertices (indicator vectors). -/
def bary (w : barycentricSimplex (Set ι)) (i : ι) : I := mass w {P | i ∈ P}

lemma bary_weights (x : ι → I) : bary (weights x) = x := by
  funext i
  apply Subtype.ext
  exact sum_width x {P | i ∈ P}.toFinite.toFinset (x i) (by simp [cut])

lemma weights_embedding : IsEmbedding (weights (ι := ι)) :=
  ((continuous_width.subtype_mk _).isClosedEmbedding
    (Function.LeftInverse.injective bary_weights)).isEmbedding

lemma weights_bary (w : barycentricSimplex (Set ι)) (h : IsChain (· ⊆ ·) (face w)) :
    weights (bary w) = w := by
  have le (P) : w.val P ≤ (weights (bary w)).val P := by
    by_cases hp : 0 < w.val P
    swap; · exact (le_of_not_gt hp).trans ((weights _).property.1 P)
    let s : Set (Set ι) := {Q | P ⊂ Q}
    have hl : floor P (bary w) ≤ mass w s := by
      rw [floor_le]
      intro i hi
      by_contra hip
      refine (show mass w s < bary w i from hi).not_ge (mass_le w fun Q hiq hq => ?_)
      have hn : ¬ Q ⊆ P := fun h => hip (h hiq)
      exact ⟨(h.total hp hq).resolve_right hn, hn⟩
    have hr : mass w (insert P s) ≤ roof P (bary w) :=
      le_roof.mpr fun i hip => mass_le w fun Q hq _ => by
        rcases hq with rfl|hq
        · exact hip
        · exact hq.1 hip
    refine le_max_of_le_left (le_sub_iff_add_le.mpr ?_)
    exact (add_le_add le_rfl (show (floor P (bary w) : ℝ) ≤ mass w s from hl)).trans
      ((mass_insert w (show P ∉ s from lt_irrefl P)).symm.le.trans hr)
  apply Subtype.ext
  funext P
  refine le_antisymm (le_of_not_gt fun hp => ?_) (le P)
  have h := Finset.sum_lt_sum (fun Q _ => le Q) ⟨P,Finset.mem_univ _,hp⟩
  rw [w.property.2, (weights _).property.2] at h
  exact h.false

/-- Identification of the cube cut model with the order complex. -/
lemma mem_orderComplex {K : Set (Set ι)} {w : barycentricSimplex (Set ι)} :
    w ∈ weights '' realization K ↔ IsChain (· ⊆ ·) (face w) ∧ face w ⊆ K := by
  constructor
  · rintro ⟨x,h,rfl⟩
    rw [face_weights]
    exact ⟨chain x,h⟩
  · rintro ⟨hc,h⟩
    refine ⟨_,?_,weights_bary w hc⟩
    change cuts (bary w) ⊆ K
    rwa [← face_weights, weights_bary w hc]

end Weights

/-! ## Models -/

variable {X Y : Type}

/-- The support in the model detects a color. -/
def Detect (f : X → ι → I) (p : X → Prop) : Prop :=
  ∀ ⦃x y⦄, support (f x) = support (f y) → (p x ↔ p y)

/-- Semialgebraic embedding onto a realization. -/
structure Model (k : Set ℝ) [TopologicalSpace X] [SACoord X] (f : X → ι → I) : Prop where
  emb : IsEmbedding f
  sa : SA k f
  realized : ∃ K, range f = realization K

/-- We can find models respecting any finite semialgebraic coloring of this space. -/
def Tri (k : Set ℝ) (X : Type) [TopologicalSpace X] [SACoord X] : Prop :=
  ∀ {B : Type} [Finite B] (p : B → X → Prop), (∀ b, SA k (p b)) →
    ∃ (ι : Type) (_ : Finite ι) (f : X → ι → I), Model k f ∧ ∀ b, Detect f (p b)

private lemma edge {K : Set (Set ι)} {P Q} (hp : P ∈ K) (hq : Q ∈ K) (h : P ⊆ Q) :
    ∃ g : I → ι → I, Continuous g ∧ (∀ t, g t ∈ realization K) ∧
      support (g 0) = P ∧ (∀ t, 0 < t → support (g t) = Q) := by
  classical
  let g (t : I) (i : ι) := if i ∈ P then 1 else if i ∈ Q then t else 0
  have e (t s) (hs : s < 1) : cut (g t) s = if s < t then Q else P := by
    ext i
    change s < g t i ↔ _
    by_cases hi : i ∈ P
    · split <;> simp [g, hi, hs, h hi]
    by_cases hi' : i ∈ Q <;> by_cases ht : s < t <;>
      simp [g, hi, hi', ht, (zero_le_I s).not_gt]
  refine ⟨g,continuous_pi fun i => ?_,fun t => mem_realization.mpr fun s hs => ?_, ?_, fun t ht => ?_⟩
  · unfold g
    split
    · exact continuous_const
    · split <;> fun_prop
  · rw [e t s hs]
    split <;> assumption
  · rw [support,e 0 0 proper_I,ite_eq_right (lt_irrefl _)]
  · rw [support,e t 0 proper_I, ite_eq_left ht]

namespace Model

variable [TopologicalSpace X] [SACoord X] {f : X → ι → I}

/-- Openness implies upward closure for support-detected colors. -/
lemma upward (m : Model k f) {s : Set X}
    (ho : IsOpen s) (hd : Detect f (· ∈ s)) {x y : X} (h : support (f x) ⊆ support (f y))
    (hx : x ∈ s) : y ∈ s := by
  obtain ⟨U,hU,rfl⟩ := m.emb.isOpen_iff.mp ho
  obtain ⟨K,hK⟩ := m.realized
  have hk (z) : support (f z) ∈ K :=
    (hK ▸ mem_range_self z : f z ∈ realization K) (support_mem _)
  obtain ⟨g,hc,hg,h0,h1⟩ := edge (hk x) (hk y) h
  have hr (t) : g t ∈ range f := hK.symm ▸ hg t
  have hx0 : g 0 ∈ U := by
    obtain ⟨z,hz⟩ := hr 0
    rw [← hz] at h0 ⊢
    exact (hd h0).mpr hx
  have := nhdsGT_neBot_of_exists_gt ⟨_,proper_I⟩
  obtain ⟨t,hU,ht⟩ := ((hc.continuousAt.continuousWithinAt (s := Ioi 0)).eventually
    (hU.mem_nhds hx0)).and self_mem_nhdsWithin |>.exists
  obtain ⟨z,hz⟩ := hr t
  exact (hd ((congrArg support hz).trans (h1 t ht))).mp (show f z ∈ U by rw [hz]; exact hU)


/-- Restrict along a closed embedding with support-detected image. -/
lemma comp (m : Model k f) [TopologicalSpace Y] [SACoord Y] {g : Y → X}
    (hg : IsClosedEmbedding g) (hs : SA k g) (hd : Detect f (· ∈ range g)) : Model k (f ∘ g) := by
  obtain ⟨K,hK⟩ := m.realized
  have hk (x) : cuts (f x) ⊆ K := (hK ▸ mem_range_self x : f x ∈ realization K)
  refine ⟨m.emb.comp hg.isEmbedding, m.sa.comp hs, range (support ∘ f ∘ g), ?_⟩
  apply Subset.antisymm
  · rintro _ ⟨y,rfl⟩ P hp
    have hv := hk (g y) hp
    obtain ⟨_,_,ha,h0,_⟩ := edge hv hv le_rfl
    obtain ⟨x,hx⟩ := hK.symm ▸ ha 0
    rw [← hx] at h0
    have hin : x ∈ range g := by
      by_contra hout
      exact m.upward hg.isClosed_range.isOpen_compl (fun _ _ e => (hd e).not)
        (show support (f x) ⊆ support (f (g y)) by rw [h0]; exact subset_support hp)
        hout (mem_range_self y)
    obtain ⟨z,rfl⟩ := hin
    exact ⟨z,h0⟩
  · intro a h
    have ha : a ∈ range f := by
      rw [hK]
      intro P hp
      obtain ⟨y,rfl⟩ := h hp
      exact hk _ (support_mem _)
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,hy⟩ := h (support_mem _)
    obtain ⟨z,rfl⟩ := (hd hy).mp (mem_range_self y)
    exact ⟨z,rfl⟩

end Model


variable [Finite ι]

/-- Extend Boolean upward hull by min/max interpolation. -/
def capacity (S : Set (Set ι)) (x : ι → I) : I :=
  S.toFinite.toFinset.sup (fun P => roof P x)

@[fun_prop] lemma continuous_capacity (S : Set (Set ι)) : Continuous (capacity S) :=
  .finset_sup_apply (f := roof) fun _ _ => continuous_roof _

@[sadef] lemma sa_capacity (S : Set (Set ι)) : SA k (capacity S) := by unfold capacity; sadef

lemma lt_capacity {S : Set (Set ι)} {x : ι → I} {t : I} (ht : t < 1) :
    t < capacity S x ↔ ∃ P ∈ S, P ⊆ cut x t := by simp [capacity, Finset.lt_sup_iff, lt_roof ht]

/-- Capacity for an open color. -/
lemma Model.exists_capacity [TopologicalSpace X] [SACoord X] {f : X → ι → I}
    (m : Model k f) {s : Set X}
    (ho : IsOpen s) (hd : Detect f (· ∈ s)) :
    ∃ S : Set (Set ι), ∀ x, 0 < capacity S (f x) ↔ x ∈ s := by
  refine ⟨(support ∘ f) '' s, fun x => ?_⟩
  rw [lt_capacity proper_I]
  refine ⟨?_, fun hx => ⟨_,mem_image_of_mem _ hx,le_rfl⟩⟩
  rintro ⟨_,⟨y,hy,rfl⟩,h⟩
  exact m.upward ho hd h hy

end OAI.NumberTheory.Transcendence.Geo.Cut
