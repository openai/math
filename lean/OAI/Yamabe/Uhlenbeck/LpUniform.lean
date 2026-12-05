module

public import OAI.Yamabe.Uhlenbeck.LpBasic

namespace OAI

/-!
Uniform and interior uniform bounds in Lebesgue spaces.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Yamabe.Uhlenbeck.Estimates

variable {I X E F : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  [NormedAddCommGroup F]

variable {l : Filter I} {μ ν : Measure X} {p q r : ℝ≥0∞}

namespace UniformLpBound

variable {f : I → X → E} {s t : Set X}

lemma mono_ae (h : UniformLpBound l μ p f) {g : I → X → F}
    (le : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖g i x‖ ≤ ‖f i x‖) :
    UniformLpBound l μ p g := by
  obtain ⟨C,h⟩ := h
  exact ⟨C,(h.and le).mono fun _ hi => hi.1.mono_ae hi.2⟩

lemma mono (h : UniformLpBound l μ p f) {g : I → X → F}
    (le : ∀ᶠ i in l, ∀ x, ‖g i x‖ ≤ ‖f i x‖) :
    UniformLpBound l μ p g :=
  h.mono_ae (le.mono fun _ => Eventually.of_forall)

lemma mono_ae' {a : I → X → ℝ} (h : UniformLpBound l μ p a)
    (le : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖f i x‖ ≤ a i x) :
    UniformLpBound l μ p f :=
  h.mono_ae (le.mono fun _ hi => hi.mono fun _ l => l.trans (le_abs_self _))

lemma mono' {a : I → X → ℝ} (h : UniformLpBound l μ p a)
    (le : ∀ᶠ i in l, ∀ x, ‖f i x‖ ≤ a i x) :
    UniformLpBound l μ p f :=
  h.mono_ae' (le.mono fun _ => Eventually.of_forall)

lemma mono_on (h : UniformLpBound l (μ.restrict s) p f) (hs : MeasurableSet s)
    {g : I → X → F} (le : ∀ᶠ i in l, ∀ x ∈ s, ‖g i x‖ ≤ ‖f i x‖) :
    UniformLpBound l (μ.restrict s) p g :=
  h.mono_ae (le.mono fun _ => (ae_restrict_mem hs).mono)

lemma mono_on' {a : I → X → ℝ} (h : UniformLpBound l (μ.restrict s) p a) (hs : MeasurableSet s)
    (le : ∀ᶠ i in l, ∀ x ∈ s, ‖f i x‖ ≤ a i x) :
    UniformLpBound l (μ.restrict s) p f :=
  h.mono_ae' (le.mono fun _ => (ae_restrict_mem hs).mono)

lemma congr (h : UniformLpBound l μ p f) {g : I → X → E} (eq : ∀ᶠ i in l, ∀ x, f i x = g i x) :
    UniformLpBound l μ p g :=
  h.mono (eq.mono fun _ hi x => (congrArg _ (hi x).symm).le)

lemma congr_on (h : UniformLpBound l (μ.restrict s) p f) (hs : MeasurableSet s)
    {g : I → X → E} (eq : ∀ᶠ i in l, ∀ x ∈ s, f i x = g i x) :
    UniformLpBound l (μ.restrict s) p g :=
  h.mono_on hs (eq.mono fun _ hi x hx => (congrArg _ (hi x hx).symm).le)

lemma mono_measure (h : UniformLpBound l μ p f) (le : ν ≤ μ) : UniformLpBound l ν p f := by
  obtain ⟨C,h⟩ := h
  exact ⟨C,h.mono fun _ hi => hi.mono_measure le⟩

lemma restrict (h : UniformLpBound l μ p f) (s : Set X) : UniformLpBound l (μ.restrict s) p f :=
  h.mono_measure Measure.restrict_le_self

lemma subset (h : UniformLpBound l (μ.restrict s) p f) (le : t ⊆ s) : UniformLpBound l
    (μ.restrict t) p f :=
  h.mono_measure (Measure.restrict_mono le le_rfl)

lemma constant (c : X → E) (C : ℝ) (h : LpBound μ p c C) :
    UniformLpBound l μ p (fun _ => c) :=
  ⟨_, .of_forall fun _ => h⟩

lemma zero : UniformLpBound l μ p (fun _ _ => (0:E)) :=
  constant _ _ LpBound.zero

lemma const [IsFiniteMeasure μ] (c : E) : UniformLpBound l μ p (fun _ _ => c) :=
  constant _ _ (LpBound.const c)

lemma const_top (c : E) : UniformLpBound l μ ∞ (fun _ _ => c) :=
  constant _ _ (LpBound.const_top c)

lemma norm (h : UniformLpBound l μ p f) :
    UniformLpBound l μ p (fun i x => ‖f i x‖) := by
  obtain ⟨_,h⟩ := h
  exact ⟨_, h.mono fun _ hi => hi.norm⟩

lemma of_norm (h : UniformLpBound l μ p (fun i x => ‖f i x‖)) :
    UniformLpBound l μ p f := by
  obtain ⟨_,h⟩ := h
  exact ⟨_, h.mono fun _ hi => hi.of_norm⟩

lemma neg (h : UniformLpBound l μ p f) :
    UniformLpBound l μ p (fun i x => -f i x) := by
  obtain ⟨_,h⟩ := h
  exact ⟨_, h.mono fun _ hi => hi.neg⟩

lemma add [Fact (1 ≤ p)] {g : I → X → E} (h : UniformLpBound l μ p f) (k : UniformLpBound l μ p g) :
    UniformLpBound l μ p (fun i x => f i x + g i x) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact ⟨_, (h.and k).mono fun _ hk => hk.1.add hk.2⟩

lemma sub [Fact (1 ≤ p)] {g : I → X → E} (h : UniformLpBound l μ p f) (k : UniformLpBound l μ p g) :
    UniformLpBound l μ p (fun i x => f i x - g i x) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact ⟨_, (h.and k).mono fun _ hk => hk.1.sub hk.2⟩

lemma prod [Fact (1 ≤ p)] {g : I → X → F} (h : UniformLpBound l μ p f) (k : UniformLpBound l μ p g) :
    UniformLpBound l μ p (fun i x => (f i x,g i x)) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact ⟨_, (h.and k).mono fun _ hk => hk.1.prod hk.2⟩

lemma fst {f : I → X → E × F} (h : UniformLpBound l μ p f) :
    UniformLpBound l μ p (fun i x => (f i x).1) := by
  obtain ⟨_,h⟩ := h
  exact ⟨_, h.mono fun _ hi => hi.fst⟩

lemma snd {f : I → X → E × F} (h : UniformLpBound l μ p f) :
    UniformLpBound l μ p (fun i x => (f i x).2) := by
  obtain ⟨_,h⟩ := h
  exact ⟨_, h.mono fun _ hi => hi.snd⟩

lemma apply {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ j, NormedAddCommGroup (E j)] {f : I → X → ∀ j, E j}
    (h : UniformLpBound l μ p f) (j : ι) :
    UniformLpBound l μ p (fun i x => f i x j) := by
  obtain ⟨_,h⟩ := h
  exact ⟨_, h.mono fun _ hi => hi.apply j⟩

lemma mul_norm {g : I → X → F} (h : UniformLpBound l μ p f) (k : UniformLpBound l μ q g)
    [p.HolderTriple q r] :
    UniformLpBound l μ r (fun i x => ‖f i x‖ * ‖g i x‖) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact ⟨_, (h.and k).mono fun _ hk => hk.1.mul_norm hk.2⟩

lemma mul {E : Type*} [NormedRing E] {f g : I → X → E}
    (h : UniformLpBound l μ p f) (k : UniformLpBound l μ q g) [p.HolderTriple q r] :
    UniformLpBound l μ r (fun i x => f i x * g i x) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact ⟨_, (h.and k).mono fun _ hk => hk.1.mul hk.2⟩

lemma smul {K : Type*} [NormedRing K] [MulActionWithZero K E] [IsBoundedSMul K E]
    {g : I → X → K} (h : UniformLpBound l μ p g) (k : UniformLpBound l μ q f) [p.HolderTriple q r] :
    UniformLpBound l μ r (fun i x => g i x • f i x) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact ⟨_, (h.and k).mono fun _ hk => hk.1.smul hk.2⟩

lemma const_mul {E : Type*} [NormedRing E] {f : I → X → E}
    (h : UniformLpBound l μ p f) (c : E) :
    UniformLpBound l μ p (fun i x => c * f i x) := by
  obtain ⟨_,h⟩ := h
  exact ⟨_, h.mono fun _ hi => hi.const_mul c⟩

lemma const_smul {K : Type*} [NormedRing K] [MulActionWithZero K E] [IsBoundedSMul K E]
    (h : UniformLpBound l μ p f) (c : K) :
    UniformLpBound l μ p (fun i x => c • f i x) := by
  obtain ⟨_,h⟩ := h
  exact ⟨_, h.mono fun _ hi => hi.const_smul c⟩

lemma linear [NormedSpace ℝ E] [NormedSpace ℝ F]
    (h : UniformLpBound l μ p f) (A : E →L[ℝ] F) :
    UniformLpBound l μ p (fun i x => A (f i x)) := by
  obtain ⟨_,h⟩ := h
  exact ⟨_, h.mono fun _ hi => hi.linear A⟩

lemma clm_apply [NormedSpace ℝ E] [NormedSpace ℝ F]
    {A : I → X → E →L[ℝ] F} (h : UniformLpBound l μ p A) (k : UniformLpBound l μ q f)
    [p.HolderTriple q r] :
    UniformLpBound l μ r (fun i x => A i x (f i x)) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact ⟨_, (h.and k).mono fun _ hk => hk.1.clm_apply hk.2⟩

lemma weaken [IsFiniteMeasure μ] (h : UniformLpBound l μ p f) (le : q ≤ p) :
    UniformLpBound l μ q f := by
  obtain ⟨_,h⟩ := h
  exact ⟨_, h.mono fun _ hi => hi.weaken le⟩

lemma sum [Fact (1 ≤ p)] {ι : Type*} {f : ι → I → X → E} {s : Finset ι}
    (h : ∀ j ∈ s, UniformLpBound l μ p (f j)) :
    UniformLpBound l μ p (fun i x => ∑ j ∈ s, f j i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma sum_all [Fact (1 ≤ p)] {ι : Type*} [Fintype ι] {f : ι → I → X → E}
    (h : ∀ j, UniformLpBound l μ p (f j)) :
    UniformLpBound l μ p (fun i x => ∑ j, f j i x) :=
  sum fun j _ => h j

lemma pi [Fact (1 ≤ p)] {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] {f : I → X → ∀ i, E i}
    (h : ∀ j, UniformLpBound l μ p (fun i x => f i x j)) :
    UniformLpBound l μ p f :=
  (sum_all fun i => (h i).norm).mono' <| .of_forall fun _ _ =>
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
      fun _ => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ _)

lemma of_bound [IsFiniteMeasure μ] (C : ℝ)
    (le : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖f i x‖ ≤ C) : UniformLpBound l μ p f :=
  (const C).mono_ae' le

lemma of_bound_on [IsFiniteMeasure (μ.restrict s)] (hs : MeasurableSet s) (C : ℝ)
    (le : ∀ᶠ i in l, ∀ x ∈ s, ‖f i x‖ ≤ C) :
    UniformLpBound l (μ.restrict s) p f :=
  (const C).mono_on' hs le

lemma pull {J : Type*} {m : Filter J} {g : J → I} (h : UniformLpBound l μ p f)
    (hg : Tendsto g m l) :
    UniformLpBound m μ p (fun j => f (g j)) := by
  obtain ⟨C,h⟩ := h
  exact ⟨C,hg.eventually h⟩

end UniformLpBound

lemma LpBound.sup [TopologicalSpace X] [μ.IsOpenPosMeasure]
    {s : Set X} {f : X → E} {C : ℝ}
    (h : LpBound (μ.restrict s) ∞ f C) (hs : IsOpen s)
    (hf : ContinuousOn (fun x => ‖f x‖) s) :
    ∀ x ∈ s, ‖f x‖ ≤ C := by
  have ha : (fun x => max ‖f x‖ C) =ᵐ[μ.restrict s] (fun _ => C) :=
    h.ae.mono fun _ => max_eq_right
  have := Measure.eqOn_open_of_ae_eq ha hs (hf.sup continuousOn_const) continuousOn_const
  exact fun x hx => (le_max_left _ _).trans_eq (this hx)

lemma UniformLpBound.sup [TopologicalSpace X] [μ.IsOpenPosMeasure]
    {s : Set X} {f : I → X → E}
    (h : UniformLpBound l (μ.restrict s) ∞ f) (hs : IsOpen s)
    (hf : ∀ᶠ i in l, ContinuousOn (fun x => ‖f i x‖) s) :
    ∃ C, ∀ᶠ i in l, ∀ x ∈ s, ‖f i x‖ ≤ C := by
  obtain ⟨C,h⟩ := h
  exact ⟨C, (h.and hf).mono fun _ hi => hi.1.sup hs hi.2⟩

namespace InteriorLpBound

variable {punc : Bool} {R : ℝ} {f : I → E4 → E}

lemma mono (h : InteriorLpBound l punc R p f) {g : I → E4 → F}
    (le : ∀ᶠ i in l, ∀ x ∈ region punc R, ‖g i x‖ ≤ ‖f i x‖) :
    InteriorLpBound l punc R p g :=
  fun s a b => (h s a b).mono_on (isOpen_region ..).measurableSet
    (le.mono fun _ l x hx => l x (region_mono b.le hx))

lemma mono' {a : I → E4 → ℝ} (h : InteriorLpBound l punc R p a)
    (le : ∀ᶠ i in l, ∀ x ∈ region punc R, ‖f i x‖ ≤ a i x) :
    InteriorLpBound l punc R p f :=
  h.mono (le.mono fun _ hi x hx => (hi x hx).trans (le_abs_self _))

lemma congr (h : InteriorLpBound l punc R p f) {g : I → E4 → E}
    (eq : ∀ᶠ i in l, ∀ x ∈ region punc R, f i x = g i x) :
    InteriorLpBound l punc R p g :=
  h.mono (eq.mono fun _ hi x hx => (congrArg _ (hi x hx).symm).le)

lemma smaller (h : InteriorLpBound l punc R p f) {s : ℝ} (le : s ≤ R) :
    InteriorLpBound l punc s p f :=
  fun _ a b => h _ a (b.trans_le le)

lemma const (c : E) : InteriorLpBound l punc R p (fun _ _ => c) :=
  fun _ _ _ => .const c

lemma of_bound (C : ℝ)
    (le : ∀ᶠ i in l, ∀ x ∈ region punc R, ‖f i x‖ ≤ C) : InteriorLpBound l punc R p f :=
  (const C).mono' le

lemma norm (h : InteriorLpBound l punc R p f) :
    InteriorLpBound l punc R p (fun i x => ‖f i x‖) :=
  fun s a b => (h s a b).norm

lemma of_norm (h : InteriorLpBound l punc R p (fun i x => ‖f i x‖)) :
    InteriorLpBound l punc R p f :=
  fun s a b => (h s a b).of_norm

lemma neg (h : InteriorLpBound l punc R p f) :
    InteriorLpBound l punc R p (fun i x => -f i x) :=
  fun s a b => (h s a b).neg

lemma add [Fact (1 ≤ p)] {g : I → E4 → E} (h : InteriorLpBound l punc R p f)
    (k : InteriorLpBound l punc R p g) :
    InteriorLpBound l punc R p (fun i x => f i x + g i x) :=
  fun s a b => (h s a b).add (k s a b)

lemma sub [Fact (1 ≤ p)] {g : I → E4 → E} (h : InteriorLpBound l punc R p f)
    (k : InteriorLpBound l punc R p g) :
    InteriorLpBound l punc R p (fun i x => f i x - g i x) :=
  fun s a b => (h s a b).sub (k s a b)

lemma prod [Fact (1 ≤ p)] {g : I → E4 → F} (h : InteriorLpBound l punc R p f)
    (k : InteriorLpBound l punc R p g) :
    InteriorLpBound l punc R p (fun i x => (f i x,g i x)) :=
  fun s a b => (h s a b).prod (k s a b)

lemma fst {f : I → E4 → E × F} (h : InteriorLpBound l punc R p f) :
    InteriorLpBound l punc R p (fun i x => (f i x).1) :=
  fun s a b => (h s a b).fst

lemma snd {f : I → E4 → E × F} (h : InteriorLpBound l punc R p f) :
    InteriorLpBound l punc R p (fun i x => (f i x).2) :=
  fun s a b => (h s a b).snd

lemma apply {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ j, NormedAddCommGroup (E j)] {f : I → E4 → ∀ j, E j}
    (h : InteriorLpBound l punc R p f) (j : ι) :
    InteriorLpBound l punc R p (fun i x => f i x j) :=
  fun s a b => (h s a b).apply j

lemma mul_norm {g : I → E4 → F} (h : InteriorLpBound l punc R p f) (k : InteriorLpBound l punc R q g)
    [p.HolderTriple q r] :
    InteriorLpBound l punc R r (fun i x => ‖f i x‖ * ‖g i x‖) :=
  fun s a b => (h s a b).mul_norm (k s a b)

lemma mul {E : Type*} [NormedRing E] {f g : I → E4 → E}
    (h : InteriorLpBound l punc R p f) (k : InteriorLpBound l punc R q g) [p.HolderTriple q r] :
    InteriorLpBound l punc R r (fun i x => f i x * g i x) :=
  fun s a b => (h s a b).mul (k s a b)

lemma smul {K : Type*} [NormedRing K] [MulActionWithZero K E] [IsBoundedSMul K E]
    {g : I → E4 → K} (h : InteriorLpBound l punc R p g) (k : InteriorLpBound l punc R q f) [p.HolderTriple q r] :
    InteriorLpBound l punc R r (fun i x => g i x • f i x) :=
  fun s a b => (h s a b).smul (k s a b)

lemma const_mul {E : Type*} [NormedRing E] {f : I → E4 → E}
    (h : InteriorLpBound l punc R p f) (c : E) :
    InteriorLpBound l punc R p (fun i x => c * f i x) :=
  fun s a b => (h s a b).const_mul c

lemma const_smul {K : Type*} [NormedRing K] [MulActionWithZero K E] [IsBoundedSMul K E]
    (h : InteriorLpBound l punc R p f) (c : K) :
    InteriorLpBound l punc R p (fun i x => c • f i x) :=
  fun s a b => (h s a b).const_smul c

lemma linear [NormedSpace ℝ E] [NormedSpace ℝ F]
    (h : InteriorLpBound l punc R p f) (A : E →L[ℝ] F) :
    InteriorLpBound l punc R p (fun i x => A (f i x)) :=
  fun s a b => (h s a b).linear A

lemma clm_apply [NormedSpace ℝ E] [NormedSpace ℝ F]
    {A : I → E4 → E →L[ℝ] F} (h : InteriorLpBound l punc R p A) (k : InteriorLpBound l punc R q f)
    [p.HolderTriple q r] :
    InteriorLpBound l punc R r (fun i x => A i x (f i x)) :=
  fun s a b => (h s a b).clm_apply (k s a b)

lemma weaken (h : InteriorLpBound l punc R p f) (le : q ≤ p) :
    InteriorLpBound l punc R q f :=
  fun s a b => (h s a b).weaken le

lemma sum [Fact (1 ≤ p)] {ι : Type*} {f : ι → I → E4 → E} {s : Finset ι}
    (h : ∀ j ∈ s, InteriorLpBound l punc R p (f j)) :
    InteriorLpBound l punc R p (fun i x => ∑ j ∈ s, f j i x) :=
  fun s a b => UniformLpBound.sum fun j hj => h j hj s a b

lemma sum_all [Fact (1 ≤ p)] {ι : Type*} [Fintype ι] {f : ι → I → E4 → E}
    (h : ∀ j, InteriorLpBound l punc R p (f j)) :
    InteriorLpBound l punc R p (fun i x => ∑ j, f j i x) :=
  sum fun j _ => h j

lemma pi [Fact (1 ≤ p)] {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] {f : I → E4 → ∀ i, E i}
    (h : ∀ j, InteriorLpBound l punc R p (fun i x => f i x j)) :
    InteriorLpBound l punc R p f :=
  fun s a b => UniformLpBound.pi fun j => h j s a b

lemma pull {J : Type*} {m : Filter J} {g : J → I} (h : InteriorLpBound l punc R p f)
    (hg : Tendsto g m l) :
    InteriorLpBound m punc R p (fun j => f (g j)) :=
  fun s a b => (h s a b).pull hg

lemma sup (h : InteriorLpBound l punc R ∞ f) (s : ℝ) (hs : 0 < s) (hsR : s < R)
    (hf : ∀ᶠ i in l, ContinuousOn (fun x => ‖f i x‖) (region punc R)) :
    ∃ C, ∀ᶠ i in l, ∀ x ∈ region punc s, ‖f i x‖ ≤ C :=
  (h s hs hsR).sup (isOpen_region ..) (hf.mono fun _ hi => hi.mono (region_mono hsR.le))

lemma of_interior_bound
    (h : ∀ s : ℝ, 0 < s → s < R →
      ∃ C, ∀ᶠ i in l, ∀ x ∈ region punc s, ‖f i x‖ ≤ C) :
    InteriorLpBound l punc R p f := by
  intro s hs hsR
  obtain ⟨C,h⟩ := h s hs hsR
  exact UniformLpBound.of_bound_on (isOpen_region ..).measurableSet C h

end InteriorLpBound
end Yamabe.Uhlenbeck.Estimates

end

end OAI
