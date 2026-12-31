module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cocompact
public import OAI.NumberTheory.Langlands.LatticeModifications.J.Volume
public import OAI.NumberTheory.Langlands.LatticeModifications.Scansion.Orbit
public import OAI.NumberTheory.Langlands.AG.ChowPush
import OAI.NumberTheory.Langlands.AG.PointEq
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Family coefficients: local finiteness
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scansion

open MeasureTheory

open CategoryTheory AG Space
open Classical
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E]

variable {X Y Z : Space k}

def decorate : Option (Space k) → Space k → Space k
  | none => id
  | some T => fun X => X ×ₛ T

def decorMap : (o : Option (Space k)) → (X ⟶ Y) → (decorate o X ⟶ decorate o Y)
  | none, f => f
  | some _, f => prod.map f (𝟙 _)

def forget : (o : Option (Space k)) → (decorate o X ⟶ X)
  | none => 𝟙 X
  | some _ => prod.fst

lemma decor_forget (o) (f : X ⟶ Y) : decorMap o f ≫ forget o = forget o ≫ f := by
  cases o <;> rfl

lemma decor_comp (o) (f : X ⟶ Y) (g : Y ⟶ Z) :
    decorMap o (f ≫ g) = decorMap o f ≫ decorMap o g := by
  cases o <;> rfl

instance (o) (f : X ⟶ Y) [Mono f] : Mono (decorMap o f) where
  right_cancellation := by
    cases o with
    | none => exact fun _ _ h => (cancel_mono f).mp h
    | some T =>
      intro _ u v h
      apply prod.hom_ext
      · exact (cancel_mono f).mp (congrArg (· ≫ forget (some T)) h)
      · exact congrArg (· ≫ (prod.snd : Y ×ₛ T ⟶ T)) h


structure Window (p : ℕ) (k : Type) [Field k] (n : ℕ) (E : Type) where
  σ : Equiv.Perm E
  word : List (Step n E)
  aux : Option (Space k)

/-- To compute the coefficient from radius `a` at a point of radius `b`,
we use the piece of radius `room a b`. -/
def room (a b : ℕ) : ℕ := a+(a+b)
lemma room_ge (a b : ℕ) : b ≤ room a b := by unfold room; omega

namespace Window

variable (F : Window p k n E)

abbrev Group := J p k n F.σ
abbrev part (a : ℕ) := decorate F.aux (bounded p k F.σ F.word a)
abbrev loc := decorate F.aux (marked p k F.σ F.word)

/-- Wrapped to put a local action. -/
def Site := F.loc.Pt

def chart (a : ℕ) : F.part a ⟶ F.loc := decorMap F.aux (bounded.ι ..)
def move (g : F.Group) : F.loc ⟶ F.loc := decorMap F.aux (marked.translate g F.word)
lemma move_one : F.move 1 = 𝟙 _ := by
  simp only [move, marked.translate_one]
  unfold loc
  cases F.aux <;> rfl
lemma move_mul (g h : F.Group) : F.move (g*h) = F.move h ≫ F.move g := by
  simp only [move, marked.translate_mul, decor_comp]


instance (a : ℕ) : Mono (F.chart a) := by unfold chart; infer_instance

instance : MulAction F.Group F.Site where
  smul g := ptMap (F.move g)
  one_smul x := by change ptMap (F.move 1) x = x; erw [move_one, ptMap_id]
  mul_smul g h x := by change ptMap (F.move (g*h)) x = _; erw [move_mul, ptMap_comp]; rfl

def site {a : ℕ} : (F.part a).Pt → F.Site := ptMap (F.chart a)

omit [Finite E] in
lemma injective_site (a : ℕ) : Function.Injective (F.site (a:=a)) := injective_ptMap _

variable {a b : ℕ}

def tr {g : F.Group} (h : g.Allows a b) : F.part a ⟶ F.part b :=
  decorMap F.aux (bounded.translate F.word h)

lemma tr_chart {g : F.Group} (h : g.Allows a b) :
    F.tr h ≫ F.chart b = F.chart a ≫ F.move g := by
  unfold tr chart move
  rw [← decor_comp, bounded.translate_ι, decor_comp]

lemma tr_site {g : F.Group} (h : g.Allows a b) (x : (F.part a).Pt) :
    F.site (ptMap (F.tr h) x) = g • F.site x := by
  change ptMap _ (ptMap _ x) = _
  rw [← ptMap_comp, tr_chart, ptMap_comp]
  rfl

def target (a b : ℕ) (y : (F.part b).Pt) : (F.part (room a b)).Pt :=
  ptMap (F.tr (J.allows_one (room_ge a b))) y

lemma target_site (y : (F.part b).Pt) : F.site (F.target a b y) = F.site y :=
  (F.tr_site _ _).trans (one_smul ..)

omit [Finite E] in
private lemma chart_disc (x : (F.part a).Pt) :
    ptMap (forget F.aux) (ptMap (F.chart a) x) ∈ marked.disc a := by
  rw [← ptMap_comp, chart, decor_forget, ptMap_comp]
  exact ⟨_, rfl⟩

/-- Local finiteness bound. Even an intersection of translated support closures
gives a matching pair of (not necessarily generic) points, so this bound applies. -/
lemma stop {x : (F.part a).Pt} {y : (F.part b).Pt} {g : F.Group}
    (h : g • F.site x = F.site y) : g.gauge.Bounded ((a+b : ℕ) : ℤ) := by
  apply marked.bound_overlap (F.chart_disc x)
  rw [← ptMap_comp (forget _) (marked.translate ..), ← decor_forget, ptMap_comp]
  exact (show ptMap (forget F.aux) (g • F.site x) ∈ marked.disc b from by
    rw [h]; exact F.chart_disc y)

lemma permits {x : (F.part a).Pt} {y : (F.part b).Pt} {g : F.Group}
    (h : g • F.site x = F.site y) : g.Allows a (room a b) :=
  ⟨_, F.stop h, le_rfl⟩

/-- Stabilizer of the bounded marking map (not just its image). -/
def still (a : ℕ) (g : F.Group) : Prop :=
  F.chart a ≫ F.move g = F.chart a

open _root_.Topology

structure Quiet : Prop where
  hush (a : ℕ) : ∀ᶠ g in 𝓝 (1 : F.Group), F.still a g
  box (d : ℕ) : IsCompact {g : F.Group | g.gauge.Bounded (d : ℤ)}


variable {F}

lemma Quiet.near (h : F.Quiet) (a : ℕ) (g : F.Group) :
    ∀ᶠ j in 𝓝 g, F.chart a ≫ F.move j = F.chart a ≫ F.move g := by
  have : Filter.Tendsto (fun j => g⁻¹ * j) (𝓝 g) (𝓝 1) := by
    simpa using (show Continuous fun j => g⁻¹ * j by fun_prop).tendsto g
  filter_upwards [this.eventually (h.hush a)] with j hj
  rw [← mul_inv_cancel_left g j, move_mul, ← Category.assoc, hj]

lemma action_eq {g j : F.Group} (e : F.chart a ≫ F.move j = F.chart a ≫ F.move g)
    (x : (F.part a).Pt) : j • F.site x = g • F.site x := by
  change ptMap (F.move j) (ptMap (F.chart a) x) = ptMap (F.move g) (ptMap _ x)
  rw [← ptMap_comp, ← ptMap_comp, e]

lemma Quiet.occurs (h : F.Quiet) (x : (F.part a).Pt) (y : (F.part b).Pt) :
    IsOpen {g : F.Group | g • F.site x = F.site y} ∧
    IsCompact {g : F.Group | g • F.site x = F.site y} := by
  refine ⟨isOpen_iff_mem_nhds.mpr fun g hg =>
    (h.near a g).mono fun _ e => (action_eq e x).trans hg, ?_⟩
  refine (h.box (a+b)).of_isClosed_subset
    (isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)) (fun _ hg => F.stop hg)
  exact fun g hg => (h.near a g).mono fun _ e ht => hg ((action_eq e x).symm.trans ht)

end OAI.NumberTheory.Langlands.LatticeModifications.Scansion.Window

end

/-!
# Coefficient in a family at a bounded location

`note` and `audible`: kernel as a cycle coefficient in a specified bounded piece, to be
integrated against the translated weight; and the resulting coefficient of an input list.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scansion

open MeasureTheory

open CategoryTheory AG Space
open Classical
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E]

namespace Window

variable (F : Window p k n E)
variable {a b : ℕ}
variable [ChowBM k]

/-- To read in radius `b`: coefficient at `y`, interpreted in radius `room a b`. -/
def note (x : (F.part a).Pt) (y : (F.part b).Pt) (g : F.Group) : ℂ :=
  if h : g.Allows a (room a b) then
    Cy.push (F.tr h) (Cy.gen x) (F.target a b y)
  else 0

variable (μ : Measure F.Group)
variable {W D I : Type*} [AddCommGroup W] [Module ℂ W] [Fintype I]
variable (ρ : F.Group → W → W) (ev : D → W →ₗ[ℂ] ℂ)

/-- MS equality of resulting cycle coefficients tests these numbers.
In particular for `b=a` at one of the input points `x i`. -/
def audible (x : I → (F.part a).Pt) (w : I → W)
    (y : (F.part b).Pt) (d : D) : ℂ :=
  ∑ i, ∫ g, F.note (x i) y g * ev d (ρ g (w i)) ∂μ


variable {F}

section
variable {x : (F.part a).Pt} {y : (F.part b).Pt} {g : F.Group}

omit [ChowBM k] in
lemma hit_iff (h : g.Allows a (room a b)) :
    ptMap (F.tr h) x = F.target a b y ↔ g • F.site x = F.site y := by
  rw [← (F.injective_site _).eq_iff, F.tr_site, F.target_site]

lemma note_of_ne (ne : g • F.site x ≠ F.site y) : F.note x y g = 0 := by
  unfold note
  split
  next h =>
    rw [Cy.push_gen, Finsupp.smul_apply,
      Cy.gen_of_ne (Ne.symm ((hit_iff h).not.mpr ne)), smul_zero, Rat.cast_zero]
  next => rfl

lemma note_hit (eq : g • F.site x = F.site y) :
    F.note x y g = ↑(pushWeight (F.tr (F.permits eq)) x) := by
  rw [note, dite_eq_left (F.permits eq), Cy.push_gen, Finsupp.smul_apply,
    (hit_iff _).mpr eq, Cy.gen_self, smul_eq_mul, mul_one]

lemma note_eq (j) (e : F.chart a ≫ F.move j = F.chart a ≫ F.move g) :
    F.note x y j = F.note x y g := by
  by_cases eq : g • F.site x = F.site y
  · rw [note_hit eq, note_hit ((action_eq e x).trans eq)]
    congr 2
    exact (cancel_mono (F.chart _)).mp (by rw [tr_chart, tr_chart, e])
  · rw [note_of_ne eq, note_of_ne (by rwa [action_eq e x])]

end


lemma Quiet.note_step (h : F.Quiet) (x : (F.part a).Pt) (y : (F.part b).Pt) :
    CompactStep (F.note x y) :=
  ⟨(IsLocallyConstant.iff_eventually_eq _).mpr fun g => (h.near a g).mono fun j => note_eq j,
    HasCompactSupport.of_support_subset_isCompact (h.occurs x y).2
      (fun _ hg => by_contra fun ne => hg (note_of_ne ne))⟩

lemma Quiet.audible_integrable {s : Set (W →ₗ[ℂ] ℂ)} (h : F.Quiet)
    (he : Clear μ ρ ev s)
    (x : (F.part a).Pt) (w : W) (y : (F.part b).Pt) (d : D) :
    Integrable (fun g => F.note x y g * ev d (ρ g w)) μ :=
  (he.calc_chime μ (h.note_step x y) w (he.test d)).1

lemma Quiet.kernel (h : F.Quiet) (a : ℕ) : ClearKernel (F.site (a:=a)) F.note :=
  ⟨h.occurs, h.note_step, fun _ => note_of_ne⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Scansion.Window

end

/-!
# Marked cycle families: cancellation theorem

MS `mark:family`'s equality of resulting cycle coefficients.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scansion

open MeasureTheory

open CategoryTheory AG Space
open Classical
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E]

namespace Window

variable [ChowBM k] (F : Window p k n E) {a b : ℕ}
variable {W D M : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup M] [Module ℂ M]
variable {I : Type*} [Fintype I]

def Covariant (ρ : F.Group → W → W)
    (f : ∀ a, CH (F.part a) →+ (W →ₗ[ℂ] M)) : Prop :=
  ∀ (a b) (g : F.Group) (h : g.Allows a b) (x : CH (F.part a)) (w : W),
    f b (push (F.tr h) x) (ρ g w) = f a x w

structure Ready : Prop extends F.Quiet where
  proper (a : ℕ) : BProper (F.part a).toPt

variable {F}
variable {μ : Measure F.Group} {ρ : F.Group → W → W}
variable {ev : D → W →ₗ[ℂ] ℂ} {s : Set (W →ₗ[ℂ] ℂ)}
variable {f : ∀ a, CH (F.part a) →+ (W →ₗ[ℂ] M)}

variable [BMLaws (Space k)] [CycleAPI k] [Good (pt k)]

omit [Good (pt k)] in
lemma Ready.proper_tr (hr : F.Ready) {g : F.Group} (h : g.Allows a b) : BProper (F.tr h) :=
  BProper.of_comp (g := (F.part b).toPt) (hr.proper a) (hr.proper b).rep


omit [ChowBM k] [BMLaws (Space k)] [CycleAPI k] [Good (pt k)] in
lemma tr_injective {g : F.Group} (h : g.Allows a b) :
    Function.Injective (ptMap (F.tr h)) := by
  intro x y e
  apply F.injective_site
  apply MulAction.injective g
  dsimp only
  rw [← F.tr_site h, ← F.tr_site h, e]

lemma Ready.tr_weight_pos (hr : F.Ready) {g : F.Group} (h : g.Allows a b)
    (x : (F.part a).Pt) :
    0 < pushWeight (F.tr h) x := by
  have : Good (F.part a) := (hr.proper _).rep.source
  have : Good (F.part b) := (hr.proper _).rep.source
  exact pushWeight_pos (hr.proper_tr h) (iDim_eq_of_dimCl (dimCl_of_closedEmbedding
    (.of_continuous_injective_isClosedMap (continuous_ptMap _) (tr_injective h)
      (CycleAPI.closedMap (hr.proper_tr h))) x))

omit [ChowBM k] [BMLaws (Space k)] [CycleAPI k] [Good (pt k)] in
lemma tr_mul {c : ℕ} {i j : F.Group} (hi : i.Allows a b) (hj : j.Allows b c) :
    F.tr (hj.mul hi) = F.tr hi ≫ F.tr hj := by
  rw [← cancel_mono (F.chart c), tr_chart, Category.assoc, tr_chart,
    ← Category.assoc, tr_chart, Category.assoc, move_mul]

lemma Covariant.align (hc : F.Covariant ρ f) (hr : F.Ready)
    (ℓ : M →ₗ[ℂ] ℂ) {x : (F.part a).Pt} {y : (F.part b).Pt}
    (w : W) {g : F.Group} (e : g • F.site x = F.site y) :
    F.note x y g * ℓ (f _ (cl _ (F.target a b y)) (ρ g w)) = ℓ (f a (cl _ x) w) := by
  have : Good (F.part a) := (hr.proper _).rep.source
  have : Good (F.part (room a b)) := (hr.proper _).rep.source
  rw [← hc _ _ g (F.permits e), push_cl (hr.proper_tr _), (hit_iff _).mpr e,
    note_hit e, ← Rat.smul_def]
  let L : CH (F.part (room a b)) →+ ℂ := {
    toFun z := ℓ (f _ z (ρ g w))
    map_zero' := by rw [map_zero, LinearMap.zero_apply,map_zero]
    map_add' := by intro _ _; rw [map_add, LinearMap.add_apply,map_add]
  }
  exact (map_rat_smul L _ _).symm

variable [μ.IsMulRightInvariant]

theorem Covariant.quell (hc : F.Covariant ρ f) (hr : F.Ready)
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] (he : Clear μ ρ ev s)
    (x : I → (F.part a).Pt) (w : I → W)
    (hv : ∀ i d, F.audible μ ρ ev x w (x i) d = 0)
    (ℓ : M →ₗ[ℂ] ℂ) (hs : ∀ v, ℓ ∘ₗ f (room a a) v ∈ s) :
    ℓ (∑ i, f a (cl _ (x i)) (w i)) = 0 := by
  rw [map_sum]
  exact (hr.kernel a).cancel he x w hv _ fun j =>
    ⟨_, hs (cl _ (F.target a a (x j))), fun i _ => hc.align hr ℓ (w i)⟩

theorem Covariant.cancel (hc : F.Covariant ρ f) (hr : F.Ready)
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] (he : Clear μ ρ ev Set.univ)
    (x : I → (F.part a).Pt) (w : I → W)
    (hv : ∀ i d, F.audible μ ρ ev x w (x i) d = 0) :
    ∑ i, f a (cl _ (x i)) (w i) = 0 :=
  (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun ℓ => hc.quell hr he x w hv ℓ (fun _ => trivial)

/-- Elimination by orbits: recover all contributions of an orbit from one aggregate weight.
Its label values are the audible coefficient. -/
theorem Covariant.eliminate (hc : F.Covariant ρ f) (hr : F.Ready)
    (he : Clear μ ρ ev Set.univ)
    (x : I → (F.part a).Pt) (w : I → W) (y : (F.part a).Pt) :
    ∃ v : W, (∀ d, ev d v = F.audible μ ρ ev x w y d) ∧
    f _ (cl _ (F.target a a y)) v =
      (μ.real {g | g • F.site y = F.site y} : ℂ) •
      ∑ i with zone F.Group F.site (x i) = zone F.Group F.site y, f a (cl _ (x i)) (w i) := by
  refine ⟨_, (hr.kernel a).refrain_eval he x w y, ?_⟩
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  rw [map_sub, sub_eq_zero, map_smul, map_sum, Complex.coe_smul]
  exact (hr.kernel a).catchphrase he x w y (ℓ ∘ₗ f _ (cl _ (F.target a a y))) trivial _
    (fun i _ => hc.align hr ℓ (w i))

end OAI.NumberTheory.Langlands.LatticeModifications.Scansion.Window
