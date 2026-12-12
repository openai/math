module

public import OAI.NumberTheory.Transcendence.Schanuel.Osculation.Commutators
public import OAI.NumberTheory.Transcendence.Schanuel.Osculation.PathTests
public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Frame

/-!
# Filtered tests for differential operators

A test consists of a weighted frame and integral matrices that place finitely
many input vectors into a single row. The tests compare the filtration
degrees of that row on two assignments.

The detector theorem controls the residue of a passing assignment after
increasing the detection order. Successive commutators give an order bound,
and induction on the principal mem_of_connectionWord_mem expresses the detected operator in
the span of bounded-length connection words.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods
open Schanuel.Osculation Schanuel.Specialization
open PowerSeries Matrix

variable {k : IntermediateField ℚ ℂ} {e I I' I'' ι σ : Type}

local notation "A" => PowerSeries k
local notation "B" => PowerSeries ℂ
local notation "liftA" => Schanuel.Osculation.lift

/-! ## Differential order and symbols -/

lemma orderLT_of_logSlopes (p : ℕ) (T : Operator k e)
    (test : ∀ w : List k, w.length = p → iterComm (w.map logSlope) T = 0) :
    T ∈ orderLT p := by
  refine orderLT_extend _ _ _ test fun w _ aux => ?_
  refine mulComm_rich (S := Set.range logSlope)
    (fun x => ⟨_, Set.mem_range_self x, constant_logSlope x⟩)
    _ (by rintro _ ⟨x,rfl⟩; exact aux x) ⟨-1 - logSlope (-1), ?_, ?_, ?_⟩
  · have h := mulComm_add (-1 - logSlope (-1)) (logSlope (-1)) (iterComm w T)
    rw [sub_add_cancel, aux, add_zero] at h
    rw [← h]; simp [mulComm_zero]
  · simp [constant_logSlope]
  · rw [map_sub, coeff_one_logSlope]; norm_num

/-- Connection operators on a projected subspace, with output in Betti
coordinates. -/
structure FramedConnection (k : IntermediateField ℚ ℂ) (e ι : Type) where
  coordinates : Coords k e ι
  sourceProjection : Module.End (PowerSeries k) (e → PowerSeries k)
  toBetti : Module.End B (e → B)

namespace FramedConnection
variable (c : FramedConnection k e ι)

def transportOperator : Module.End B (Operator k e) where
  toFun T := (c.toBetti.restrictScalars ℚ).comp (T.comp (c.sourceProjection.restrictScalars ℚ))
  map_add' T S := by ext; simp
  map_smul' b T := by ext; simp

lemma transportOperator_apply (T : Operator k e) (v) :
    c.transportOperator T v = c.toBetti (T (c.sourceProjection v)) := rfl

lemma iterComm_transportOperator (w) (T : Operator k e) :
    iterComm w (c.transportOperator T) = c.transportOperator (iterComm w T) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [iterComm_cons, ih, iterComm_cons]
    apply LinearMap.ext; intro v
    simp only [mulComm_def, transportOperator_apply, map_smul, map_sub]

/-- A connection word with operators listed from innermost to outermost. -/
def connectionWord (w : List (Option ι)) := c.transportOperator (c.coordinates.wordOp w)

lemma connectionWord_apply (w) (v) :
    c.connectionWord w v = c.toBetti (liftA ∘ c.coordinates.word w.reverse (c.sourceProjection v)) := by
  rw [connectionWord, transportOperator_apply, Coords.wordOp_apply]

lemma connectionWord_orderLT (w) : c.connectionWord w ∈ orderLT (w.length + 1) := by
  intro u l
  rw [connectionWord, iterComm_transportOperator, c.coordinates.wordOp_orderLT w u l, map_zero]

def zerothOrder := c.connectionWord []

lemma zerothOrder_apply (v) :
    c.zerothOrder v = c.toBetti (liftA ∘ (c.sourceProjection v)) := rfl

lemma zerothOrder_smul (a : A) (v) :
    c.zerothOrder (a • v) = liftA a • c.zerothOrder v :=
  (mulComm_zero ..).mp ((orderLT_one _).mp (c.connectionWord_orderLT []) a) v

lemma zerothOrder_eq_zero {v} (h : c.sourceProjection v = 0) : c.zerothOrder v = 0 := by
  change c.toBetti (unit (c.sourceProjection v)) = _
  rw [h, map_zero, map_zero]

variable (C : Submodule B (Operator k e))
  (mulComm_mem : ∀ {T}, T ∈ C → ∀ a : PowerSeries k, mulComm a T ∈ C)
  (det : ∀ T, T ∈ C →
    (∀ (a : PowerSeries k) v, T (a • v) = liftA a • T v) → ∃ f : B, T = f • c.zerothOrder)
include mulComm_mem det

lemma exists_scalar_cancel_iterComm {T} (h : T ∈ C) {p : ℕ} (d : T ∈ orderLT (p+1))
    {w : List (Option ι)} (len : w.length = p) :
    ∃ b : B, iterComm (w.map (coord c.coordinates.z)) (T - b • c.connectionWord w) = 0 := by
  have mem (v) : iterComm v T ∈ C := by
    induction v with
    | nil => exact h
    | cons _ _ ih => exact mulComm_mem ih _
  have top : iterComm (w.map (coord c.coordinates.z)) T ∈ orderLT 1 := top_mem d (by simp [len])
  obtain ⟨f,val⟩ := det (iterComm (w.map (coord c.coordinates.z)) T) (mem _)
    (fun a => (mulComm_zero _ _).mp ((orderLT_one _).mp top a))
  obtain ⟨n,hn,diag⟩ := c.coordinates.wordOp_diag w
  have un : IsUnit (n : B) := by
    rw [isUnit_iff_constantCoeff, map_natCast]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hn)
  obtain ⟨b,hb⟩ := (un.dvd : (n : B) ∣ f)
  refine ⟨b, ?_⟩
  rw [map_sub, map_smul, connectionWord, iterComm_transportOperator, diag, map_nsmul,
    ← Nat.cast_smul_eq_nsmul B, smul_smul, mul_comm, ← hb, sub_eq_zero]
  exact val

/-- Induct on order, clearing the principal symbol on successive coordinate
words. -/
lemma mem_of_connectionWord_mem {m : ℕ} [Finite ι] (R : Submodule B (Operator k e))
    (beam : ∀ w, List.length w ≤ m → c.connectionWord w ∈ C ∧ c.connectionWord w ∈ R)
    (p : ℕ) (small : p ≤ m+1) (T) (d : T ∈ orderLT p) (h : T ∈ C) :
    T ∈ R := by
  induction p generalizing T with
  | zero => rw [(in_zero _).mp d]; exact R.zero_mem
  | succ p ih =>
    let active (T : Operator k e) : Set (List (Option ι)) :=
      {w | w.length = p ∧ iterComm (w.map (coord c.coordinates.z)) T ≠ 0}
    have finite (T) : (active T).Finite :=
      (Set.finite_range (List.ofFn (n := p))).subset (by
        rintro w ⟨wl,-⟩
        rw [← wl]; exact ⟨w.get,List.ofFn_get _⟩)
    revert d h
    refine (measure (fun x => (active x).ncard)).wf.induction
      (C := fun S => S ∈ orderLT (p+1) → S ∈ C → S ∈ R) T ?_
    clear T
    intro T ihT d h
    by_cases zero : active T = ∅
    · apply ih (by omega) T _ h
      exact orderLT_coords c.coordinates T d fun w wl => by
        by_contra ne
        exact (Set.eq_empty_iff_forall_notMem.mp zero) w ⟨wl,ne⟩
    obtain ⟨w,len,ne⟩ := Set.nonempty_iff_ne_empty.mpr zero
    obtain ⟨b,z⟩ := exists_scalar_cancel_iterComm c C (@mulComm_mem) det h d len
    obtain ⟨s,t⟩ := beam w (by omega)
    suffices mem : T - b • c.connectionWord w ∈ R from
      (R.sub_mem_iff_left (R.smul_mem _ t)).mp mem
    refine ihT _ ?_ ((orderLT _).sub_mem d ((orderLT _).smul_mem _ (by simpa [len] using c.connectionWord_orderLT w)))
      (C.sub_mem h (C.smul_mem _ s))
    apply Set.ncard_lt_ncard _ (finite T)
    refine ⟨?_, fun incl => (incl (show w ∈ active T from ⟨len,ne⟩)).2 z⟩
    rintro v ⟨l,nz⟩
    refine ⟨l, fun eq => nz ?_⟩
    by_cases perm : v.Perm w
    · rwa [iterComm_perm (perm.map _)]
    rw [map_sub, map_smul, eq, connectionWord, iterComm_transportOperator, c.coordinates.wordOp_off w v (by omega) perm,
      map_zero, smul_zero, sub_zero]

end FramedConnection

/-! ## Dual filtrations and tests -/

variable [Fintype I] [DecidableEq I]
  [Fintype I'] [DecidableEq I'] [Fintype I''] [DecidableEq I'']

section
variable {R : Type*} [CommRing R]

/-- The rows that annihilate frame columns of degree less than the index. -/
def dualFiltration (F : Frame I R) (p : ℕ) : Submodule R (I → R) where
  carrier := {v | ∀ i, F.degree i < p → (v ᵥ* F.mat) i = 0}
  zero_mem' := by simp
  add_mem' h g i hi := by rw [add_vecMul, Pi.add_apply, h i hi, g i hi, zero_add]
  smul_mem' r _ h i hi := by rw [smul_vecMul, Pi.smul_apply, h i hi, smul_zero]

lemma dualFiltration_antitone (F : Frame I R) : Antitone (dualFiltration F) :=
  fun _ _ h _ hm i hi => hm i (hi.trans_le h)

lemma mem_dualFiltration_of_smul_mem [IsDomain R] {F : Frame I R} {p v} {r : R} (hr : r ≠ 0)
    (h : r • v ∈ dualFiltration F p) : v ∈ dualFiltration F p := by
  intro i hi
  have := h i hi
  rw [smul_vecMul, Pi.smul_apply, smul_eq_mul] at this
  exact (mul_eq_zero.mp this).resolve_left hr

end

/-- The available series frames and integral placements of test vectors. -/
structure FilteredTests (e I : Type) [Fintype I] [DecidableEq I] where
  frames : Set (Frame I B)
  wirings : AddSubgroup (Matrix e I ℤ)

local notation "icast" => Int.castRingHom B

variable [Fintype e]
namespace FilteredTests

variable (b : FilteredTests e I)

/-- Place one test vector in the row specified by an integral matrix. -/
def wireRow (u : e → B) : b.wirings →+ (I → B) where
  toFun M := u ᵥ* M.val.map icast
  map_zero' := by simp
  map_add' M N := by
    change u ᵥ* (M.val + N.val).map icast = _
    rw [Matrix.map_add _ (_root_.map_add _), vecMul_add]

/-- Place the variables in a row via the given wirings. -/
def place (u : σ → e → B) : (σ →₀ b.wirings) →+ (I → B) :=
  Finsupp.liftAddHom fun v => b.wireRow (u v)

lemma place_sum (u : σ → e → B) (W) :
    b.place u W = W.sum fun v M => u v ᵥ* M.val.map icast := rfl

lemma place_single (u : σ → e → B) (v M) :
    b.place u (.single v M) = u v ᵥ* M.val.map icast := by
  rw [place_sum, Finsupp.sum_single_index]; simp

lemma place_mapDomain (u : σ → e → B) (W) (f : σ → σ) :
    b.place u (Finsupp.mapDomain f W) = b.place (u ∘ f) W := by
  rw [place_sum, Finsupp.sum_mapDomain_index]
  · rfl
  · exact fun _ => map_zero (b.wireRow _)
  · exact fun _ => map_add (b.wireRow _)

def placed (W : σ →₀ b.wirings) : (σ → e → B) →ₗ[B] (I → B) where
  toFun u := b.place u W
  map_add' _ _ := by simp [place_sum, Finsupp.sum, add_vecMul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [place_sum, Finsupp.sum, smul_vecMul, Finset.smul_sum]

/-- Every allowed test carries input rows in degree at least `p` to output
rows in degree at least `q`. -/
def Passes (p q : ℕ) (u t : σ → e → B) : Prop :=
  ∀ G ∈ b.frames, ∀ W, b.place u W ∈ dualFiltration G p → b.place t W ∈ dualFiltration G q

/-- A test that places one vector injectively and satisfies the input
filtration condition for every input. -/
def HasInjectiveTest [DecidableEq e] (p : ℕ) (u : σ → e → B) : Prop :=
  ∃ G ∈ b.frames, ∃ (M : b.wirings) (S : Matrix I e ℤ), M.val * S = 1 ∧
    ∀ v, u v ᵥ* M.val.map icast ∈ dualFiltration G p

/-- Controlling outputs on the marked variable. -/
structure ControlsResidues [DecidableEq e] (p q : ℕ) (u : σ → e → B) (mark : σ)
    (J : Submodule ℂ (e → ℂ)) : Prop where
  injectiveTest : b.HasInjectiveTest p u
  zero_residue : ∀ t, b.Passes p (p+1) u t → constant (t mark) = 0
  residue_mem : ∀ t, b.Passes p q u t → constant (t mark) ∈ J

end FilteredTests

variable [DecidableEq e]

/-- Increasing the order by `j` lets the original tests detect every
commutator of length `j`. -/
structure IncreasesOrder (u : (e → A) → e → B)
    (b : FilteredTests e I) (b' : FilteredTests e I') (j : ℕ) : Prop where
  injectiveTest : ∀ p, b.HasInjectiveTest p u → b'.HasInjectiveTest (p+j) u
  pass_lowered : ∀ p q t, b'.Passes (p+j) (q+j) u t → b.Passes p q u t
  pass_original : ∀ p q t, b'.Passes p q u t → b.Passes p q u t
  passes_commutators : ∀ p q (T : Operator k e), b'.Passes (p+j) q u T →
    ∀ w : List k, w.length = j → b.Passes p q u (iterComm (w.map logSlope) T)

lemma IncreasesOrder.zero (u : (e → A) → e → B) (b : FilteredTests e I) : IncreasesOrder u b b 0 :=
  ⟨fun _ => id, fun _ _ _ => id, fun _ _ _ => id, fun _ _ _ h w l => by
    simp only [List.length_eq_zero_iff] at l; subst w; exact h⟩

lemma IncreasesOrder.trans {u : (e → A) → e → B} {b : FilteredTests e I} {b' : FilteredTests e I'}
    {b'' : FilteredTests e I''} {j j' : ℕ}
    (h : IncreasesOrder u b b' j) (g : IncreasesOrder u b' b'' j') :
    IncreasesOrder u b b'' (j+j') where
  injectiveTest p h₀ := by rw [← add_assoc]; exact g.injectiveTest _ (h.injectiveTest _ h₀)
  pass_lowered p q t h₂ := by
    rw [← add_assoc, ← add_assoc] at h₂
    exact h.pass_lowered _ _ _ (g.pass_lowered _ _ _ h₂)
  pass_original _ _ _ h₂ := h.pass_original _ _ _ (g.pass_original _ _ _ h₂)
  passes_commutators p q T h₂ w l := by
    rw [← add_assoc] at h₂
    rw [← List.take_append_drop j w, List.map_append, iterComm_append]
    refine h.passes_commutators _ _ _ (g.passes_commutators _ _ _ h₂ _ ?_) _ ?_ <;> simp [l]

/-! ## Detector criterion -/

/-- Detection hypotheses for the initial tests. The lower filtration step
contains the zeroth-order inputs, while the next step separates all rows.
The high-order tests are satisfied by the prescribed connection words, and
module-linear operators satisfying these tests are scalar multiples of the
zeroth-order operator if they vanish on the kernel of the source projection. -/
structure DetectsOperators (c : FramedConnection k e ι) (κ m : ℕ) (b : FilteredTests e e)
    (highTests : Frame e B → (e → A) → Prop) : Prop where
  one_mem_wirings : 1 ∈ b.wirings
  frames_nonempty : b.frames.Nonempty
  zerothOrder_mem : ∀ G ∈ b.frames, ∀ v, c.zerothOrder v ∈ dualFiltration G κ
  eq_zero_of_forall_mem : ∀ x, (∀ G ∈ b.frames, x ∈ dualFiltration G (κ+1)) → x = 0
  high_test : ∀ G v, highTests G v → G ∈ b.frames ∧ c.zerothOrder v ∈ dualFiltration G (κ+(m+1))
  word_mem : ∀ w, w.length ≤ m →
    ∀ G v, highTests G v → ∀ a : A, c.connectionWord w (a • v) ∈ dualFiltration G (κ+1)
  scalar_of_preserving_tests : ∀ T : Operator k e, (∀ (a : A) v, T (a • v) = liftA a • T v) →
    (∀ v, c.sourceProjection v = 0 → T v = 0) →
    (∀ G v, highTests G v → T v ∈ dualFiltration G (κ+1)) →
    ∃ f : B, T = f • c.zerothOrder

namespace DetectsOperators

variable {c : FramedConnection k e ι} {κ m : ℕ} {b : FilteredTests e e}
  {highTests : Frame e B → (e → PowerSeries k) → Prop}
  (d : DetectsOperators c κ m b highTests)

def singleIdentityWiring (v : σ) : σ →₀ b.wirings :=
  Finsupp.single v ⟨1, d.one_mem_wirings⟩

include d

lemma place_singleIdentityWiring (u : σ → e → B) (v) :
    b.place u (d.singleIdentityWiring v) = u v := by simp [singleIdentityWiring, FilteredTests.place_single]

lemma mem_dualFiltration_of_passes {p : ℕ} {t} (pass : b.Passes p (κ+1) c.zerothOrder t)
    {G} (g : G ∈ b.frames) (v) (h : c.zerothOrder v ∈ dualFiltration G p) :
    t v ∈ dualFiltration G (κ+1) := by
  simpa only [place_singleIdentityWiring] using pass _ g (d.singleIdentityWiring v) (by rwa [place_singleIdentityWiring])

lemma eq_zero_of_passes {t} (pass : b.Passes κ (κ+1) c.zerothOrder t) : t = 0 :=
  funext fun v => d.eq_zero_of_forall_mem _ fun _ g => d.mem_dualFiltration_of_passes pass g v (d.zerothOrder_mem _ g v)

lemma apply_eq_zero_of_sourceProjection_eq_zero {p : ℕ} {t} (pass : b.Passes p (κ+1) c.zerothOrder t)
    (v) (h : c.sourceProjection v = 0) : t v = 0 := by
  refine d.eq_zero_of_forall_mem _ fun G g => d.mem_dualFiltration_of_passes pass g v ?_
  rw [c.zerothOrder_eq_zero h]
  exact Submodule.zero_mem _

lemma exists_operator_of_passes {p : ℕ} {t} (pass : b.Passes p (κ+1) c.zerothOrder t) :
    ∃ T : Operator k e, t = ⇑T := by
  have add (v v') : t (v + v') = t v + t v' := by
    rw [← sub_eq_zero]
    refine d.eq_zero_of_forall_mem _ fun G g => ?_
    simpa only [map_add, map_sub, place_singleIdentityWiring] using pass _ g
      (d.singleIdentityWiring (v+v') - (d.singleIdentityWiring v + d.singleIdentityWiring v')) (by simp [place_singleIdentityWiring])
  let f : (e → A) →+ (e → B) := ⟨⟨t, d.apply_eq_zero_of_sourceProjection_eq_zero pass _ (map_zero _)⟩, add⟩
  exact ⟨{ f with map_smul' := map_rat_smul f }, rfl⟩

omit d in
def admissibleOperators (c : FramedConnection k e ι) (κ : ℕ) (highTests : Frame e B → (e → A) → Prop) :
    Submodule B (Operator k e) where
  carrier := {T | (∀ v, c.sourceProjection v = 0 → T v = 0) ∧
    (∀ G v, highTests G v → ∀ a : A, T (a • v) ∈ dualFiltration G (κ+1))}
  zero_mem' := by simp
  add_mem' h g := ⟨fun v e => by simp [h.1 v e, g.1 v e],
    fun G v e a => Submodule.add_mem _ (h.2 G v e a) (g.2 G v e a)⟩
  smul_mem' r _ h := ⟨fun v e => by simp [h.1 v e],
    fun G v e a => Submodule.smul_mem _ r (h.2 G v e a)⟩

omit d in
lemma mulComm_mem {T} (h : T ∈ admissibleOperators c κ highTests) (a : A) :
    mulComm a T ∈ admissibleOperators c κ highTests := by
  constructor
  · intro v e
    rw [mulComm_def, h.1 v e, h.1 _ (by rw [map_smul, e, smul_zero]), smul_zero, sub_zero]
  · intro G v e s
    rw [mulComm_def, smul_smul]
    exact Submodule.sub_mem _ (h.2 G v e _) (Submodule.smul_mem _ _ (h.2 G v e _))

lemma mem_admissibleOperators_of_passes {T : Operator k e}
    (pass : b.Passes (κ+(m+1)) (κ+1) c.zerothOrder T) : T ∈ admissibleOperators c κ highTests := by
  refine ⟨d.apply_eq_zero_of_sourceProjection_eq_zero pass, fun G v e a => ?_⟩
  obtain ⟨g,h⟩ := d.high_test G v e
  apply d.mem_dualFiltration_of_passes pass g
  rw [c.zerothOrder_smul]
  exact Submodule.smul_mem _ _ h

lemma connectionWord_mem_admissibleOperators (w) (l : w.length ≤ m) : c.connectionWord w ∈ admissibleOperators c κ highTests := by
  refine ⟨fun v e => ?_, d.word_mem w l⟩
  rw [FramedConnection.connectionWord, FramedConnection.transportOperator_apply, e, map_zero, map_zero]

/-- After increasing the order, every passing assignment has its residue in
the specified subspace. -/
theorem controlsResidues [Finite ι] {b' : FilteredTests e I} (g : IncreasesOrder c.zerothOrder b b' (m+1))
    (mark : e → A) (J : Submodule ℂ (e → ℂ))
    (aim : ∀ w, w.length ≤ m → constant (c.connectionWord w mark) ∈ J) :
    b'.ControlsResidues (κ+(m+1)) (κ+1) c.zerothOrder mark J where
  injectiveTest := by
    obtain ⟨G,hG⟩ := d.frames_nonempty
    refine g.injectiveTest _ ⟨G, hG, ⟨1, d.one_mem_wirings⟩, 1, Matrix.one_mul _, fun v => ?_⟩
    simpa using d.zerothOrder_mem G hG v
  zero_residue t pass := by
    have : t = 0 := d.eq_zero_of_passes (g.pass_lowered _ _ _ (by rwa [add_right_comm κ 1]))
    funext i
    simp [this, constant]
  residue_mem t pass := by
    have p := g.pass_original _ _ _ pass
    obtain ⟨T,rfl⟩ := d.exists_operator_of_passes p
    have dep : T ∈ orderLT (m+1) :=
      orderLT_of_logSlopes _ _ fun w l => LinearMap.ext <|
        congrFun (d.eq_zero_of_passes (g.passes_commutators _ _ T pass w l))
    refine c.mem_of_connectionWord_mem (m := m) (admissibleOperators c κ highTests) mulComm_mem ?_ (J.comap (residue mark))
      (fun w l => ⟨d.connectionWord_mem_admissibleOperators w l, aim w l⟩) (m+1) le_rfl T dep (d.mem_admissibleOperators_of_passes p)
    intro S h sm
    exact d.scalar_of_preserving_tests S sm h.1 fun G v e => by simpa only [one_smul] using h.2 G v e 1

end DetectsOperators

end OAI.NumberTheory.Transcendence.IteratedPeriods
