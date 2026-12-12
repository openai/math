module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DoubleLeakage
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.AmplificationBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.DoubleProof
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.OperatorBounds

/-!
# Leakage of the doubled gate

Proof module. *Arithmetic estimates* H4d. Explicit single-cloud bound with two independent loops.
Use Foil's rectangular leak, LoomGate's double.
Compare `Schanuel.PathCalibration.Displacement` and references there (different leakage,
similar doubling; not directly applicable).

`Bares x y A a` records a register cast of mean leak ≤ `a`, normalized
by **target** dimension. Endomorphism cast composition adds leaks.
For modes we can inject and project with no loss on states with trivial
mode factor; thus a half-width block counts with half weight.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit Filter _root_.Topology Matrix SurfaceEnergy.JetCost
open scoped Kronecker

variable {ι : Type} {W : Env ι} [Sound] [HasCellAction] [Stabilize.{1,1}]
  {X Y Z : ThermalReg W.thermalScale}

namespace Bares

variable {x : LocusState W X} {y : LocusState W Y} {z : LocusState W Z} {A : PMat Y X} {a b : ℝ}

lemma mono (h : Bares x y A a) (l : a ≤ b) : Bares x y A b :=
  ⟨h.src, h.tgt, h.easy, h.bound.trans l⟩

variable (amp : Amp W)
include amp

lemma one (hx : Ample x) : Bares x x 1 0 := by
  refine ⟨hx, hx, Easy.one, ?_⟩
  change sLeak x x (idG : X ⇝ X).mat ≤ _
  rw [amp.gateLeak hx hx idG Easy.one, run_id]
  simp

lemma add (h : Bares x y A a) {B : PMat Y X} (k : Bares x y B b) :
    Bares x y (A + B) (a + b) :=
  ⟨h.src, h.tgt, h.easy.add k.easy, ((amp.rule h.easy h.src h.tgt).add k.easy).trans
    (add_le_add h.bound k.bound)⟩

lemma thenCast (h : Bares x y A a) {B : PMat Z Y} (k : Bares y z B b) :
    Bares x z (fun i => B i * A i) (W.ratio Y.bulk Z.bulk * a + b) :=
  ⟨h.src, k.tgt, k.easy.mul h.easy, ((amp.rule h.easy h.src h.tgt).mul k.tgt k.easy).trans
    (add_le_add (mul_le_mul_of_nonneg_left h.bound k.easy.peer.ratio_pos.le) k.bound)⟩

lemma mul {u v : LocusState W X} {A B : PMat X X}
    (k : Bares u v B b) (h : Bares x u A a) :
    Bares x v (B * A) (b + a) := by
  rw [add_comm]
  simpa only [Pace.ratio_self, one_mul] using! h.thenCast amp k

lemma flight {u : LocusState W X} {A : PMat X X} {n} (hx : Ample x)
    (hb : 0 ≤ b) (trail : Flight x u A n b) : Bares x u A (n * b) := by
  induction trail with
  | refl => exact (one amp hx).mono (by positivity)
  | tail _ h ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_comm]
    exact h.mul amp (ih hx)

end Bares

variable {x : LocusState W X} (amp : Amp W)
include amp

lemma ample_shell (hx : Ample x) (M : ThermalReg W.thermalScale) : Ample (shell x M) :=
  amp.pack hx (amp.ample _)

lemma mode_cast (hx : Ample x) (p : ComparableDims W.thermalScale Y Z) {M : PMat Z Y}
    (h : Fare W.thermalScale M 0) :
    Bares (shell x Y) (shell x Z) (fun i => 1 ⊗ₖ M i) 0 :=
  ⟨ample_shell amp hx _, ample_shell amp hx _,
    (amp.ampEasy (X := Y) (Y := Z) ⟨p, 0, h⟩ X).2,
    (amp.scalar p h hx).trans (max_le le_rfl le_rfl)⟩

omit amp

namespace Half

open CompositeHeights
section
omit [Sound] [HasCellAction] [Stabilize]

section
variable {S T : Type}
local notation "Op" => Matrix (S × T) (S × T) ℂ
local notation "Big" => Matrix (S × Bool × T) (S × Bool × T) ℂ

def block (b c : Bool) (A : Op) : Big :=
  .of fun (x,i,y) (x',j,y') => if i = b ∧ c = j then A (x,y) (x',y') else 0

def inj (b : Bool) [DecidableEq T] : Matrix (Bool × T) T ℂ :=
  (1 : Matrix _ _ ℂ).submatrix id (Prod.mk b)

def pr (b : Bool) [DecidableEq T] : Matrix T (Bool × T) ℂ :=
  (1 : Matrix _ _ ℂ).submatrix (Prod.mk b) id

variable [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

lemma block_factor (b c : Bool) (A : Op) :
    block b c A = ((1 : Matrix S S ℂ) ⊗ₖ inj b) *
      (A * ((1 : Matrix S S ℂ) ⊗ₖ pr c)) := by
  ext ⟨x,i,y⟩ ⟨x',j,y'⟩
  by_cases h : i = b <;> by_cases k : c = j <;>
    simp [block, Matrix.mul_apply, Fintype.sum_prod_type, inj, pr, Matrix.one_apply, h, k]

omit [Fintype S] [Fintype T]

lemma plus (A : Op) :
    stack 1 A 0 1 = 1 + block false true A := by
  ext ⟨x,i,y⟩ ⟨x',j,y'⟩
  cases i <;> cases j <;> simp [stack, block, Matrix.one_apply]

lemma minus (A : Op) :
    stack 1 0 A 1 = 1 + block true false A := by
  ext ⟨x,i,y⟩ ⟨x',j,y'⟩
  cases i <;> cases j <;> simp [stack, block, Matrix.one_apply]

lemma rotate :
    (stack 0 (-1) 1 0 : Big) = block true false 1 + block false true (-1) := by
  ext ⟨x,i,y⟩ ⟨x',j,y'⟩
  cases i <;> cases j <;> simp [stack, block]

end

section
variable {w : ThermalScale ι} (X Y : ThermalReg w)
lemma modes : ComparableDims w (Twin Y) Y := ComparableDims.const_left (w := w) Bool Y.toReg

lemma ratio :
    w.pace.ratio (X ◇ Y).bulk (X ◇ Twin Y).bulk = 1 / 2 := by
  apply tendsto_nhds_unique ((ComparableDims.refl X).prod (modes Y).symm).limit
  refine tendsto_const_nhds.congr fun i => ?_
  rw [eq_div_iff ((X ◇ Twin Y).dim_pos i).ne']
  change 1 / 2 * (X.prod (Twin Y)).dim i = (X.prod Y).dim i
  simp only [Frame.dim_prod]
  change 1 / 2 * (X.dim i * ((Fintype.card Bool : ℝ) * Y.dim i)) = _
  rw [Fintype.card_bool, Nat.cast_ofNat]
  ring

lemma inj_fare (b : Bool) : Fare w (fun i => inj (T := Y i) b) 0 :=
  Fare.one.submatrix (fun _ => Function.injective_id)
    fun _ _ _ h => congrArg Prod.snd h

lemma pr_fare (b : Bool) : Fare w (fun i => pr (T := Y i) b) 0 :=
  Fare.one.submatrix (fun _ _ _ h => congrArg Prod.snd h)
    fun _ => Function.injective_id

/-- Doubling at the level of cast algebra. Shared with WideNockProof. -/
lemma doubled
    (P : (U V : ThermalReg w) → PMat (X ◇ V) (X ◇ U) → ℝ → Prop)
    (one : ∀ U, P U U 1 0)
    (add : ∀ {U A B a b}, P U U A a → P U U B b → P U U (A + B) (a + b))
    (comp : ∀ {U V T A B a b}, P U V A a → P V T B b →
      P U T (fun i => B i * A i) (w.pace.ratio (X ◇ V).bulk (X ◇ T).bulk * a + b))
    (mul : ∀ {U A B a b}, P U U A a → P U U B b → P U U (A * B) (a + b))
    (mode : ∀ {U V : ThermalReg w}, ComparableDims w U V → ∀ {M : PMat V U}, Fare w M 0 →
      P U V (fun i => 1 ⊗ₖ M i) 0)
    (d : DoubleClaim) {A B a b} (hA : P Y Y A a) (hB : P Y Y B b) :
    P (Twin Y) (Twin Y) (fun i => (double (A i) (B i)).val) (a + b / 2) := by
  have neg : P Y Y (-1) 0 := by
    convert mode (ComparableDims.refl Y) Fare.one.neg using 1
    funext i
    change -1 = _
    rw [← one_kronecker_one]
    ext
    simp only [Matrix.neg_apply, Matrix.kroneckerMap_apply, mul_neg]
  have cost (b c : Bool) {M e} (h : P Y Y M e) :
      P (Twin Y) (Twin Y) (fun i => block b c (M i)) (e / 2) := by
    simp_rw [block_factor]
    have l := comp (mode (modes Y) (pr_fare Y c)) h
    have r := mode (modes Y).symm (inj_fare Y b)
    convert comp l r using 1
    rw [mul_zero, zero_add, add_zero, ratio X Y]
    ring
  have h : P Y Y (-B) b := by simpa using mul neg hB
  have p := add (one _) (cost false true hA)
  have q := add (one _) (cost true false h)
  have r := add (cost true false (one Y)) (cost false true neg)
  simp_rw [fun i => (d _ _ _ (A i) (B i)).1, plus, minus, rotate]
  convert mul (mul (mul p q) p) r using 1
  ring

end
end

variable (hx : Ample x) {A B : PMat (X ◇ Y) (X ◇ Y)} {a b : ℝ}
include amp hx

local notation "single" => shell x Y
local notation "both" => shell x (Twin Y)

/-- Doubled gate leakage bound. -/
lemma double_cast (d : DoubleClaim)
    (hA : Bares single single A a) (hB : Bares single single B b) :
    Bares both both (fun i => (double (A i) (B i)).val) (a + b / 2) :=
  doubled X Y (fun U V => Bares (shell x U) (shell x V))
    (fun U => Bares.one amp (ample_shell amp hx U))
    (fun h k => Bares.add amp h k) (fun h k => Bares.thenCast amp h k)
    (Bares.mul amp) (mode_cast amp hx) d hA hB

end Half

open CompositeHeights

section Fare
variable {w : ThermalScale ι} {X Y : ThermalReg w} {A B : PMat (X ◇ Y) (X ◇ Y)}

omit [Sound] [HasCellAction] [Stabilize]
/-- Inverse of the double is bit-swap conjugate to the forward double.
In particular it has exactly the same Fare profile. -/
lemma fare_back {r : ℝ} (h : Fare w (fun i => (double (A i) (B i)).val) r) :
    Fare w (fun i => ((double (A i) (B i))⁻¹).val) r := by
  let s (i : ι) (z : X i × Bool × Y i) := (z.1, !z.2.1, z.2.2)
  have hi (i) : Function.Injective (s i) :=
    Function.Involutive.injective fun z => by simp [s]
  convert h.submatrix hi hi using 1
  funext i
  rw [double_inv_eq,double_eq]
  ext ⟨_,_ | _,_⟩ ⟨_,_ | _,_⟩ <;> rfl

lemma door_double {U : ∀ i, GL ((X ◇ Twin Y) i) ℂ}
    (he : ∀ᶠ i in w.U, U i = double (A i) (B i))
    {r : ℝ} (h : Fare w (fun i => (double (A i) (B i)).val) r) :
    ∃ d : MatrixIso (X ◇ Twin Y) (X ◇ Twin Y),
      d.mat = fun i => (U i).val := by
  refine ⟨⟨fun i => (U i).val, fun i => (U i)⁻¹.val,
    MatrixIso.OK.of_operator_bounds _ _ _ (fun i => (U i).mul_inv) ?_ ?_⟩, rfl⟩
  · obtain ⟨t,ht⟩ := exists_gt r
    refine ⟨t, ?_⟩
    filter_upwards [he,h t ht,fare_back h t ht] with i eq f b
    rw [eq]
    exact ⟨f,b⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [he] with i eq
    simp [eq, det_double]

end Fare

section
include amp
open ShiftedLattice
open scoped Matrix.Norms.L2Operator

lemma Bares.congr {y : LocusState W Y} {A B : PMat Y X} {a}
    (h : Bares x y A a) (e : ∀ᶠ i in W.U, A i = B i) :
    Bares x y B a := by
  have r (c : ℝ) : Fare W (B - A) c := by
    intro s _
    filter_upwards [e] with i hi
    rw [Pi.sub_apply, hi, sub_self, norm_zero]
    positivity
  have k : Easy X Y (B-A) := ⟨h.easy.peer, 0,r 0⟩
  have n : Bares x y (B-A) 0 :=
    ⟨h.src,h.tgt,k,((amp.rule k h.src h.tgt).negligible r).le⟩
  simpa using n.add amp h

lemma Bares.call {a} {g : MatrixIso X X} (h : Bares x x g.mat a) :
    gap (run g x) x ≤ a ∧ gap x (run g x) ≤ a := by
  have s : gap (run g x) x ≤ a :=
    (amp.gateLeak h.src h.tgt g h.easy).ge.trans h.bound
  refine ⟨s,le_trans ?_ s⟩
  rw [← sub_nonpos, gap_sub_gap]
  simp

omit amp [Sound] [HasCellAction] [Stabilize] in
lemma cheap (p : ∀ i, X i ≃ Y i) :
    Easy X Y (MatrixIso.perm p).mat :=
  -- Modified adaptation of a line in IteratedPeriods.TensorRegisterPenalty
  ⟨ComparableDims.of_equiv p, _, Fare.isometry (fun i => by
    rw [MatrixIso.mat_perm, Equiv.pmat_conjTranspose, Equiv.pmat_symm_mul])⟩

lemma Bares.trivial (p : ∀ i, X i ≃ Y i) (hx : Ample x) {y : LocusState W Y} (hy : Ample y) :
    Bares x y (MatrixIso.perm p).mat (dist (run (MatrixIso.perm p) x) y) :=
  ⟨hx,hy,cheap p, (amp.gateLeak hx hy (MatrixIso.perm p) (cheap p)).trans_le (gap_le_dist ..)⟩

lemma Bares.change {u y z : LocusState W X} {A : PMat X X} {a}
    (h : Bares x y A a) (hu : Ample u) (hz : Ample z) :
    Bares u z A (a + dist u x + dist z y) := by
  refine ⟨hu,hz,h.easy,?_⟩
  have k := (amp.rule h.easy hu hz).change h.src h.tgt
  rw [Pace.ratio_self, one_mul] at k
  exact k.trans (add_le_add (add_le_add h.bound (gap_le_dist ..))
    ((gap_le_dist ..).trans_eq (dist_comm _ _)))

/-- Any postprocessed loop equal in the ultrafilter calibrates at
the same state. -/
theorem played_gap {A B : PMat (X ◇ Y) (X ◇ Y)} {a b} (hx : Ample x)
    (hA : Bares (shell x Y) (shell x Y) A a) (hB : Bares (shell x Y) (shell x Y) B b)
    (g : MatrixIso (X ◇ Twin Y) (X ◇ Twin Y))
    (eq : ∀ᶠ i in W.U, g.mat i = (double (A i) (B i)).val) :
    let y := shell x (Twin Y)
    gap (run g y) y ≤ a + b / 2 ∧ gap y (run g y) ≤ a + b / 2 :=
  let h := Half.double_cast amp hx doubleClaim hA hB
  (h.congr amp (eq.mono fun _ e => e.symm)).call amp

end

section
omit [Sound] [HasCellAction] [Stabilize]

private lemma abs_log {R : Type*} [NormedRing R] [NormOneClass R] [Nontrivial R]
    {t r : ℝ} (ht : 0 < t) {U : Rˣ}
    (hu : ‖U.val‖ ≤ Real.exp (r / t))
    (hv : ‖(U⁻¹).val‖ ≤ Real.exp (r / t)) :
    |t * Real.log ‖U.val‖| ≤ r := by
  have n : 0 < ‖U.val‖ := norm_pos_iff.mpr (Units.ne_zero U)
  rw [abs_mul, abs_of_pos ht, mul_comm, ← le_div_iff₀ ht]
  refine abs_le.mpr ⟨?_, (Real.log_le_iff_le_exp n).mpr hu⟩
  rw [Real.le_log_iff_exp_le n, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h := norm_mul_le U.val (U⁻¹).val
  rw [Units.mul_inv, norm_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left hv n.le)

private lemma tolerate {n m ε R a : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m)
    (he : 0 < ε) (hr : 0 < R) (ha : a ≤ (ε / (n + m / 2 + 1)) * R) :
    n * a + m * a / 2 < ε * R := by
  rw [show n * a + m * a / 2 = (n + m / 2) * a by ring]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left ha (by positivity))
  field_simp
  linarith

end

include amp

open ShiftedLattice in
open scoped Matrix.Norms.L2Operator in
private theorem leakageLaw [HasInterchange] : LeakageLaw W where
  mode := ample_shell amp
  relabel {X Y x y A} hx hy h p q := by
    intro B x' y'
    obtain ⟨r,hr⟩ := h.exists_fare
    have k : Easy X Y B := ⟨h.peer, r, hr.reindex q p⟩
    refine ⟨amp.gate hx _, amp.gate hy _, k, h.sLeak_run k _ _ ?_ hx hy⟩
    intro i
    rw [MatrixIso.mat_perm, MatrixIso.mat_perm, Equiv.pmat_mul, Equiv.mul_pmat]
    ext
    simp [B]
  perm hx hy p := ⟨amp.gateLeak hx hy _ (cheap p), .trivial amp p hx hy⟩
  pair {X M x} hx {a} ha {n m A B} hA hB := by
    intro T U V y l
    have hs := ample_shell amp hx M
    have h : Bares y y V (n * a + m * a / 2) :=
      Half.double_cast amp hx doubleClaim (.flight amp hs ha hA) (.flight amp hs ha hB)
    obtain ⟨r,hr⟩ := h.easy.exists_fare
    refine ⟨h, (amp.rule h.easy h.src h.tgt).nonneg, ?_, ?_, ?_, ?_⟩
    · exact fun he hr ha => h.bound.trans_lt
        (tolerate (Nat.cast_nonneg n) (Nat.cast_nonneg m) he hr ha)
    · obtain ⟨s,hs⟩ := exists_gt r
      refine ⟨s, ?_⟩
      filter_upwards [hr s hs, fare_back hr s hs] with i f b
      constructor
      · exact abs_log (U := U i) (W.thermalScale.temp_pos i) f b
      · exact abs_log (U := (U i)⁻¹) (W.thermalScale.temp_pos i) b (by rw [inv_inv]; exact f)
    · exact door_double (U := U) (Eventually.of_forall fun _ => rfl) hr
    · intro d e
      have f : gap (run d y) y = l := by
        change _ = sLeak y y V
        rw [← e]
        exact (amp.gateLeak h.src h.tgt d (e.symm ▸ h.easy)).symm
      refine ⟨by simp, f, ?_⟩
      rw [← f, ← sub_eq_zero, gap_sub_gap]
      simp

omit amp [Sound] [HasCellAction] [Stabilize] in
theorem DoubleLeakage.of_prerequisites : Amplification → HasInterchange → DoubleLeakage := by
  rintro ⟨s,c,t,h⟩ v
  exact ⟨s,c,t,fun W => leakageLaw (h W)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration
