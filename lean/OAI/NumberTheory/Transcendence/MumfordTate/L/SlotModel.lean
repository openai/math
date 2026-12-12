module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Slot
public import OAI.NumberTheory.Transcendence.MumfordTate.L.MatSeries
public import OAI.NumberTheory.Transcendence.MumfordTate.L.InstrAction
public import OAI.NumberTheory.Transcendence.MumfordTate.L.ChartsAPI
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Stage
public import OAI.NumberTheory.Transcendence.Shared.MatrixBlocks
public import OAI.NumberTheory.Transcendence.Shared.PowBound
public import OAI.NumberTheory.Transcendence.MatrixApprox.Route

/-!
# Flat model of the script slot (§L.1, L.7)

For any chart set, construct a payload. Pass between de Rham and flat coordinates.
We can also include arbitrary per-sheet bottom shifts in the model:
for good and terminal we will shift by label lifts to manifest the carry phenomenon.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L.Slot
open Curves Compiler Matrix PolyAction MatrixApprox
open scoped Matrix.Norms.Operator Kronecker

section lane

variable {I J K S M : Type} [DecidableEq S]

/-- Block route specified by row. -/
def lane (f : S → S) (A : S → Matrix I J ℂ) : Matrix (S × I) (S × J) ℂ :=
  (route f (fun s => (A s)ᵀ))ᵀ.submatrix (Equiv.prodComm ..) (Equiv.prodComm ..)

lemma lane_apply (f : S → S) (A : S → Matrix I J ℂ) (i j) :
    lane f A i j = if j.1 = f i.1 then A i.1 i.2 j.2 else 0 := rfl

lemma lane_one [DecidableEq I] : lane (S := S) id (fun _ => (1 : Matrix I I ℂ)) = 1 := by
  simp [lane, route_one]
  exact submatrix_one _ Prod.swap_injective

lemma lane_mul [Fintype S] [Fintype J] (f g : S → S) (A : S → Matrix I J ℂ)
    (B : S → Matrix J K ℂ) :
    lane f A * lane g B = lane (g ∘ f) (fun s => A s * B (f s)) := by
  unfold lane
  rw [submatrix_mul_equiv, ← transpose_mul, route_mul]
  simp only [transpose_mul]

lemma lane_kron (f : S → S) (A : S → Matrix I J ℂ) (B : Matrix K M ℂ) :
    lane f A ⊗ₖ B = layout (lane f (fun s => A s ⊗ₖ B)) := by
  ext ⟨⟨s,i⟩,k⟩ ⟨⟨t,j⟩,m⟩
  simp only [kroneckerMap_apply, layout, submatrix_apply, Equiv.prodAssoc_apply, lane_apply]
  split
  · rfl
  · rw [zero_mul]

def laneGL [Fintype S] [Fintype I] [DecidableEq I]
    (f : Equiv.Perm S) (A : S → GL I ℂ) : GL (S × I) ℂ where
  val := lane f (fun s => (A s).val)
  inv := lane f.symm (fun s => (A (f.symm s))⁻¹.val)
  val_inv := by rw [lane_mul]; simp [lane_one]
  inv_val := by rw [lane_mul]; simp [lane_one]

lemma lane_norm [Fintype S] [Fintype I] [Fintype J] (f : S → S)
    {A : S → Matrix I J ℂ} {δ : ℝ} (h : 0 ≤ δ) (ha : ∀ s, ‖A s‖ ≤ δ) :
    ‖lane f A‖ ≤ δ := by
  rw [opNorm_le_iff h]
  rintro ⟨s,i⟩
  rw [Fintype.sum_prod_type_right]
  simpa [lane_apply, apply_ite norm] using (opNorm_le_iff h).mp (ha s) i

lemma lane_both [Fintype S] [Fintype I] [DecidableEq I] (f : Equiv.Perm S)
    {A : S → GL I ℂ} {δ : ℝ} (h : 0 ≤ δ) (ha : ∀ s, BothLE δ (A s)) :
    BothLE δ (laneGL f A) :=
  ⟨lane_norm _ h (fun s => (ha s).1), lane_norm _ h (fun _ => (ha _).2)⟩

end lane

section

variable {F ι : Type} [Fintype F] (d : ℕ)

lemma pull_mem (s : Subring (ι → ℂ)) {M : ι → Matrix F F ℂ} {v : ι → F → ℂ}
    (h : ∀ i j, (fun t => M t i j) ∈ s) (g : ∀ i, (fun t => v t i) ∈ s) (i j) :
    (fun t => pull d (M t) (v t) i j) ∈ s := by
  let A : Matrix F F s := of fun i j => ⟨_,h i j⟩
  let b : F → s := fun i => ⟨_,g i⟩
  have he : (fun t => pull d (M t) (v t) i j) = (pull d A b i j).val := by
    funext t
    exact congrArg (· i j) (map_pull d ((Pi.evalRingHom _ t).comp s.subtype) A b).symm
  rw [he]
  exact Subtype.property _

lemma pull_analytic {M : ℂ → Matrix F F ℂ} {v : ℂ → F → ℂ} {x : ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun t => M t i j) x) (g : ∀ i, AnalyticAt ℂ (fun t => v t i) x)
    (i j) :
    AnalyticAt ℂ (fun t => pull d (M t) (v t) i j) x :=
  pull_mem d {
    carrier := {f | AnalyticAt ℂ f x}
    zero_mem' := analyticAt_const
    one_mem' := analyticAt_const
    add_mem' := AnalyticAt.add
    neg_mem' := AnalyticAt.neg
    mul_mem' := AnalyticAt.mul } h g i j

variable [DecidableEq F]

abbrev pullback (g : AGL F ℂ) := pullGL d g.lin g.offset

lemma pullback_mul (g g' : AGL F ℂ) :
    pullback d (g * g') = pullback d g' * pullback d g :=
  Units.ext (pull_mul d g'.lin.val g'.offset g.lin.val g.offset).symm

end

lemma join_eq {F T α : Type} {u : F → α} {v : T → α} {w : F ⊕ T → α}
    (left : u = w ∘ Sum.inl) (right : v = w ∘ Sum.inr) :
    Sum.elim u v = w := by
  rw [left, right]
  ext (_|_) <;> rfl

lemma dot_split {F T R : Type} [Fintype F] [Fintype T] [Semiring R]
    (r : F ⊕ T → R) (u : F → R) (v : T → R) :
    r ⬝ᵥ Sum.elim u v = r ∘ Sum.inl ⬝ᵥ u + r ∘ Sum.inr ⬝ᵥ v := by
  simp [dotProduct, Fintype.sum_sum_type]

lemma mul_elim {F T R : Type} [Fintype F] [Fintype T] [Semiring R]
    (r : Matrix (F ⊕ T) (F ⊕ T) R) (u : F → R) (v : T → R) :
    (r *ᵥ Sum.elim u v) ∘ Sum.inl = r.toBlocks₁₁ *ᵥ u + r.toBlocks₁₂ *ᵥ v :=
  mulVec_comp_inl ..

variable {T F Sh : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
  {C : Core T F} {n : ℕ} [NeZero n] [Fintype Sh] [DecidableEq Sh]

/-- A choice of data for the script slot, including bottom shifts in flat coordinates. -/
structure Cast (C : Core T F) (n : ℕ) (Sh : Type) [Fintype Sh] [DecidableEq Sh] where
  X : Charts C n Sh
  z : T → ℂ
  l : Sh → F → ℂ

namespace Cast
variable (D : Cast C n Sh) {x : C.plane}

section
omit [NeZero n]

/-- Actual flat coordinates at top and in total. -/
def top := C.P⁻¹.val *ᵥ D.z

def pt (s : Sh) (y : F → ℂ) := Sum.elim (y - D.l s) D.top

lemma pt_injective (s : Sh) : Function.Injective (D.pt s) :=
  fun _ _ h => sub_left_inj.mp (congrArg (· ∘ Sum.inl) h)

/-- Bottom coordinate change, shifted flat → raw. -/
def view (p : πpath C.anchor x) (s : Sh) : AGL F ℂ :=
  ⟨upperGL₁₁ _ (C.A₂₁ p),
   (C.A p).val.toBlocks₁₂ *ᵥ D.top - (C.A p).val.toBlocks₁₁ *ᵥ D.l s⟩

lemma view_pt (p : πpath C.anchor x) (s y) :
    Sum.elim ((D.view p s).act y) D.z = (C.A p).val *ᵥ D.pt s y := by
  apply join_eq
  · rw [pt, mul_elim, mulVec_sub]
    simp only [view, AGL.act, upperGL₁₁_val]
    abel
  · rw [mulVec_comp_inr_of_zero (C.A₂₁ p), C.A₂₂]
    change _ = _ *ᵥ C.P⁻¹.val *ᵥ D.z
    rw [mulVec_mulVec, C.P.mul_inv, one_mulVec]

/-- Change by loop monodromy, in shifted flat coordinates. -/
def change (p : C.Loop) (s : Sh) : AGL F ℂ :=
  ⟨upperGL₁₁ _ (C.MC₂₁ p),
   (C.MC p).val.toBlocks₁₂ *ᵥ D.top - (C.MC p).val.toBlocks₁₁ *ᵥ D.l s + D.l (D.X.move p s)⟩

lemma change_pt (p : C.Loop) (s y) :
    D.pt (D.X.move p s) ((D.change p s).act y) = (C.MC p).val *ᵥ D.pt s y := by
  apply join_eq
  · rw [pt, mul_elim, mulVec_sub, change, AGL.act]
    simp only [upperGL₁₁_val]
    abel
  · rw [mulVec_comp_inr_of_zero (C.MC₂₁ p), C.MC₂₂, one_mulVec]
    rfl

lemma view_trans (p : C.Loop) (q : πpath C.anchor x) (s : Sh) :
    D.view (p.trans q) s = D.view q (D.X.move p s) * D.change p s := by
  apply AGL.ext_act
  intro y
  rw [AGL.act_mul]
  suffices Sum.elim _ D.z = Sum.elim _ D.z from congrArg (· ∘ Sum.inl) this
  rw [← AGL.act, ← AGL.act, view_pt, view_pt, change_pt, mulVec_mulVec, C.A_mon, Units.val_mul]

end

section
omit [NeZero n]
variable (d : ℕ)

def viewer (p : πpath C.anchor x) : GL (Sh × Mon F d) ℂ :=
  laneGL (Equiv.refl _) (fun s => pullback d (D.view p s))

def stage : Stage C.toBase (Sh × Mon F d) where
  mon p := (laneGL (D.X.move p) (fun s => pullback d (D.change p s)))⁻¹
  chart p := (D.viewer d p * (D.X.chart p).kronecker 1)⁻¹

lemma inv_mon (p : C.Loop) :
    ((D.stage d).mon p)⁻¹.val =
      lane (D.X.move p) (fun s => (pullback d (D.change p s)).val) := rfl

lemma viewer_analytic (p : πpath C.anchor x) :
    AnalyticAt ℂ (fun y => (D.viewer d (p.trans (direct x (toU _ y)))).val) (x : ℂ) := by
  refine analyticAt_op_iff.mpr fun i j => ?_
  simp only [viewer, laneGL, lane_apply]
  by_cases h : j.1 = i.1
  · simp only [Equiv.refl_apply, h, ite_true]
    refine pull_analytic _ (fun a b => C.A_analytic p (.inl a) (.inl b)) (v := fun y =>
      (D.view (p.trans (direct x (toU _ y))) i.1).offset) (fun a => ?_) _ _
    refine AnalyticAt.sub
      (Finset.analyticAt_fun_sum Finset.univ (fun b _ =>
        (C.A_analytic p (.inl a) (.inr b)).mul (analyticAt_const (v := D.top b))))
      (Finset.analyticAt_fun_sum Finset.univ (fun b _ =>
        (C.A_analytic p (.inl a) (.inl b)).mul (analyticAt_const (v := D.l i.1 b))))

  · simp only [Equiv.refl_apply, h, ite_false]
    exact analyticAt_const

lemma stage_valid (h : D.X.Valid) : (D.stage d).Valid where
  analytic {x} p i j := by
    have hi : AnalyticAt ℂ (fun y => let q := p.trans (direct _ (toU _ y));
        (D.viewer d q * (D.X.chart q).kronecker 1).val) (x:ℂ) :=
      (D.viewer_analytic d p).op_mul ((analyticAt_op_iff.mpr (h.analytic p)).op_kron analyticAt_const)
    exact hi.op_unit_inv.op_apply i j
  trans p _ q := by
    simp only [stage, ← _root_.mul_inv_rev]
    have w := mkron_mul (D.X.stage.mon p)⁻¹ (D.X.chart q) (1 : GL (Mon F d) ℂ) 1
    rw [mul_one] at w
    rw [_root_.inv_inj, h.chart_trans, ← w, ← mul_assoc, ← mul_assoc, mul_left_inj]
    have hm : ((D.X.stage.mon p)⁻¹.kronecker (1 : GL (Mon F d) ℂ)).val =
        lane (D.X.move p) (fun _ => 1) := by
      ext i j
      change ((D.X.stage.mon p)⁻¹.val _ _ * _) = _
      simp only [h.perm_apply, lane_apply, eq_comm (a := j.1)]
      split
      · rw [one_mul]; rfl
      · rw [zero_mul]
    apply Units.ext
    rw [Units.val_mul, hm, Units.val_mul]
    simp [viewer, laneGL, lane_mul, view_trans, pullback_mul]

end

/-- Affine reading of a mock flat point. -/
def voice (r : F ⊕ T → ℂ) (w : F → ℂ) (z : T → ℂ) (u : ℂ) : Instr F ℂ :=
  ⟨r ∘ Sum.inl, r ∘ Sum.inr ⬝ᵥ z + u, w⟩

omit [DecidableEq F] [DecidableEq T] in
lemma voice_read (r : F ⊕ T → ℂ) (w : F → ℂ) (z : T → ℂ) (u : ℂ) (y) :
    (voice r w z u).read y = r ⬝ᵥ Sum.elim y z + u := by
  rw [dot_split, add_assoc]; rfl

variable (q : ℕ)

def label (s : Sh) : ℂ := pick q (QZ.ofZMod n (D.X.residue s))

/-- Instruction in flat model. -/
def instr (s : Sh) : Instr F ℂ :=
  let r := fun i => (C.R i : ℂ)
  voice r C.W D.top (D.label q s - r ∘ Sum.inl ⬝ᵥ D.l s)

lemma instr_read (s : Sh) (y) :
    (D.instr q s).read y = (fun i => (C.R i : ℂ)) ⬝ᵥ D.pt s y + D.label q s := by
  rw [instr, voice_read, pt, dot_split, dot_split, dotProduct_sub]
  abel

def sheetInstr (p : πpath C.anchor x) (s : Sh) :=
  (D.X.here q p).instr D.z (D.X.residue s)

lemma sheet_read (p : πpath C.anchor x) (s : Sh) (y) :
    (D.sheetInstr q p s).read ((D.view p s).act y) = (D.instr q s).read y := by
  rw [sheetInstr, Station.read_instr, view_pt, dotProduct_mulVec, Charts.here,
    instr_read]
  rw [vecMul_vecMul, Units.inv_mul, vecMul_one]
  rfl

lemma eval_here (p : πpath C.anchor x) (op : Op T F) (a : ℂ) (d e : ℕ) :
    ((D.X.chart p).val ⊗ₖ 1) * (D.X.here q p).mat D.z op a d e =
      lane id (fun s => (D.sheetInstr q p s).mat op a d e) * ((D.X.chart p).val ⊗ₖ 1) := by
  have he (r) :
      (D.X.chart p).val * (D.X.here q p).D r =
        D.X.projector r * (D.X.chart p).val := by
    simp [Charts.here, Charts.along, ← mul_assoc]
  have hl (b : ZMod n → Matrix (PM T F e) (PM T F d) ℂ) :
      lane id (fun s => b (D.X.residue s)) = ∑ r, D.X.projector r ⊗ₖ b r := by
    ext i j
    simp [lane_apply, Matrix.sum_apply, kroneckerMap_apply, Charts.projector,
      diagonal_apply, eq_comm (a := j.1)]
  unfold sheetInstr
  rw [Station.mat, Matrix.mul_sum, hl (fun r => ((D.X.here q p).instr D.z r).mat op a d e), Matrix.sum_mul]
  simp only [← mul_kronecker_mul, he, Matrix.one_mul, Matrix.mul_one]

omit [NeZero n] in
lemma frame_layout (p : πpath C.anchor x) (d : ℕ) (M : Type) [Fintype M] [DecidableEq M] :
    ((D.stage d).chart p)⁻¹.val ⊗ₖ (1 : Matrix M M ℂ) =
      layout (lane id (fun s => (pullback d (D.view p s)).val ⊗ₖ 1) *
        ((D.X.chart p).val ⊗ₖ 1)) := by
  rw [stage, inv_inv, Units.val_mul, layout_mul, layout_tensor_one, ← lane_kron,
    ← mul_kronecker_mul, Matrix.mul_one]
  rfl

variable (sc : Script T F) (a : ℕ → ℂ) (k : ℕ)

def load : Payload C.toBase (St F Sh k) (Mem T F k) where
  stage i := D.stage (width k i)
  model i := layout (lane id (fun s =>
    (D.instr q s).mat (sc.op i) (a i) (width k i) (width k (i+1))))
  station := (D.X.stat q).program D.z sc a k

lemma along (p : πpath C.anchor x) (i) :
    (D.load q sc a k).along i p = (D.X.here q p).steps D.z sc a k i := by
  rw [Payload.along, warped, Matrix.mul_assoc]
  set c := ((D.load q sc a k).stage (i+1)).chart p
  suffices (D.load q sc a k).model i *
        ((((D.load q sc a k).stage i).chart p)⁻¹.val ⊗ₖ 1) =
      (c⁻¹.val ⊗ₖ 1) * (D.X.here q p).steps D.z sc a k i by
    rw [this, ← Matrix.mul_assoc, ← mul_kronecker_mul, Units.mul_inv, Matrix.mul_one, one_kronecker_one, Matrix.one_mul]

  unfold c
  simp only [load, frame_layout, Station.steps, ← layout_mul]
  rw [Matrix.mul_assoc, D.eval_here, ← Matrix.mul_assoc, ← Matrix.mul_assoc, lane_mul, lane_mul]
  congr 3
  funext s
  exact (Instr.equivariant _ _ (width_succ k i).ge (D.sheet_read q p s) rfl).symm

theorem valid (h : D.X.Valid) : (D.load q sc a k).Valid sc.len where
  stage _ _ := D.stage_valid _ h
  cusp i _ := ⟨1,one_pos,fun x _ p hp j l => by
    rw [along]; exact h.cusp_program q p hp ..⟩

end Cast

/-! ## Slow-growth estimates

Bound formulas on a single sheet polynomially in a cap parameter.
These costs can be completely ineffective; they will be paid by arbitrarily
small growth exponents as the jet length tends to infinity.
-/

open Filter

/-- Allowance for small data at a set negligibility parameter. -/
def cap (N : ℝ) (m : ℕ) := Real.exp (m / N)

lemma cap_large {N : ℝ} (hN : 0 < N) (b : ℝ) : ∀ᶠ m in atTop, b ≤ cap N m :=
  (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const hN)).eventually
    (eventually_ge_atTop _)

/-- Fixed powers are swallowed. -/
lemma cap_absorb {L : ℝ} (hL : 0 < L) (d : ℕ) :
    ∀ᶠ N in atTop, ∀ m, cap N m ^ d ≤ cap L m := by
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (d*L)] with N hN h m
  rw [cap, cap, ← Real.exp_nat_mul, Real.exp_le_exp, ← mul_div_assoc, div_le_div_iff₀ hN hL]
  rw [mul_comm _ (m:ℝ), mul_assoc]
  gcongr

/-- Polynomial growth measured in norm. -/
def Slow {ι V : Type*} [Norm V] (B : ι → ℝ) (f : ι → V) :=
  PowBound (fun i => ‖f i‖) B

namespace Slow

variable {ι V U : Type*} {B : ι → ℝ}

lemma const [Norm V] (x : V) : Slow B (fun _ => x) := PowBound.const _

section
variable [SeminormedAddCommGroup V] {f g : ι → V}

lemma of_le (h : ∀ i, ‖f i‖ ≤ B i) : Slow B f :=
  (PowBound.self B).of_le (fun _ => norm_nonneg _) h

lemma add (h : Slow B f) (k : Slow B g) : Slow B (fun i => f i + g i) :=
  (PowBound.add h k).of_le (fun _ => norm_nonneg _) fun _ => norm_add_le ..

lemma neg (h : Slow B f) : Slow B (fun i => -f i) := by simpa [Slow] using h

lemma sub (h : Slow B f) (k : Slow B g) : Slow B (fun i => f i - g i) := by
  simp_rw [sub_eq_add_neg]
  exact h.add k.neg

lemma sum {s : Finset U} {f : ι → U → V}
    (h : ∀ j ∈ s, Slow B (fun i => f i j)) : Slow B (fun i => ∑ j ∈ s, f i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih (fun x hx => h x (by simp [hx])))
end

lemma mul [SeminormedRing V] {f g : ι → V} (h : Slow B f) (k : Slow B g) :
    Slow B (fun i => f i * g i) :=
  (PowBound.mul h k).of_le (fun _ => norm_nonneg _) fun _ => norm_mul_le ..

lemma matrix [Fintype V] [Fintype U] {f : ι → Matrix U V ℂ}
    (h : ∀ a b, Slow B (fun i => f i a b)) : Slow B f := by
  classical
  let c (i : ι) := ∑ a, ∑ b, ‖f i a b‖
  have hc : Slow B c := sum fun a _ => sum fun b _ => by simpa [Slow] using h a b
  refine PowBound.of_le hc (fun _ => norm_nonneg _) (fun i => le_trans ?_ (le_abs_self (c i)))
  exact (opNorm_le_iff (by unfold c; positivity)).mpr fun a =>
    Finset.single_le_sum (f := fun a => ∑ b, ‖f i a b‖) (by intros; positivity) (Finset.mem_univ a)

def ring (B : ι → ℝ) : Subring (ι → ℂ) where
  carrier := {f | Slow B f}
  zero_mem' := const _
  one_mem' := const _
  add_mem' := add
  mul_mem' := mul
  neg_mem' := neg

lemma bound [Norm V] {f : ι → V} (h : Slow B f) :
    ∀ᶠ d : ℕ in atTop, ∀ i, 2 ≤ B i → ‖f i‖ ≤ B i ^ d := PowBound.bound h

end Slow

namespace Slow

variable {ι : Type} {B : ι → ℝ}

lemma pull {M : ι → Matrix F F ℂ} {v : ι → F → ℂ}
    (h : ∀ i j, Slow B (fun t => M t i j)) (g : ∀ i, Slow B (fun t => v t i)) (d : ℕ) :
    Slow B (fun t => L.pull d (M t) (v t)) :=
  matrix (pull_mem _ (ring B) h g)

omit [DecidableEq F] [DecidableEq T] in
lemma instr {I : ι → Instr F ℂ} {a : ι → ℂ}
    (hr : ∀ j, Slow B (fun t => (I t).r j)) (hb : Slow B (fun t => (I t).b))
    (hw : ∀ j, Slow B (fun t => (I t).w j)) (ha : Slow B a)
    (op : Op T F) (d e : ℕ) :
    Slow B (fun t => (I t).mat op (a t) d e) := by
  let b : ring B := ⟨a,ha⟩
  let J : Instr F (ring B) := ⟨fun j => ⟨_,hr j⟩, ⟨_,hb⟩, fun j => ⟨_,hw j⟩⟩
  refine matrix fun i j => ?_
  have h : (fun t => (I t).mat op (a t) d e i j) = (J.mat op b d e i j).val :=
    funext fun t => congrArg (· i j) (J.map_mat op b
      ((Pi.evalRingHom _ t).comp (ring B).subtype) d e).symm
  rw [h]
  exact (J.mat op b d e i j).prop

end Slow

structure Scene (C : Core T F) where
  b : ℝ
  z : T → ℂ
  l : F → ℂ
  a : ℂ
  label : ℂ
  g : GL (F ⊕ T) ℂ
  upper : g.val.toBlocks₂₁ = 0
  hz : ‖z‖ ≤ b
  hl : ‖l‖ ≤ b
  ha : ‖a‖ ≤ b
  hlabel : ‖label‖ ≤ b
  hg : BothLE b g

namespace Scene
variable (s : Scene C)

def top := C.P⁻¹.val *ᵥ s.z

def inst : Instr F ℂ :=
  let r := fun i => (C.R i : ℂ)
  Cast.voice r C.W s.top (s.label - r ∘ Sum.inl ⬝ᵥ s.l)

def view : AGL F ℂ :=
  ⟨upperGL₁₁ _ s.upper, s.g.val.toBlocks₁₂ *ᵥ s.top - s.g.val.toBlocks₁₁ *ᵥ s.l⟩

variable (C)

private lemma topSlow (j) : Slow b (fun s : Scene C => s.top j) :=
  Slow.sum fun i _ => (Slow.const (C.P⁻¹.val j i)).mul
    (.of_le fun s => (norm_le_pi_norm s.z i).trans s.hz)

private lemma lSlow (j) : Slow b (fun s : Scene C => s.l j) :=
  Slow.of_le fun s => (norm_le_pi_norm s.l j).trans s.hl

private lemma matSlow (op : Op T F) (d e : ℕ) :
    Slow b (fun s : Scene C => s.inst.mat op s.a d e) := by
  refine Slow.instr (I := inst (C := C)) (a := a) (B := b) (fun _ => .const _) ?_ (fun _ => .const _)
    (.of_le fun s => s.ha) op d e
  exact (Slow.sum fun j _ => (Slow.const (C.R (.inr j) : ℂ)).mul (topSlow C j)).add
    ((Slow.of_le fun s => s.hlabel).sub
      (Slow.sum fun j _ => (Slow.const (C.R (.inl j) : ℂ)).mul (lSlow C j)))

private lemma viewBound (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ s : Scene C, 2 ≤ s.b → BothLE (s.b ^ n) (pullback d s.view) := by
  have h (i j) : Slow b (fun s : Scene C => s.g.val i j) :=
    .of_le fun s => (entry_le_opNorm ..).trans s.hg.1
  have hi (i j) : Slow b (fun s : Scene C => s.view.lin⁻¹.val i j) := by
    simp only [view, upperGL₁₁_inv_val]
    exact .of_le fun s => (entry_le_opNorm s.g⁻¹.val (.inl i) (.inl j)).trans s.hg.2
  have hv (i) : Slow b (fun s : Scene C => s.view.offset i) :=
    (Slow.sum fun j _ => (h (.inl i) (.inr j)).mul (topSlow C j)).sub
      (Slow.sum fun j _ => (h (.inl i) (.inl j)).mul (lSlow C j))

  have h₁ : Slow b (fun s : Scene C => (pullback d s.view).val) :=
    Slow.pull (fun i j => h (.inl i) (.inl j)) hv d
  have h₂ : Slow b (fun s : Scene C => (pullback d s.view)⁻¹.val) := by
    simp only [pullback, pullGL_inv_val]
    exact Slow.pull hi (fun i => (Slow.sum fun j _ => (hi i j).mul (hv j)).neg) d
  filter_upwards [h₁.bound, h₂.bound] with n h₁' h₂' s hs
  exact ⟨h₁' s hs,h₂' s hs⟩

end Scene

def gauges (physical : Bool) (X : Charts C n Sh) (k : ℕ) : Meters C.toBase (St F Sh k) :=
  if physical then X.phys k else 1

open Curves.Kernel

/-- Chart bound to use at the given cutoff. -/
def Okay (physical : Bool) (d : ℕ) (L b : ℝ) (X : Charts C n Sh) :=
  if physical then X.Tame d else
    ∀ x (p : πpath C.anchor x), Short L ⌈L⌉₊ p → BothLE b (X.chart p)

omit [NeZero n] in
lemma okay_evt (X : Charts C n Sh) (h : X.Valid) (d : ℕ) (L : ℝ) {N : ℝ} (hN : 0 < N) :
    ∀ᶠ m in atTop, Okay false d L (cap N m) X := by
  obtain ⟨b,hb⟩ := h.stage_valid.bounded L ⌈L⌉₊
  filter_upwards [cap_large hN b] with m hm
  intro x p hp
  simpa only [Charts.stage, inv_inv] using (hb x p hp).inv.mono hm

private structure Setup (C : Core T F) (sc : Script T F)
    (k : ℕ) (L b cost : ℝ) : Prop where
  large : 2 ≤ b
  basis : ∀ x (p : πpath C.anchor x), Short L ⌈L⌉₊ p → BothLE b (C.A p)
  viewer : ∀ s : Scene C, s.b = b → ∀ i, i ≤ sc.len →
    BothLE (cost/b) (pullback (width k i) s.view)

  sector : ∀ s : Scene C, s.b = b → ∀ i, i < sc.len →
    ‖s.inst.mat (sc.op i) s.a (width k i) (width k (i+1))‖ ≤ cost

private lemma setup_evt (C : Core T F) (sc : Script T F)
    (k : ℕ) {L : ℝ} (hL : 0 < L) :
    ∀ᶠ N in atTop, ∀ᶠ m in atTop, Setup C sc k L (cap N m) (cap L m) := by
  obtain ⟨c,hc⟩ := C.valid.bounded L ⌈L⌉₊
  obtain ⟨d, hv, hs⟩ := ((eventually_all.mpr (fun i : Fin (sc.len+1) =>
    Scene.viewBound C (width k i))).and (eventually_all.mpr fun i : Fin sc.len =>
    (Scene.matSlow C (sc.op i) (width k i) (width k (i+1 : ℕ))).bound)).exists
  filter_upwards [eventually_gt_atTop 0, cap_absorb hL d, cap_absorb hL (d+1)] with N hN hd hd'
  filter_upwards [cap_large hN 2, cap_large hN c] with m hm hm'
  refine ⟨hm,fun x p hp => (hc x p hp).mono hm', ?_, ?_⟩
  · intro s es i hi
    apply (hv ⟨i,by omega⟩ s (es.symm ▸ hm)).mono
    rw [es, le_div_iff₀ (lt_of_lt_of_le zero_lt_two hm), ← pow_succ]
    exact hd' m
  · intro s es i hi
    apply (hs ⟨i,hi⟩ s (es.symm ▸ hm)).trans
    rw [es]
    exact hd m

/-- All data with slow growth give mild payloads. -/
def Gentle (C : Core T F) (sc : Script T F) (q k : ℕ) (L R N : ℝ) (m : ℕ) : Prop :=
  ∀ {n : ℕ} [NeZero n] {Sh : Type} [Fintype Sh] [DecidableEq Sh] {physical : Bool} {d : ℕ}
    (D : Cast C n Sh), D.X.Valid → Okay physical d L (cap N m) D.X →
    ‖D.z‖ ≤ cap N m → (∀ s, ‖D.l s‖ ≤ cap N m) →
    ∀ a, (∀ i, i < sc.len → ‖a i‖ ≤ cap N m) →
      (D.load q sc a k).Mild sc.len m d R L (gauges physical D.X k)

theorem gentle_evt (C : Core T F) (sc : Script T F) (q k : ℕ)
    {L R : ℝ} (hL : 0 < L) (g : JetGeometry C.toBase R) :
    ∀ᶠ N in atTop, ∀ᶠ m in atTop, Gentle C sc q k L R N m := by
  filter_upwards [setup_evt C sc k hL] with N hN
  filter_upwards [hN] with m hm
  intro n _ Sh _ _ physical d D hX ho hz hl a ha
  let b := cap N m
  have hb : 1 ≤ b := one_le_two.trans hm.large
  have bp : 0 < b := one_pos.trans_le hb
  have cp : 0 ≤ cap L m := (Real.exp_pos _).le
  have hu (s) : ‖D.label q s‖ ≤ b := by
    unfold Cast.label
    rw [Complex.norm_ratCast, ← Real.norm_eq_abs, Rat.norm_cast_real]
    exact (norm_pick_lt_one ..).le.trans hb

  refine ⟨D.valid q sc a k hX, ?_, ?_, ?_⟩
  · cases physical
    · exact .inl rfl
    · exact .inr fun i _ => ⟨hX.phys_moderate ho k i, hX.phys_around g k i⟩
  · intro i hi x p hp
    have hv : BothLE (cap L m / b) (D.viewer (width k i) p) := by
      refine lane_both _ (div_nonneg cp bp.le) ?_
      intro s
      exact hm.viewer
        ⟨b,D.z,D.l s,0,D.label q s,C.A p,C.A₂₁ p,hz,hl s,by simpa using bp.le,hu s,hm.basis x p hp⟩
        rfl i hi
    have h : BothLE b
        (gauges physical D.X k i x * ((D.X.chart p).kronecker 1)⁻¹) := by
      cases physical
      · simp only [gauges, Bool.false_eq_true, ↓reduceIte, Pi.one_apply, one_mul]
        exact ((ho x p hp).kronecker .one).inv.mono (mul_one _).le
      · simp only [gauges, ↓reduceIte, Charts.phys, mkron_inv, mkron_mul, inv_one, mul_one]
        exact ((hX.chart_ratio _ p).kronecker .one).mono (by simpa)
    simp only [Cast.load, Cast.stage, _root_.mul_inv_rev, ← mul_assoc]
    exact (h.mul hv.inv).mono (by rw [mul_div_cancel₀ _ bp.ne']; exact le_rfl)

  · intro i hi
    simp only [Cast.load, layout]
    apply (opNorm_submatrix_le _ _ (Equiv.prodAssoc ..).injective).trans
    refine lane_norm _ cp ?_
    intro s
    exact hm.sector ⟨b,D.z,D.l s,a i,D.label q s,1,
      toBlocks₂₁_one, hz,hl s,ha i hi,hu s,BothLE.one.mono hb⟩ rfl i hi

end OAI.NumberTheory.Transcendence.MumfordTate.L.Slot
