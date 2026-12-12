module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.BorelAffine
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.BorelPartition
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.BorelInvariants
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Instances.Matrix

/-!
# Representing bar cocycles by invariant tensors

We Whitney-interpolate using our partition, get control of growth in the
moving frame from bounds for derivatives, and so can average to a constant in
this frame. A cochain resolution argument shows that the periods of every
Hecke average recover the original cohomology class.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Borel.Reduction

attribute [local implicit_reducible] instTopologicalSpaceMatrix
set_option backward.isDefEq.respectTransparency false

open Matrix hiding mul_inv_rev
open scoped Matrix.Norms.Operator


variable {n S : Type} [Fintype n] [Nonempty n] [DecidableEq n]
  [Fintype S] [Nonempty S]

local instance : IsTopologicalGroup (G n S) :=
  inferInstanceAs (IsTopologicalGroup (A n S)ˣ)

variable {O : Subring (R S)} {M : ℕ}

variable {m : ℕ}

open Borel.Affine Whitney Hecke Filter
open scoped Topology ContDiff

private lemma tensor_fd (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] : FiniteDimensional ℝ (Tensor E m) := by
  let b := Module.finBasis ℂ E
  let L : Tensor E m →ₗ[ℝ] ((Fin m → _) → ℂ) :=
    ⟨⟨fun t v => t (b ∘ v), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine FiniteDimensional.of_injective L fun s t h => ?_
  exact ContinuousAlternatingMap.toAlternatingMap_injective (b.ext_alternating fun _ _ => congrFun h _)

def vol (m : ℕ) : Tensor (Fin m → ℂ) m where
  toAlternatingMap := detRowAlternating
  cont := continuous_id.matrix_det

namespace Seed

variable (s : Seed n O M)

def p (i : Index n O M) (x : Herm n S) : ℂ := s.part i x

lemma fderiv_p {x} (hx : x ∈ cone n S) (i) (z) :
    fderiv ℝ (s.p i) x z = s.dp i x z.val := by
  change fderiv ℝ (Complex.ofRealCLM ∘ s.part i) x z = _
  rw [fderiv_comp _ Complex.ofRealCLM.differentiableAt
    ((s.smooth_part hx _).differentiableAt (by simp)), Complex.ofRealCLM.fderiv, dp_val]
  rfl

def data : Data (Index n O M) (Herm n S) where
  U := cone n S
  p := s.p
  live := s.live
  smooth hx i := Complex.ofRealCLM.contDiff.comp_contDiffAt _ (s.smooth_part hx i)
  compact := s.live_compact
  zero _ hi := by simp [p,s.part_zero hi]
  dzero hx hi := ContinuousLinearMap.ext fun z => by rw [fderiv_p s hx, dp_zero s hi]; rfl
  sum hx _ hi := by simp [p,←Complex.ofReal_sum,s.part_sum hx hi]
  dsum hx _ hi := ContinuousLinearMap.ext fun z => by
    rw [_root_.sum_apply]
    simp only [s.fderiv_p hx, ← _root_.sum_apply, s.dp_sum hx hi]
    rfl

def column (u : Fin (m+1) → Index n O M) (g : G n S) :
    A n S →L[ℂ] (Fin m → ℂ) :=
  ContinuousLinearMap.pi fun i => (s.dp (u i.succ) (base g)).comp (twist g)

lemma continuous_column (u : Fin (m+1) → Index n O M) :
    Continuous (s.column u) := by
  rw [continuous_clm_apply]
  intro y
  exact continuous_pi fun i => ((s.dp_cont _).comp_continuous continuous_base base_mem).clm_apply
    (continuous_twist.clm_apply continuous_const)

def piece (u : Fin (m+1) → Index n O M) (g : G n S) : Tensor (A n S) m :=
  s.p (u 0) (base g) • (vol m).compContinuousLinearMap (s.column u g)

omit [Nonempty n] [Nonempty S] in
lemma piece_apply (u : Fin (m+1) → Index n O M) (g) (z) :
    s.piece u g z = s.p (u 0) (base g) *
      (Matrix.of fun i j => s.dp (u (Fin.succ i)) (base g) (twist g (z j))).det := by
  rw [← Matrix.det_transpose]; rfl

lemma continuous_piece (u : Fin (m+1) → Index n O M) :
    Continuous (s.piece u) := by
  unfold piece
  refine Continuous.smul (f := fun g => s.p (u 0) (base g))
    (g := fun g => (vol m).compContinuousLinearMap (s.column u g)) ?_ ?_
  · exact continuous_iff_continuousAt.mpr fun g =>
      (s.data.smooth (base_mem g) _).continuousAt.comp continuous_base.continuousAt
  · have h := (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM
      (ι := Fin m) (G := ℂ)).comp (s.continuous_column u)
    exact h.eval_const (vol m)

lemma piece_move (u : Fin (m+1) → Index n O M) (g) (z : Fin m → Herm n S) :
    s.data.weight u (base g) z =
      s.piece u g (fun i => twist g⁻¹ (z i).val) := by
  simp only [piece_apply, Data.weight, data, jac, Function.comp_def, fderiv_p s (base_mem g),
    ← twist_mul, inv_mul_cancel, twist_one]

omit [Nonempty n] [Nonempty S] in
lemma piece_zero (u : Fin (m+1) → Index n O M) (g) (j) (h : u j ∉ s.live (base g)) :
    s.piece u g = 0 := by
  ext z
  rw [piece_apply]
  cases j using Fin.cases with
  | zero => rw [p, s.part_zero h, Complex.ofReal_zero, zero_mul]; rfl
  | succ j =>
    refine mul_eq_zero_of_right _ (Matrix.det_eq_zero_of_row_eq_zero j fun i => ?_)
    simp [s.dp_zero h]

lemma piece_turn (u : Fin (m+1) → Index n O M) (g) (γ : Gamma n O) :
    s.piece u (g * incl n O γ) = s.piece (turn γ ∘ u) g := by
  ext z
  simp only [piece_apply, base_mul, p, part_turn, Function.comp_apply, twist_mul,
    ← ContinuousLinearMap.comp_apply (s.dp _ _) (twist (incl n O γ)),
    s.dp_turn _ _ (base_mem g)]

omit [Nonempty n] [Nonempty S] in
lemma piece_left (u : Fin (m+1) → Index n O M) (g h)
    (e : base h = base 1) (z) :
    s.piece u (h * g) z = s.piece u g (fun i => twist h (z i)) := by
  have t : base (h*g) = base g := by rw [base_mul, e, ← base_mul, one_mul]
  simp only [piece_apply, t, twist_mul]

variable (m) in
lemma piece_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i : Index n O M, ∀ g ∈ patch s.K i, ∀ u : Fin (m+1) → Index n O M,
      ‖s.piece u g‖ ≤ B * i.2.height^m := by
  obtain ⟨C,hC,b⟩ := s.dp_bound
  refine ⟨‖vol m‖ * C^m, by positivity, fun i g hg u => ?_⟩
  have pos := mul_nonneg hC i.2.height_pos.le
  have bd : ‖s.column u g‖ ≤ C * i.2.height := by
    refine ContinuousLinearMap.opNorm_le_bound _ pos fun a =>
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    let f := (s.dp (u j.succ) (base g)).comp (twist g)
    exact (f.le_opNorm a).trans (mul_le_mul_of_nonneg_right (b _ g hg _) (norm_nonneg _))
  rw [piece, norm_smul, p, Complex.norm_real]
  refine (mul_le_of_le_one_left (norm_nonneg _) (s.part_norm (base_mem g) _)).trans ?_
  apply ((vol m).norm_compContinuousLinearMap_le _).trans
  rw [Fintype.card_fin, mul_assoc, ← mul_pow]
  gcongr

/-- Whitney interpolation, in the moving frame. -/
def interp (c : Co (Global n O) m) (g : G n S) : Tensor (A n S) m :=
  ∑' u, c (s.tag ∘ u) • s.piece u g

variable (c : Co (Global n O) m)

omit [Nonempty n] [Nonempty S] in
lemma interp_sum (g : G n S) {T : Finset (Index n O M)} (h : s.live (base g) ⊆ T) :
    s.interp c g = ∑ u ∈ box _ T, c (s.tag ∘ u) • s.piece u g := by
  refine tsum_eq_sum fun u hu => ?_
  obtain ⟨j,hj⟩ := not_forall.mp (mem_box.not.mp hu)
  rw [s.piece_zero _ _ j (mt (@h _) hj)]
  exact smul_zero (c (s.tag ∘ u)) (A := Tensor (A n S) m)

lemma interp_continuous : Continuous (s.interp c) := by
  refine continuous_iff_continuousAt.mpr fun g => ?_
  let T := (s.live_finite (base_mem g)).toFinset
  have hc : Continuous fun x => ∑ u ∈ box _ T, c (s.tag ∘ u) • s.piece u x :=
    continuous_finsetSum _ fun u _ => (s.continuous_piece u).const_smul (c (s.tag ∘ u))
  refine hc.continuousAt.congr ?_
  filter_upwards [continuous_base.continuousAt.eventually (s.live_near (base_mem g))] with x sub
  exact (s.interp_sum c _ (by simpa [T])).symm

lemma interp_move (g) (z) :
    s.data.form (pre s.tag c) (base g) z =
      s.interp c g (fun i => twist g⁻¹ (z i).val) := by
  have f := s.live_finite (base_mem g)
  have h := f.coe_toFinset.symm.subset
  rw [s.data.form_sum _ (base_mem g) h, s.interp_sum _ _ h]
  simp [piece_move, pre]

lemma interp_turn (g) (γ : Gamma n O) :
    s.interp c (g * incl n O γ) = s.interp (translate γ.val c) g := by
  let e := Equiv.arrowCongr (Equiv.refl (Fin (m+1))) (turn (M := M) γ)
  unfold interp
  rw [← e.tsum_eq (fun u => translate γ.val c (s.tag ∘ u) • s.piece u g)]
  refine tsum_congr fun u => ?_
  rw [piece_turn]
  have eq : translate γ.val c (s.tag ∘ e u) = c (s.tag ∘ u) :=
    congrArg c (funext fun i => by
      change s.tag (turn γ (u i)) * _ = _
      rw [tag_turn, inv_mul_cancel_right]; rfl)
  rw [eq]; rfl

lemma interp_left (g h) (e : base h = base 1) (z) :
    s.interp c (h * g) z = s.interp c g (fun i => twist h (z i)) := by
  have sub := (s.live_finite (base_mem g)).coe_toFinset.symm.subset
  have t : base (h*g) = base g := by rw [base_mul, e, ← base_mul, one_mul]
  rw [s.interp_sum c g sub, s.interp_sum c (h*g) (by rw [t]; exact sub)]
  simp [piece_left _ _ _ _ e]

lemma interp_bound (hc : Invariant c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i : Index n O M, ∀ g ∈ patch s.K i,
      ‖s.interp c g‖ ≤ B * i.2.height^m := by
  obtain ⟨B,hB,b⟩ := s.piece_bound m
  obtain ⟨C,hC,l⟩ := s.cocycle_bound c (fun _ g => congrFun (hc g) _)
  obtain ⟨N,hN⟩ := s.live_card
  refine ⟨(N:ℝ)^(m+1) * (C * B), by positivity, fun i g hg => ?_⟩
  have f := s.live_finite (base_mem g)
  rw [s.interp_sum _ _ f.coe_toFinset.symm.subset]
  have t : f.toFinset.card ≤ N := by
    rw [← Nat.cast_le (α := ℕ∞), ← f.encard_eq_coe_toFinset_card]
    exact hN _ (base_mem g)
  rw [mul_assoc, mul_assoc]
  refine (norm_sum_le_of_le (n := fun _ => C * (B * i.2.height^m)) _ ?_).trans ?_
  · intro u hu
    rw [norm_smul]
    exact mul_le_mul (l _ (base_mem g) u (fun j => f.mem_toFinset.mp (mem_box.mp hu j)))
      (b i g hg _) (norm_nonneg _) hC
  · rw [Finset.sum_const, card_box, nsmul_eq_mul, Nat.cast_pow]
    have := i.2.height_pos
    gcongr

variable (C : Correspondence (Gamma n O))

def avg : C(G n S, Tensor (A n S) m) :=
  C.av (incl n O) ⟨s.interp c, s.interp_continuous c⟩

lemma avg_apply (g) (z) :
    s.avg c C g z = ∑ i, (C.weight:ℂ) * s.interp c (g * incl n O (C.t i)) z := by
  rw [avg, Correspondence.av_apply]
  simp

lemma avg_left (g h) (e : base h = base 1) (z) :
    s.avg c C (h * g) z = s.avg c C g (fun i => twist h (z i)) := by
  simp only [avg_apply, mul_assoc, interp_left _ _ _ _ e]

lemma exists_avg_constant (hc : Invariant c) (size : 2 * (2*m + 1) ≤ Fintype.card n) :
    ∃ t, Sliding t ∧ ContinuousMap.const _ t ∈ closure (Set.range (s.avg c)) := by
  have := tensor_fd (A n S) (m := m)
  obtain ⟨_,b,l⟩ := s.interp_bound c hc
  have per : Periodic (incl n O) (Gamma n O) (s.interp c) :=
    fun g γ => by rw [interp_turn, hc _]
  obtain ⟨t,ht⟩ := patch_averaging s.good s.pos s.compact s.cover size
    ⟨_,s.interp_continuous c⟩ per b l
  refine ⟨t, sliding_of_unitary t (fun u hu z => ?_),ht⟩
  let h : G n S := ⟨u,star u,hu.2,hu.1⟩
  have e : base h = base 1 := Subtype.ext (by simpa [h,base] using hu.1)
  have cl : IsClosed {f : C(G n S, Tensor (A n S) m) |
      f 1 (fun i => twist h (z i)) = f (h * 1) z} :=
    isClosed_eq ((continuous_eval_const _).eval_const _) ((continuous_eval_const _).eval_const _)
  exact closure_minimal (Set.range_subset_iff.mpr fun C => (s.avg_left c C _ _ e z).symm)
    cl ht

end Seed

/-! ## Periods -/

abbrev Sections (n S : Type) [Fintype n] [DecidableEq n] [Fintype S] (m : ℕ) :=
  C(G n S, Tensor (A n S) m)

omit [Nonempty n] [Nonempty S] in
lemma exists_lift :
    ∃ f : Herm n S → G n S, ContinuousOn f (cone n S) ∧ ∀ x ∈ cone n S, base (f x) = x := by
  classical
  obtain ⟨f,hf,e⟩ := cone_lift (n := n) (S := S)
  refine ⟨fun x => if h : x ∈ cone n S then f ⟨x,h⟩ else 1,
    continuousOn_iff_continuous_domRestrict.mpr ?_, fun x hx => by simp [hx,e]⟩
  simpa [Set.domRestrict] using hf

def unitLift : Herm n S → G n S := exists_lift.choose

omit [Nonempty n] [Nonempty S] in
lemma lift_cont : ContinuousOn (unitLift (n := n) (S := S)) (cone n S) :=
  exists_lift.choose_spec.1

omit [Nonempty n] [Nonempty S] in
lemma lift_base {x} (hx : x ∈ cone n S) : base (unitLift x) = x :=
  exists_lift.choose_spec.2 x hx

def realize (f : Sections n S m) (x : Herm n S) (z : Fin m → Herm n S) : ℂ :=
  f (unitLift x) (fun i => twist (unitLift x)⁻¹ (z i).val)

omit [Nonempty n] [Nonempty S] in
lemma realize_cont {P : Type*} [TopologicalSpace P] {f : P → Sections n S m}
    {x : P → Herm n S} (hf : Continuous f) (hx : Continuous x)
    (h : ∀ p, x p ∈ cone n S) (z) :
    Continuous (fun p => realize (f p) (x p) z) := by
  have : LocallyCompactSpace (G n S) := lc
  have g := lift_cont.comp_continuous hx h
  refine (hf.eval g).eval ?_
  exact continuous_pi fun i => (continuous_twist.comp g.inv).eval_const _

omit [Nonempty n] [Nonempty S] in
lemma realize_contOn (f : Sections n S m) (z) :
    ContinuousOn (fun x => realize f x z) (cone n S) :=
  continuousOn_iff_continuous_domRestrict.mpr
    (realize_cont continuous_const continuous_subtype_val (fun x => x.property) z)

/-- Period on a tuple simplex. -/
def period (f : Sections n S m) : Co (G n S) m :=
  fun v => int (base ∘ v) (realize f)

omit [Nonempty n] [Nonempty S] in
lemma region_base (v : Fin (m+1) → G n S) :
    region (base ∘ v) ⊆ cone n S :=
  region_subset_convex _ convex_cone fun _ => base_mem _

omit [Nonempty n] [Nonempty S] in
lemma period_cont : Continuous (period (n := n) (S := S) (m := m)) :=
  continuous_pi fun v => continuous_int _ fun z =>
    realize_cont continuous_fst (continuous_subtype_val.comp continuous_snd)
      (fun p => region_base v p.2.property) z

omit [Nonempty n] [Nonempty S] in
lemma period_add (f g : Sections n S m) :
    period (f+g) = period f + period g :=
  funext fun v => int_add _ (fun z => (realize_contOn f z).mono (region_base v))
    (fun z => (realize_contOn g z).mono (region_base v))

omit [Nonempty n] [Nonempty S] in
lemma period_smul (a : ℂ) (f : Sections n S m) :
    period (a • f) = a • period f :=
  funext fun _ => int_const_mul _ a (realize f)

def periods : Tensor (A n S) m →ₗ[ℂ] Co (G n S) m where
  toFun t := period (ContinuousMap.const _ t)
  map_add' s t := period_add (ContinuousMap.const _ s) (ContinuousMap.const _ t)
  map_smul' a t := period_smul a (ContinuousMap.const _ t)

variable {t : Tensor (A n S) m}

omit [Nonempty n] [Nonempty S] in
private lemma eval_twist (ht : Sliding t) (g) (z : Fin m → A n S) :
    t (fun i => twist (g : G n S)⁻¹ (z i)) =
      t (fun i => (star g * g)⁻¹.val * z i) := by
  rw [mul_inv_rev]
  simp only [Units.val_mul, mul_assoc _ _ (z _)]
  exact (ht g⁻¹.val (fun i => (star g)⁻¹.val * z i)).symm

omit [Nonempty n] [Nonempty S] in
lemma realize_const (ht : Sliding t) (g) (z) :
    realize (ContinuousMap.const _ t) (base g) z =
      t (fun i => twist g⁻¹ (z i).val) := by
  have e : star (unitLift (base g)) * unitLift (base g) = star g * g :=
    Units.ext (congrArg Subtype.val (lift_base (base_mem g)))
  rw [realize, ContinuousMap.const_apply, eval_twist ht, eval_twist ht, e]

omit [Nonempty n] [Nonempty S] in
lemma int_right (v : Fin (m+1) → G n S) (g) (f) :
    int (fun i => base (v i * g)) f =
      int (base ∘ v) (fun x z => f (move g x) (move g ∘ z)) := by
  simp only [base_mul]
  exact int_map _ (move g).toLinearMap _

omit [Nonempty n] [Nonempty S] in
lemma invariant_periods (ht : Sliding t) : Invariant (periods t) := by
  intro g
  funext v
  change int (fun i => base (v i * g)) _ = int (base ∘ v) _
  rw [int_right]
  refine int_congr _ fun x hx z => ?_
  obtain ⟨h,rfl⟩ := region_base v hx
  rw [← base_mul, realize_const ht, realize_const ht]
  simp only [Function.comp_apply, move_val, ← twist_mul, mul_inv_rev, mul_inv_cancel_left]

/-! ## Projecting cochains -/

namespace Seed

variable (s : Seed n O M) (c : Co (Global n O) m) (C : Correspondence (Gamma n O))

def project : Co (G n S) m :=
  fun v => s.data.project (pre s.tag c) (base ∘ v)

lemma project_add (c') : s.project (c+c') = s.project c + s.project c' :=
  funext fun v => s.data.project_add (pre s.tag c) (pre s.tag c') _ (region_base v)

lemma project_const (a) (v : Fin 1 → G n S) :
    s.project (fun _ => a) v = a :=
  s.data.project_const a (base ∘ v) (base_mem _)

lemma project_cob :
    s.project (cob c) = cob (s.project c) :=
  funext fun v => s.data.project_cob (pre s.tag c) _ (region_base v)

lemma project_turn (γ : Gamma n O) :
    translate (incl n O γ) (s.project c) = s.project (translate γ.val c) := by
  funext v
  change int (fun i => base (v i * incl n O γ)) (s.data.form _) =
    int (base ∘ v) (s.data.form _)
  rw [int_right]
  refine int_congr _ fun x hx z => ?_
  obtain ⟨g,rfl⟩ := region_base v hx
  rw [← base_mul, interp_move, interp_move, interp_turn]
  simp only [Function.comp_apply, move_val, ← twist_mul, mul_inv_rev, mul_inv_cancel_left]

def shifted (t : Global n O) : Co (G n S) m :=
  translate (incl n O t) (s.project (translate t⁻¹ c))

private lemma tr_mul {X : Type} [Group X] (x y : X) (a : Co X m) :
    translate x (translate y a) = translate (x*y) a :=
  funext fun _ => congrArg a (funext fun _ => mul_assoc _ _ _)

lemma shifted_turn (γ δ : Gamma n O) (t u : Global n O) (e : γ.val * t = u * δ.val) :
    translate (incl n O γ) (s.shifted c t) = s.shifted (translate γ.val c) u := by
  have h : δ.val * t⁻¹ = u⁻¹ * γ.val :=
    (eq_inv_mul_iff_mul_eq).mpr (by rw [←mul_assoc, ←e, mul_inv_cancel_right])
  rw [shifted, tr_mul, ← map_mul, e, map_mul, ← tr_mul, project_turn,
    tr_mul, h, shifted, tr_mul]

def average : Co (G n S) m :=
  fun v => ∑ i, (C.weight:ℂ) * s.shifted c (C.t i) v

lemma average_add (c') :
    s.average (c+c') C = s.average c C + s.average c' C := by
  funext v
  simp [average, shifted, project_add, mul_add, Finset.sum_add_distrib]

lemma average_const (a : ℂ) (v : Fin 1 → G n S) :
    s.average (fun _ => a) C v = a := by
  have h (t) : s.shifted (fun _ => a) t v = a := s.project_const _ _
  simp [average, h, Correspondence.weight]

lemma average_cob :
    s.average (cob c) C = cob (s.average c C) := by
  have h (t) : s.shifted (cob c) t = cob (s.shifted c t) :=
    congrArg (translate (incl n O t)) (s.project_cob (translate t⁻¹ c))
  funext v
  rw [average]
  simp only [h]
  simp only [cob, average, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma average_turn (γ : Gamma n O) :
    translate (incl n O γ) (s.average c C) = s.average (translate γ.val c) C := by
  obtain ⟨e,h⟩ := C.stable γ
  funext v
  refine Fintype.sum_equiv e _ _ fun i => congrArg (_ * ·) ?_
  obtain ⟨δ,l⟩ := h i
  exact congrFun (s.shifted_turn c γ δ _ _ l) v

variable (m) in
def operator : Co (Global n O) m →+ Co (Gamma n O) m :=
  (pre (fun γ : Gamma n O => incl n O γ)).comp
    (AddMonoidHom.mk' (fun a => s.average a C) (fun a b => s.average_add a C b))

lemma respect_operator :
    Respect Subtype.val (s.operator m C) := by
  intro γ a
  funext v
  change s.average a C (fun i => incl n O (v i * γ : Gamma n O)) =
    s.average (translate γ.val a) C _
  rw [← average_turn]
  exact congrArg (s.average a C) (funext fun i => map_mul (incl n O) (v i).val γ.val)

def term (t : Global n O) : Sections n S m where
  toFun g := s.interp c (g * incl n O t)
  continuous_toFun := (s.interp_continuous c).comp (continuous_id'.mul continuous_const)

lemma shifted_period (hc : Invariant c) (t : Global n O) :
    s.shifted c t = period (s.term c t) := by
  rw [shifted, hc _]
  funext v
  change int (fun i => base (v i * incl n O t)) (s.data.form _) = int (base ∘ v) (realize _)
  rw [int_right]
  refine int_congr _ fun x hx z => ?_
  rw [show move (incl n O t) x = base (unitLift x * incl n O t) by
    rw [base_mul, lift_base (region_base v hx)], interp_move]
  simp only [Function.comp_apply, move_val, ← twist_mul, mul_inv_rev, mul_inv_cancel_left]
  rfl

lemma average_period (hc : Invariant c) :
    s.average c C = period (s.avg c C) := by
  let L : Sections n S m →+ Co (G n S) m := AddMonoidHom.mk' period period_add
  have e : s.avg c C = ∑ i, (C.weight:ℂ) • s.term c (C.t i) := by
    ext g z
    rw [avg_apply]
    simp [term]
  rw [e]
  change _ = L _
  rw [map_sum]
  funext v
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [s.shifted_period c hc]
  exact congrFun (period_smul _ _).symm _

lemma period_comparison (a : Co (Global n O) (m+1)) (hi : Invariant a) (hz : cob a = 0) :
    ∃ b : Co (Gamma n O) m, Invariant b ∧
      pre (fun γ : Gamma n O => incl n O γ) (period (s.avg a C)) -
        pre Subtype.val a = cob b := by
  rw [← s.average_period a C hi]
  exact Co.compare Subtype.val (fun _ _ => rfl) (fun k => s.operator k C)
    (fun _ => s.respect_operator C)
    (fun _ x => congrArg (pre _) (s.average_cob x C))
    (fun _ => funext fun _ => s.average_const C _ _) a hi hz

end Seed

variable {X Y : Type*} [Group X] [Group Y]

/-- Closure of invariant coboundaries for pointwise convergence. -/
def negligible (X : Type*) [Group X] (m : ℕ) : Set (Co X (m+1)) :=
  closure (cob '' {b | Invariant b})

omit [Group X] [Group Y] in
lemma pre_continuous (f : X → Y) : Continuous (pre (n := m) f) :=
  continuous_pi fun _ => continuous_apply _

lemma pre_negligible (f : X →* Y) :
    Set.MapsTo (pre f) (negligible Y m) (negligible X m) := by
  refine Set.MapsTo.closure ?_ (pre_continuous f)
  rintro _ ⟨b,hb,rfl⟩
  exact ⟨_,(Co.respect_pre _ (map_mul f)).invariant hb,cob_pre f b⟩

lemma represents_gamma (h : Good O) (size : 2 * (2 * (m+1) + 1) ≤ Fintype.card n)
    (a : Co (Global n O) (m+1)) (hi : Invariant a) (hz : cob a = 0) :
    ∃ t, Sliding t ∧
      pre (fun γ : Gamma n O => incl n O γ) (periods t) - pre Subtype.val a ∈
        negligible (Gamma n O) m := by
  obtain ⟨_,⟨s⟩⟩ := exists_seed n h
  obtain ⟨t,ht,l⟩ := s.exists_avg_constant a hi size
  refine ⟨t,ht,?_⟩
  let f (x : Sections n S (m+1)) :=
    pre (fun γ : Gamma n O => incl n O γ) (period x) - pre Subtype.val a
  have hf : Continuous f := ((pre_continuous _).comp period_cont).sub continuous_const
  refine Set.MapsTo.closure ?_ hf l
  rintro _ ⟨C,rfl⟩
  obtain ⟨b,hb,e⟩ := s.period_comparison C a hi hz
  exact ⟨b,hb,e.symm⟩

omit [Group X] [Group Y] in
lemma pre_comp {Z : Type*} (f : X → Y) (g : Y → Z) (c : Co Z m) :
    pre f (pre g c) = pre (g ∘ f) c := rfl

/-- Representation in large rank. Any class on GL(F), on restriction to GL(D),
comes from a sliding tensor: the difference belongs to the pointwise closure
of invariant coboundaries, so agrees with zero on bar cycles. -/
theorem represents {D F : Type} [CommRing D] [Field F] [CharZero F]
    (f : F →+* R S) (g : D →+* F) (h : Good (f.comp g).range)
    (size : 2 * (2 * (m+1) + 1) ≤ Fintype.card n)
    (a : Co (GL n F) (m+1)) (hi : Invariant a) (hz : cob a = 0) :
    ∃ t, Sliding t ∧
      pre (GeneralLinearGroup.map (f.comp g)) (periods t) -
        pre (GeneralLinearGroup.map g) a ∈ negligible (GL n D) m := by
  obtain ⟨φ,ψ,p,q⟩ := global_square n f g rfl
  obtain ⟨t,ht,l⟩ := represents_gamma h size (pre φ a)
    ((Co.respect_pre _ (map_mul φ)).invariant hi) (by rw [cob_pre, hz, map_zero])
  have k := pre_negligible ψ l
  rw [map_sub, pre_comp, pre_comp, pre_comp] at k
  refine ⟨t,ht,?_⟩
  rw [← funext q, ← funext p]
  exact k

/-! ## Compatibility with blocks -/

open Stable

variable {r : ℕ} {D F : Type} [CommRing D] [CommRing F]

/-- Stabilization and doubling, respectively. -/
def enlarge (b : Bool) : GL (Rows r) D →* GL (Rows (r+1)) D :=
  if b then (generalLinear D).dbl r else (generalLinear D).stab r

lemma enlarge_val (b) (g : GL (Rows r) D) :
    (enlarge b g).val = blockMat D r (g.val, if b then g.val else 1) := by
  cases b <;> rfl

lemma enlarge_natural (f : D →+* F) (b : Bool) (g : GL (Rows r) D) :
    GeneralLinearGroup.map f (enlarge b g) =
      enlarge b (GeneralLinearGroup.map f g) := by
  cases b
  · exact (glMap f).map_stab _
  · exact (glMap f).map_dbl _

omit [Fintype S] [Nonempty S] in
lemma star_block (x y : Arch S r) :
    star (blockMat _ _ (x,y)) = blockMat _ _ (star x, star y) := by
  ext i j : 1
  cases i using halves_cases <;> cases j using halves_cases <;> simp

omit [Nonempty S] in
lemma star_grow (b) (x : Arch S r) :
    star (grow S r b x) = grow S r b (star x) := by
  cases b <;> simp [grow_apply, star_block]

def growH (b : Bool) : Herm (Rows r) S →ₗ[ℝ] Herm (Rows (r+1)) S where
  toFun x := ⟨grow S r b x.val, show star _ = _ from by
    rw [star_grow, show star x.val = x.val from x.property]⟩
  map_add' _ _ := Subtype.ext (map_add (grow S r b) _ _)
  map_smul' _ _ := Subtype.ext ((grow S r b).map_smul_of_tower _ _)

def offset (b : Bool) : Herm (Rows (r+1)) S :=
  ⟨blockMat _ _ (0, if b then 0 else 1), show star _ = _ from by
    cases b <;> simp [star_block]⟩

omit [Nonempty S] in
lemma base_enlarge (b) (g : G (Rows r) S) :
    base (enlarge b g) = growH b (base g) + offset b := by
  refine Subtype.ext ?_
  change star _ * _ = grow S r b (star g.val * g.val) + blockMat _ _ (0, if b then 0 else 1)
  rw [enlarge_val, star_block, ← map_mul, grow_apply, ← map_add]
  cases b <;> simp

omit [Nonempty S] in
lemma twist_enlarge (b) (g : G (Rows r) S) (x) :
    twist (enlarge b g) (grow S r b x) = grow S r b (twist g x) := by
  rw [twist_apply, enlarge_val, star_block, grow_apply, ← map_mul, ← map_mul, grow_apply]
  cases b <;> simp [twist_apply]

omit [Nonempty S] in
theorem periods_enlarge (b) {u : Tensor (Arch S (r+1)) m} (hu : Sliding u) :
    pre (enlarge b) (periods u) = periods (restrict b u) := by
  funext v
  change int (fun i => base (enlarge b (v i))) (realize _) = int (base ∘ v) (realize _)
  simp only [base_enlarge]
  rw [int_map_add]
  refine int_congr _ fun x hx z => ?_
  obtain ⟨g,rfl⟩ := region_base v hx
  rw [← base_enlarge, realize_const hu, realize_const (hu.restrict b),
    restrict_apply, ← map_inv]
  exact congrArg ⇑u (funext fun i => twist_enlarge b g⁻¹ (z i).val)

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Borel.Reduction
