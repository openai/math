import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import OAI.Topology.Schoenflies.InteriorDiagonal

/-!
Summing the changes of argument along polygon edges gives the winding number. Its parity is locally
constant off the polygon and jumps across each open edge.
-/

namespace OAI.Topology.Schoenflies

noncomputable section
open Filter Function Set _root_.Topology
open scoped _root_.Topology NNReal Real ComplexConjugate

namespace WindingNumber
open Complex

def edgeProduct (a b z : ℂ) := (b-z)*conj (a-z)

lemma continuous_edgeProduct (a b : ℂ) : Continuous (edgeProduct a b) := by
  unfold edgeProduct; fun_prop

lemma reverse_edgeProduct (a b z : ℂ) : edgeProduct b a z = conj (edgeProduct a b z) := by
  simp [edgeProduct, mul_comm]

lemma im_edgeProduct (a b z : ℂ) : (edgeProduct a b z).im = cross (b-a) (z-a) := by
  simp[edgeProduct, cross, mul_im]; ring

lemma mem_slitPlane_iff (a b : ℂ) {z : ℂ} : edgeProduct a b z ∈ slitPlane ↔ z ∉ segment ℝ a b := by
 constructor
 · intro h i
   rcases i with ⟨r, s, t, u, e, rfl⟩
   rw[show edgeProduct a b _ = (-(r*s*(Complex.normSq (a-b))) : ℝ) from ?_] at h
   · rw [ofReal_mem_slitPlane] at h
     nlinarith [mul_nonneg (mul_nonneg t u) (normSq_nonneg (a-b))]
   · rw[show r = 1-s from eq_sub_of_add_eq e]

     apply Complex.ext <;> simp [edgeProduct, Complex.mul_im, Complex.mul_re, Complex.normSq_apply] <;> ring
 intro h
 by_contra k
 have m : a-z ≠ 0 := sub_ne_zero.mpr (fun e => h (e ▸ left_mem_segment ℝ a b))
 have n : b-z ≠ 0 := sub_ne_zero.mpr (fun e => h (e ▸ right_mem_segment ℝ a b))
 obtain ⟨s, t⟩ :=
   show (edgeProduct a b z).re ≤ 0 ∧ (edgeProduct a b z).im =
     0 from ⟨not_lt.mp (fun i => k (Or.inl i)), of_not_not (fun i => k (Or.inr i))⟩
 let p := normSq (a-z)
 have hp : 0 < p := normSq_pos.mpr m
 let r := -(edgeProduct a b z).re
 let c := r+p
 have hr : 0 ≤ r := neg_nonneg.mpr s
 have v : c > 0 := add_pos_of_nonneg_of_pos hr hp
 have w : (r : ℝ) • (a-z)+p • (b-z) = 0 := by
   rw [show (r : ℝ) • _ = (-edgeProduct a b z)*(a-z) from ?_, show (p : ℝ) • (b-z) =
       (b-z)*(conj (a-z)*(a-z)) from ?_]
   · unfold edgeProduct; ring
   · rw [Complex.real_smul]; unfold p; rw [mul_comm (conj _), Complex.mul_conj]; ring
   · rw [Complex.real_smul, show ((r : ℝ) : ℂ) = -edgeProduct a b z from Complex.ext rfl
         (by simp[t])]
 apply h
 refine ⟨r/c, p/c, div_nonneg hr v.le, div_nonneg hp.le v.le, ?_, ?_⟩
 · rw[←add_div, show r+p = c from rfl, div_self v.ne']
 suffices (r : ℝ) • a+p • b = c • z from by
   rw [show r/c = c⁻¹*r from by field, show p/c = c⁻¹*p from by field, mul_smul, mul_smul, ←smul_add, this, inv_smul_smul₀ v.ne' z];
 rw [show c = r+p from rfl, add_smul]
 simp only [smul_sub] at w
 linear_combination w

lemma arg_on_edge {a b z : ℂ} (m : z ∈ openSegment ℝ a b) (u : a ≠ b) :
    (edgeProduct a b z).arg = π := by
 rw [Complex.arg_eq_pi_iff]
 suffices d : (edgeProduct a b z) ≠ 0 by
   obtain ⟨s, t⟩ := show (edgeProduct a b z).re ≤ 0 ∧ (edgeProduct a b z).im = 0 from
     let k := mt (mem_slitPlane_iff a b).mp (not_not_intro (openSegment_subset_segment _ _ _ m)); ⟨not_lt.mp (fun i => k (Or.inl i)), of_not_not (fun i => k (Or.inr i))⟩
   exact ⟨lt_of_le_of_ne s (fun e => d (Complex.ext e t)), t⟩
 exact mul_ne_zero (sub_ne_zero.mpr (fun q => u (right_mem_openSegment_iff.mp (q.symm ▸ m))))
   ((map_ne_zero _).mpr (sub_ne_zero.mpr (fun v => u (left_mem_openSegment_iff.mp (v.symm ▸ m)))) )

open EarDecomposition Real
variable {F G : VertexSequence} {n : ℤ} {a b c i j : ℤ}

def angleSum (F : VertexSequence) (a b : ℤ) (z : ℂ) : ℝ :=
  ∑ i ∈ Finset.Ico a b, arg (edgeProduct (F i) (F (i+1)) z)

lemma angleSum_split (u : a ≤ b) (v : b ≤ c) (z : ℂ) :
    angleSum F a c z = angleSum F a b z + angleSum F b c z := by
 classical
 rw [angleSum, angleSum, angleSum, show Finset.Ico a c = Finset.Ico a b ∪ Finset.Ico b c from ?_,
     Finset.sum_union]
 · exact Finset.disjoint_left.mpr (fun i k h => by simp only [Finset.mem_Ico] at *; omega)
 ext i; simp; omega

lemma angleSum_succ (u : a ≤ b) (z) :
    angleSum F a (b+1) z = angleSum F a b z+(edgeProduct (F b) (F (b+1)) z).arg := by
 rw [angleSum_split u (show b ≤ b+1 by omega)]
 have h : Finset.Ico b (b+1) = {b}:= Finset.ext fun _=> by simp; omega
 simp [angleSum, h]

lemma angleSum_shift_one (v : Periodic F n) (j : ℤ) (p : 0 < n) (z) :
    angleSum F (j+1) (j+1+n) z = angleSum F j (j+n) z := by
 rw[show j+1+n = j+n+1 by omega]
 have s : angleSum F j (j+n+1) z = angleSum F j (j+n) z+(edgeProduct (F j) (F (j+1)) z).arg := by
   rw [angleSum_succ (by omega), v, show j+n+1 = j+1+n by omega, v]
 have t := angleSum_split (F := F) (show j ≤ j+1 by omega) (show j+1 ≤ j+n+1 by omega) z
 rw[angleSum_succ (le_refl j)] at t
 have a : angleSum F j j z = 0:= by simp [angleSum]
 linarith

lemma angleSum_shift (u : Periodic F n) (p : 0 < n) (i : ℤ) (z : ℂ) :
    angleSum F i (i+n) z = angleSum F 0 n z := by
 induction i using Int.induction_on with
 | zero => simp
 | succ i ih => rw[angleSum_shift_one u i p,ih]
 | pred i ih =>
   rw[←ih];
   let s := angleSum_shift_one u (-(i : ℤ)-1) p z; rw[sub_add_cancel] at s; exact s.symm

lemma exists_winding (u : Periodic F n) (p : 0 ≤ n) (z : ℂ) (k : ∀i : ℤ, F i ≠ z) :
    ∃ i : ℤ, angleSum F 0 n z = i*(2*π) := by
 have h (j : ℕ) : (↑(angleSum F 0 j z) : Real.Angle) = (arg (F j-z) : ℝ)-(arg (F 0-z) : ℝ) := by
   induction j with
   | zero => simp[angleSum]
   | succ j ih =>
     push_cast; rw [angleSum_succ (by exact_mod_cast Nat.zero_le j), Angle.coe_add, ih, edgeProduct, arg_mul_coe_angle (sub_ne_zero.mpr (k _)) ((map_ne_zero _).mpr (sub_ne_zero.mpr (k _))), arg_conj_coe_angle]; abel
 rw [← Int.toNat_of_nonneg p]
 obtain ⟨i, w⟩ :=
   Angle.coe_eq_zero_iff.mp (show ((angleSum F 0 (n.toNat) z : ℝ) : Real.Angle) = 0 from by
    rw [h n.toNat,Int.toNat_of_nonneg p,show F n=F 0 from by simpa using u 0]; simp)
 exact ⟨_, by simpa [zsmul_eq_mul] using w.symm⟩

lemma turns_injective {p q : ℤ} {x : ℝ} (t : x = p*(2*π)) (m : x = q*(2*π)) : p = q := by
 exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' (t.symm.trans m)

open Classical in
def winding (n : ℤ) (F : VertexSequence) (x : ℂ) : ℤ :=
  if h : ∃i : ℤ, angleSum F 0 n x = i*(2*π) then h.choose else 0

lemma angleSum_eq (u : Periodic F n) (p : 0 ≤ n) (z : ℂ) (k : ∀i : ℤ, F i ≠ z) :
    angleSum F 0 n z = winding n F z*(2*π) := by
 classical
 unfold winding; split
 · exact Classical.choose_spec ‹_›
 exact absurd (exists_winding u p z k) ‹_›

def parity (n : ℤ) (F : VertexSequence) (x : ℂ) : Parity := winding n F x

lemma separation_turns (p q:ℤ) (h:p≠q) : π < |(p*(2*π):ℝ)-(q*(2*π):ℝ)|:= by
 rw[← sub_mul, abs_mul, abs_of_pos Real.two_pi_pos]
 have s: (1:ℝ)≤ |(p:ℝ)-q| := by exact_mod_cast ((show (1:ℤ)≤|p-q| by grind))
 nlinarith [Real.pi_pos]

private lemma continuousAt_winding {X : Type*} [TopologicalSpace X] {G : X→VertexSequence} {k : X→ℂ}
    (c : ∀i, Continuous (fun x => G x i)) (j : Continuous k) (p : ∀x, Periodic (G x) n) (g : 0 ≤ n)
    (d : ∀ x i, k x ∉ edge (G x) i) (x : X) : ContinuousAt (fun z => winding n (G z) (k z)) x := by
 let m(z) := angleSum (G z) 0 n (k z)
 have h : Continuous m :=
   continuous_finsetSum _ (fun i _ => continuous_iff_continuousAt.mpr
       (fun z => (Complex.continuousAt_arg ((mem_slitPlane_iff _ _).mpr (d z i))).comp
         (f := fun x => edgeProduct (G x i) (G x (i+1)) (k x)) (((c _).sub j).mul
           ((conjCLE.continuous.comp ((c _).sub j)))).continuousAt))
 apply (continuousAt_const (y := winding n (G x) (k x))).congr
 filter_upwards [(h.continuousAt).eventually (Metric.ball_mem_nhds (m x) Real.pi_pos)] with y w
 by_contra b
 have a := separation_turns _ _ b
 have Q₁ (z : X) : m z = winding n (G z) (k z)*(2*π) :=
   angleSum_eq (p z) g _ (fun i t => d z i (t ▸ left_mem_segment ℝ _ _))
 have i := Metric.mem_ball.mp w
 rw [Real.dist_eq, Q₁, Q₁, abs_sub_comm] at i; linarith

private lemma vertex_mem_trace (_h : Periodic F n) (_p : 0 < n) (i : ℤ) :
    F i ∈ EarDecomposition.trace F :=
  mem_iUnion_of_mem i (left_mem_segment ℝ _ _)

lemma finite_vertices (u : Periodic F n) (p : 0 < n) : (range F).Finite := by
 apply Set.Finite.subset ((Finset.Ico 0 n).finite_toSet.image F)
 rintro _ ⟨j, rfl⟩
 let i := j%n
 refine ⟨i, Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (ne_of_gt p), Int.emod_lt_of_pos _ p⟩, ?_⟩
 rw [show i = j-j/n*n by simp [i, Int.emod_def, _root_.mul_comm]]
 simpa [zsmul_eq_mul] using u.sub_zsmul_eq (x := j) (j/n)

lemma eventually_eq_parity (h : IsGenericPolygon F n) {x} (u : x ∉ EarDecomposition.trace F) :
    parity n F=ᶠ[𝓝 x] fun _ => parity n F x := by
 have p : 0 < n := lt_of_lt_of_le (by decide : (0 : ℤ) < 3) h.three_le
 have k : ∀ᶠ y in 𝓝 x, ∀ i : ℤ, F i ≠ y :=
   ((finite_vertices h.periodic p).isClosed.isOpen_compl.eventually_mem (show x ∉
         range F from fun ⟨i, w⟩ => u (w ▸ WindingNumber.vertex_mem_trace h.periodic p i))).mono
     (fun _ h i e => h ⟨i, e⟩)
 have j : ContinuousAt (fun y => angleSum F 0 n y) x :=
   tendsto_finsetSum _ fun i _ => (Complex.continuousAt_arg ((mem_slitPlane_iff _ _).mpr
         (fun q => u (mem_iUnion_of_mem i q)))).comp (continuous_edgeProduct _ _).continuousAt
 filter_upwards [k, j.eventually (Metric.ball_mem_nhds (angleSum F 0 n x) Real.pi_pos)] with y hy t
 apply congrArg (fun i : ℤ => (i : Parity))
 by_contra b
 have w := separation_turns _ _ b
 have h' := Metric.mem_ball.mp t
 rw[Real.dist_eq, angleSum_eq h.periodic p.le y hy, angleSum_eq h.periodic p.le x
     (fun i t => u (t ▸ WindingNumber.vertex_mem_trace h.periodic p i))] at h'
 linarith

lemma parity_eq_zero_of_separated (h : IsGenericPolygon F n) {x : ℂ} (l : ℂ→L[ℝ]ℝ)
    (u : ∀i, l (F i) < l x) :
    parity n F x = 0 := by
 let P := {t:ℂ| l t < l x}
 have c : Convex ℝ P := convex_halfSpace_lt l.toLinearMap.isLinear _
 let G (z : unitInterval)(i : ℤ) : ℂ := (1-z.val) • F 0+z.val • F i
 have g (z i) : G z i ∈ P := c (u 0) (u i) (sub_nonneg.mpr z.prop.2) z.prop.1 (sub_add_cancel ..)
 have d : Continuous (fun z=> winding n (G z) x):= continuous_iff_continuousAt.mpr <| continuousAt_winding (k:=fun _=> x)
   (fun i => (continuous_const.sub continuous_subtype_val).smul continuous_const |>.add (continuous_subtype_val.smul continuous_const))
   continuous_const (fun z i => by simp[h.periodic i, G]) h.length_pos.le (fun z i v => lt_irrefl (l x) (c.segment_subset (g z i) (g z (i+1)) v))
 have w : winding n F x = winding n ((fun _ => F 0) : VertexSequence) x := by
   simpa [G] using (isPreconnected_range d).subsingleton (mem_range_self
       (f := fun z => winding n (G z) x) 1) (mem_range_self 0)
 let W := F 0-x
 have sz : angleSum ((fun _ => F 0) : VertexSequence) 0 n x = 0 := Finset.sum_eq_zero (fun i t => by
     change arg (W*conj W) = 0; rw [mul_conj]; exact arg_ofReal_of_nonneg (normSq_nonneg W))
 have m :=
   angleSum_eq (F := fun _ => F 0) (fun _ => rfl) h.length_pos.le x
     (fun i t => (u 0).ne (congrArg (fun t => l t) t))
 have k : winding n ((fun _ => F 0) : VertexSequence) x = 0 := turns_injective m (by simpa using sz)
 unfold parity
 simp [w, k]

lemma arg_reverse {a b x : ℂ} (p : x ∉ segment ℝ a b) :
    arg (edgeProduct b a x) = -arg (edgeProduct a b x) := by
 rw[reverse_edgeProduct, arg_conj, ite_eq_right (mem_slitPlane_iff_arg.mp
       ((mem_slitPlane_iff _ _).mpr p)).1]

private lemma angleSum_subpolygon (h : IsSubpolygon F G a b) (e : a ≤ b) (z : ℂ) :
    angleSum G a (a+(b-a+1)) z = angleSum F a b z+arg (edgeProduct (F b) (F a) z) := by
 rw [show a+(b-a+1) = b+1 by ring, angleSum_succ e]
 rw [show G b = F b from h.2 e le_rfl, show G (b+1) =
     F a from (by rw [show b+1 = a+(b-a+1) by ring, h.1, h.2 le_rfl e])]
 congr 1
 exact Finset.sum_congr rfl fun i t => by
   simp only [Finset.mem_Ico] at t
   rw [h.2 t.1 t.2.le, h.2 (by omega) (by omega)]

lemma parity_split {P Q : VertexSequence} {x : ℂ} (e : a+1 < b) (l : b+1 < a+n)
    (u : IsGenericPolygon F n) (p : IsGenericPolygon P (b-a+1)) (q : IsGenericPolygon Q (a+n-b+1))
    (v : IsSubpolygon F P a b) (w : IsSubpolygon F Q b (a+n)) (s : x ∉ EarDecomposition.trace F)
    (i : x ∉ EarDecomposition.trace P) (t : x ∉ EarDecomposition.trace Q) :
    parity n F x = parity (b-a+1) P x+parity (a+n-b+1) Q x := by
 have a' : angleSum F 0 n x = angleSum P 0 (b-a+1) x + angleSum Q 0 (a+n-b+1) x := by
   rw [←angleSum_shift p.periodic p.length_pos a x, ←angleSum_shift q.periodic q.length_pos b x,
       angleSum_subpolygon v (by omega), angleSum_subpolygon w (by omega), u.periodic]
   rw [arg_reverse (a := F a) (b := F b) ?_]
   · rw [← angleSum_shift u.periodic u.length_pos a x, angleSum_split (b := b) (by omega)
         (by omega)]
     abel
   intro r; apply i; apply edge_subset_trace (F := P) b; dsimp[edge]
   rw [v.2 (by omega) le_rfl, show b+1 = a+(b-a+1) by ring, v.1, v.2 le_rfl (by omega), segment_symm]; exact r
 unfold parity
 rw[show winding n F x = winding (b-a+1) P x+winding (a+n-b+1) Q x from ?_]
 · push_cast; rfl
 apply turns_injective (angleSum_eq u.periodic u.length_pos.le x
     (fun j k => s (k ▸ EarDecomposition.vertex_mem_trace j)))
 rw [a', angleSum_eq p.periodic p.length_pos.le x (fun j k => i (k ▸ EarDecomposition.vertex_mem_trace j)), angleSum_eq q.periodic q.length_pos.le x (fun j k => t (k ▸ EarDecomposition.vertex_mem_trace j)), Int.cast_add]; ring

end WindingNumber

end

end OAI.Topology.Schoenflies

namespace OAI.Topology.Schoenflies.WindingNumber

open Filter Function Set _root_.Topology
open scoped _root_.Topology NNReal Real ComplexConjugate
noncomputable section

open Complex EarDecomposition Real
variable {F : VertexSequence} {n i j : ℤ}

private abbrev edgeTerm (F : VertexSequence) (i : ℤ) (z : ℂ) := edgeProduct (F i) (F (i+1)) z

private def localAngleSum (F : VertexSequence) (n i : ℤ) (z : ℂ) :=
  arg ( -edgeTerm F i z) + π + angleSum F (i+1) (i+n) z

lemma angleSum_cut (F : VertexSequence) {n : ℤ} (u : Periodic F n) (p : 0 < n) (z : ℂ) :
  angleSum F 0 n z = arg (edgeTerm F i z)+angleSum F (i+1) (i+n) z := by
 rw [← angleSum_shift u p i, angleSum_split (b := i+1) (show i <= i + 1 by omega)
     (show i+1 ≤ i+n by omega), angleSum_succ (le_refl i), show angleSum F i i z =
     0 by simp [angleSum], zero_add]

lemma continuousAt_angleSum {a b : ℤ} {z : ℂ} (h : ∀ i ∈ Finset.Ico a b, z ∉ edge F i) :
    ContinuousAt (fun z => angleSum F a b z) z :=
  tendsto_finsetSum _ fun i u => (Complex.continuousAt_arg ((mem_slitPlane_iff _ _).mpr
        (h i u))).comp (continuous_edgeProduct _ _).continuousAt

private lemma arg_neg_eq_zero {z : ℂ} (h : arg z = π) : -z ∈ slitPlane ∧ arg (-z) = 0 := by
 obtain ⟨t, k⟩ := Complex.arg_eq_pi_iff.mp h
 exact ⟨Or.inl (neg_pos.mpr t), arg_eq_zero_iff.mpr ⟨(neg_pos.mpr t).le, neg_eq_zero.mpr k⟩⟩

private lemma continuousAt_localAngleSum {F : VertexSequence} {n i : ℤ} (f : IsGenericPolygon F n)
    {x : ℂ} (h : x ∈ openEdge F i) :
    ContinuousAt (localAngleSum F n i) x := by
 refine ((continuousAt_arg_neg h).add continuousAt_const).add
   (continuousAt_angleSum fun j v => f.notMem_other_edge h ?_)
 rw [Finset.mem_Ico] at v; exact f.distinct_vertices i j (Int.lt_of_add_one_le v.1) v.2
where continuousAt_arg_neg (h:x∈openEdge F i) : ContinuousAt (fun z=>arg (-edgeTerm F i z)) x := (Complex.continuousAt_arg (arg_neg_eq_zero (arg_on_edge h (f.adjacent_ne i))).1).comp (f:=fun z=> -edgeTerm F i z) (continuous_edgeProduct _ _).continuousAt.neg
private lemma angleSum_eq_local {F : VertexSequence} {n i : ℤ} (f : IsGenericPolygon F n) {x : ℂ}
    (h : x ∈ openEdge F i) :
 angleSum F 0 n x=localAngleSum F n i x := by rw [angleSum_cut (i:=i) F f.periodic f.length_pos, localAngleSum, (arg_neg_eq_zero (arg_on_edge h (f.adjacent_ne i))).2, zero_add, ← arg_on_edge h (f.adjacent_ne i)]

lemma angleSum_eq_on_edge {F : VertexSequence} {n i : ℤ} (f : IsGenericPolygon F n) {x : ℂ}
    (h : x ∈ openEdge F i) :
    angleSum F 0 n x = winding n F x*(2*π) :=
  angleSum_eq f.periodic f.length_pos.le x (fun j t => (f.vertex_notMem_openEdge j i) (t.symm ▸ h))

lemma winding_eq_on_edge {x y : ℂ} (f : IsGenericPolygon F n) (h : x ∈ openEdge F i)
    (k : y ∈ openEdge F i) :
    winding n F x = winding n F y := by
 let J := openEdge F i
 have t : ContinuousOn (localAngleSum F n i) J :=
   fun _ h => (continuousAt_localAngleSum f h).continuousWithinAt
 have v : ContinuousOn (winding n F) J := by
   intro z k;
   apply (continuousWithinAt_const (b := winding n F z)).congr_of_eventuallyEq _ rfl
   filter_upwards [self_mem_nhdsWithin, (t z k).eventually (Metric.ball_mem_nhds
         (localAngleSum F n i z) Real.pi_pos)] with y t d
   have d := Metric.mem_ball.mp d
   rw [Real.dist_eq, ← angleSum_eq_local f t, ← angleSum_eq_local f k, angleSum_eq_on_edge f t,
       angleSum_eq_on_edge f k] at d
   change winding n F y = winding n F z; by_contra b; exact d.not_ge (separation_turns _ _ b).le
 exact (((convex_openSegment (F i) _).isPreconnected).image _ v).subsingleton (mem_image_of_mem _ h)
   (mem_image_of_mem _ k)

lemma winding_jump (f : IsGenericPolygon F n) {x : ℂ} (h : x ∈ openEdge F i) :
  ∀ᶠ y in 𝓝 x, (0 < cross (F (i+1)-F i) (y-F i)→ winding n F y = winding n F x) ∧
      (cross (F (i+1)-F i) (y-F i) < 0→ winding n F y = winding n F x-1) := by
 filter_upwards [(continuousAt_localAngleSum f h).eventually (Metric.ball_mem_nhds
       (localAngleSum F n i x) Real.pi_pos),
     ((finite_vertices f.periodic f.length_pos).isClosed.isOpen_compl.eventually_mem
       (show x ∉ range F from fun ⟨j, w⟩ => f.vertex_notMem_openEdge _ _ (w.symm ▸ h)))] with y v t
 have v := Metric.mem_ball.mp v; rw [Real.dist_eq, ← angleSum_eq_local f h, angleSum_eq_on_edge f h] at v
 have i' := angleSum_eq f.periodic f.length_pos.le y fun i e => t ⟨i, e⟩
 constructor
 · intro k; rw [←im_edgeProduct] at k
   have i₁ : angleSum F 0 n y = localAngleSum F n i y := by
     rw [angleSum_cut (i := i) F f.periodic f.length_pos, localAngleSum, arg_neg_eq_arg_sub_pi_of_im_pos k]; ring
   rw [← i₁, i'] at v
   by_contra h; exact v.not_ge (separation_turns _ _ h).le
 intro k; rw [←im_edgeProduct] at k
 have J : localAngleSum F n i y = angleSum F 0 n y + (2*π):= by rw [angleSum_cut (i:=i) F f.periodic f.length_pos,localAngleSum,arg_neg_eq_arg_add_pi_of_im_neg k];ring
 rw[J, i'] at v; by_contra d
 have t := separation_turns (winding n F y+1) (winding n F x) (fun h => d (eq_sub_of_add_eq h))
 push_cast at t; ring_nf at v t; linarith

lemma winding_eq_adjacent (f : IsGenericPolygon F n) {x y : ℂ} (u : x ∈ openEdge F i)
    (v : y ∈ openEdge F (i+1)) :
    winding n F x = winding n F y := by
 let a := F i; let b := F (i+1); let c := F (i+1+1); let P := b-a; let Q := c-b
 let A (z : ℝ) := b-z • P; let B (z : ℝ) := b+z • Q
 let K := angleSum F (i+1+1) (i+n)
 let θ := (Q*conj P).arg
 have z₀ : cross P Q ≠ 0 := by
   have e := f.noncollinear i (i+1) (i+1+1) (by omega) (by omega) (by linarith [f.three_le])
   rw [show cross P Q = cross (F (i+1)-F i) (F (i+1+1)-F i) by simp [P, Q, a, b, c, cross]; ring]; exact e
 have m : Q*conj P ∈ slitPlane := Or.inr (by rw [show (Q*conj P).im = cross P Q by simp [cross, mul_im];ring]; exact z₀)
 have h : ContinuousAt K b := continuousAt_angleSum fun j p => by
   rw [Finset.mem_Ico] at p
   rw [edge,← insert_endpoints_openSegment]; rintro (l|l|l)
   exacts [f.distinct_vertices _ _ (by omega) (by omega) l, f.distinct_vertices _ _ (by omega) (by omega) l, f.vertex_notMem_openEdge _ _ l]
 have I (z) : angleSum F 0 n z = arg (edgeTerm F i z)+arg (edgeTerm F (i+1) z)+K z := by
   rw [angleSum_cut (i := i) F f.periodic f.length_pos, angleSum_split (show i + 1 <= i + 1 +
         1 by omega) (show i + 1 + 1 ≤ i+n from by linarith [f.three_le]),
       angleSum_succ (le_refl (i+1)), show angleSum F (i+1) (i+1) z = 0 by simp[angleSum]]
   dsimp [edgeTerm, K]; ring
 have AI : ∀ᶠ z in 𝓝[>] (0 : ℝ), A z ∈ openEdge F i := by
   filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z p
   exact ⟨z, 1-z, p.1, sub_pos.mpr p.2, by ring, by simp only [A, b, P, a]; module⟩
 have BI : ∀ᶠ z in 𝓝[>] (0 : ℝ), B z ∈ openEdge F (i+1) := by
   filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z p
   exact ⟨1-z, z, sub_pos.mpr p.2, p.1, sub_add_cancel .., by simp only [B, b, Q, c]; module⟩
 have AT : Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 b) := by
   let h : Continuous A := continuous_const.sub (continuous_id.smul continuous_const)
   simpa[A, ContinuousWithinAt] using h.continuousAt.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)
 have BT : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 b) := by
   let h : Continuous B := continuous_const.add (continuous_id.smul continuous_const)
   simpa[B, ContinuousWithinAt] using h.continuousAt.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)
 have j (s : ℝ) (t : 0 < s) : arg (edgeTerm F (i+1) (A s)) = arg ((c - A s)*conj P) := by
   change arg ((c-A s)*conj (b-A s)) = _
   rw [show b-A s = s • P from by unfold A; abel, Complex.real_smul, map_mul, conj_ofReal, mul_left_comm, arg_real_mul _ t]
 have k (s : ℝ) (t : 0 < s) : arg (edgeTerm F i (B s)) = arg (Q*conj (B s-a)) := by
   change arg ((b-B s)*conj (a-B s)) = _
   rw [show b-B s=-(s • Q) from by unfold B; abel, show a-B s = -(B s-a) from by abel, map_neg, neg_mul_neg, Complex.real_smul, mul_assoc, arg_real_mul _ t]
 have HA : Tendsto (fun z => arg (edgeTerm F (i+1) (A z))) (𝓝[>] 0) (𝓝 θ) := by
   refine Tendsto.congr' ?_ ((Complex.continuousAt_arg m).tendsto.comp
       (((tendsto_const_nhds (x := c)).sub AT).mul tendsto_const_nhds))
   filter_upwards [self_mem_nhdsWithin] with s h using (j s h).symm
 have HB : Tendsto (fun z => arg (edgeTerm F i (B z))) (𝓝[>] 0) (𝓝 θ) := by
   refine Tendsto.congr' ?_ ((Complex.continuousAt_arg m).tendsto.comp
       (tendsto_const_nhds.mul (conjCLE.continuous.continuousAt.tendsto.comp
           (BT.sub tendsto_const_nhds))))
   filter_upwards [self_mem_nhdsWithin] with s h using (k s h).symm
 have l := (tendsto_const_nhds (x := π)).add HA |>.add (h.tendsto.comp AT)
 have r := HB.add (tendsto_const_nhds (x := π)) |>.add (h.tendsto.comp BT)
 have L : Tendsto (fun _ : ℝ => (winding n F x : ℝ)*(2*π)) (𝓝[>] (0 : ℝ)) (𝓝 (π+θ+K b)) := by
   refine l.congr' ?_
   filter_upwards [AI] with t p
   rw [winding_eq_on_edge f u p, ←angleSum_eq_on_edge f p, I]
   rw [show arg (edgeTerm F i (A t)) = π from arg_on_edge p (f.adjacent_ne i)];rfl
 have R : Tendsto (fun _ : ℝ => (winding n F y : ℝ)*(2*π)) (𝓝[>] (0 : ℝ)) (𝓝 (θ+π+K b)) := by
   refine r.congr' ?_
   filter_upwards [BI] with t p
   rw [winding_eq_on_edge f v p, ←angleSum_eq_on_edge f p, I]
   rw [show arg (edgeTerm F (i+1) (B t)) = π from arg_on_edge p (f.adjacent_ne (i+1))];rfl
 rw [add_comm θ] at R
 exact turns_injective (tendsto_nhds_unique L tendsto_const_nhds)
   (tendsto_nhds_unique R tendsto_const_nhds)

variable {F : VertexSequence} {n : ℤ}

private lemma nonempty_openEdge (F : VertexSequence) (i : ℤ) : (openEdge F i).Nonempty :=
  ⟨_, (2 : ℝ)⁻¹, (2 : ℝ)⁻¹, by positivity, by positivity, by ring, rfl⟩

lemma exists_left_parity (f : IsGenericPolygon F n) : ∃ p : Parity, ∀i : ℤ, ∀ x ∈ openEdge F i,
    ∀ᶠ y in 𝓝 x, (0 < cross (F (i+1)-F i) (y-F i)→ parity n F y = p) ∧
      (cross (F (i+1)-F i) (y-F i) < 0→ parity n F y = p+1) := by
 choose A h using nonempty_openEdge F
 have m (i : ℤ) : winding n F (A i) = winding n F (A 0) := by
   induction i using Int.induction_on with
   | zero => rfl
   | succ j IH => rw [← IH]; exact winding_eq_adjacent f (h j) (h _) |>.symm
   | pred j IH =>
     let a := winding_eq_adjacent (i := -(j : ℤ)-1) (y := A (-(j : ℤ)-1+1)) f (h _) (h _)
     rw [sub_add_cancel] at a; exact a.trans IH
 refine ⟨winding n F (A 0), fun i x u => ?_⟩
 have L := winding_jump f u; rw [winding_eq_on_edge f u (h _), m i] at L
 filter_upwards [L] with y ⟨a, b⟩
 refine ⟨fun t => congrArg (fun i : ℤ => (i : Parity)) (a t), fun t => ?_⟩
 unfold parity; rw[b t, Int.cast_sub, Int.cast_one, sub_eq_add_neg, show (-1 : Parity) = 1 from by decide]

theorem isWindingParity : IsWindingParity parity := {
 locally_constant := by intro n F x h i; exact eventually_eq_parity h i
 edge_jump n F h := exists_left_parity h
 zero_of_separated := by rintro _ _ _ h ⟨l,g⟩; exact parity_eq_zero_of_separated h l g
 split := by intro n F a b P Q x e l u p q v w s i t; exact parity_split e l u p q v w s i t }

theorem exists_windingParity : HasWindingParity := ⟨_, isWindingParity⟩

end

end OAI.Topology.Schoenflies.WindingNumber
