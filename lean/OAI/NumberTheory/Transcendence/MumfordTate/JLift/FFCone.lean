module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.FFPeriod

/-!
# The positive part (cone) of the annulus

We use the closure of B[1/p]. Three key properties:

* lo is already isometric here.
* φ maps the cone into the crystalline ring.
* An infinite bounded tuple with hi x_i = c_i lo x_{i+1}, |c_i| ≤ 1/p,
  lies in the cone, by contracting modulo it.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.FF.Construction

open Arith.Local Deep
open Filter Topology

variable {p : ℕ} [Fact p.Prime]
local notation "O" => integers ℂ_[p]
local notation "T" => Tilt p O
local notation "B" => Ainf p O
local notation "F" => Flat p
local notation "K" => unram p
local notation "W" => integers K
local notation "D" => Raw p

local notation "C" => BT p O ⊤
local notation "V" => AC p O


open IsUltrametricDist

namespace Frame

variable (M : Frame p)

section
variable {Y : Type*} [NormedCommRing Y] [NormedAlgebra ℚ_[p] Y]

def invt (f : B →+* Y) : Invert p B →+* Y := Invert.lift f (PA.qp_unit p Y)
lemma invt_of (f : B →+* Y) (a) : invt f (Invert.of p B a) = f a := Invert.lift_of ..

lemma invt_scale (f : B →+* Y) {n : ℕ} {x a} (h : p^n * x = Invert.of p B a) :
    invt f x = pc p (-n) • f a := by
  rw [pc_neg,eq_inv_smul_iff₀ (pc_ne _),pc_nat,Algebra.smul_def,map_pow,map_natCast,
    ← map_natCast (invt f), ← map_pow, ← map_mul,h,invt_of]
end

private lemma cone_exists : ∃ S : Subalgebra ℚ_[p] M.A, (S : Set M.A) =
    closure (Set.range (invt M.of)) := by
  let S := (invt M.of).range.topologicalClosure
  refine ⟨{ S with algebraMap_mem' := ?_ },rfl⟩
  intro c
  rw [← M.scalar.commutes]
  apply subset_closure
  obtain ⟨n,a,h⟩ := (PA.inversion_int p K).clear (algebraMap ℚ_[p] K c)
  rw [map_natCast] at h
  obtain ⟨x,hx⟩ := ((Invert.unit p B).pow n).dvd
    (a:=Invert.of p B (Ainf.scalar p (algebraMap W O) a))
  refine ⟨x,?_⟩
  rw [invt_scale M.of hx.symm, ← M.scalar_int,pc_neg,eq_comm,
    eq_inv_smul_iff₀ (pc_ne _), ← map_smul,Algebra.smul_def,pc_nat,map_pow,map_natCast,h]
  rfl

def cone : Subalgebra ℚ_[p] M.A := M.cone_exists.choose

lemma cone_def : (M.cone : Set M.A) = closure (Set.range (invt M.of)) :=
  M.cone_exists.choose_spec

lemma closed_cone : IsClosed (M.cone : Set M.A) := by rw [cone_def]; exact isClosed_closure

lemma cone_mem (x) : invt M.of x ∈ M.cone := by
  change _ ∈ (M.cone : Set M.A)
  rw [cone_def]; exact subset_closure (Set.mem_range_self _)

def denseMap : Invert p B →+* M.cone := (invt M.of).codRestrict _ M.cone_mem

lemma denseMap_val (x) : (M.denseMap x : M.A) = invt M.of x := by rfl

lemma dense_cone : DenseRange M.denseMap := by
  intro x; apply closure_subtype.mpr
  have h : x.val ∈ closure (Set.range (invt M.of)) := M.cone_def ▸ x.prop
  refine closure_mono ?_ h
  rintro _ ⟨y,rfl⟩; exact ⟨_,Set.mem_range_self y,rfl⟩

lemma cone_of (a) : M.of a ∈ M.cone := by rw [← invt_of]; exact M.cone_mem _

lemma cone_mon (k) {a} (ha : ‖a‖ ≤ 1) : M.mon k a ∈ M.cone := by
  obtain ⟨x,rfl⟩ := integral ha
  rw [mon_eq,teich_emb]; exact M.cone.smul_mem (M.cone_of _) _

lemma cone_induction (P : M.A → Prop) (hc : IsClosed {x | P x})
    (hp : ∀ (c : ℚ_[p]) a, P (c • M.of a)) {x} (hx : x ∈ M.cone) : P x := by
  change _ ∈ (M.cone : Set M.A) at hx
  refine closure_minimal ?_ hc (M.cone_def ▸ hx)
  rintro _ ⟨y,rfl⟩
  obtain ⟨n,a,h⟩ := Invert.clear y
  rw [invt_scale M.of h]; exact hp _ _

lemma cone_norm_lo {x} (hx : x ∈ M.cone) : ‖M.lo x‖ = ‖x‖ :=
  M.cone_induction _ (isClosed_eq M.continuous_lo.norm continuous_norm)
    (fun _ _ => by rw [map_smul,norm_smul,norm_smul,norm_of,val_of]) hx

lemma cone_shift (x) : M.shift x ∈ M.cone :=
  bt_induction _ (M.closed_cone.preimage M.shift_continuous)
    (fun a => by rw [shift_of]; exact M.cone_of _)
    (fun _ _ hx => by rw [map_smul]; exact M.cone.smul_mem hx _)
    (fun _ _ hx hy => by rw [map_add]; exact M.cone.add_mem hx hy) x

lemma cone_t (e) : M.t e ∈ M.cone := M.cone.smul_mem (M.cone_shift _) _

/-! ## Frobenius maps -/

private lemma phi_pi : (p : V) ∣ PD.of ⊤ ⊤ (Ainf.φ (Ainf.teich (piT p))) := by
  have h : Ainf.ξ (eps p) ∣ Ainf.teich (piT p) - p :=
    (Ainf.full_zero (PA.whole_int p _) _ _).mp (by
      rw [map_sub,map_natCast,← sharp_eq,sharp_piT,sub_self])
  have g := (PD.φξ_dvd ⊤ ⊤ (eps p)).trans (map_dvd (PD.of ..) (map_dvd _ h))
  rwa [map_sub,map_natCast,map_sub,map_natCast,dvd_sub_self_right] at g

private lemma phi_teich {a : T} (m : ℕ) (ha : ‖emb a‖ ≤ (p : ℝ)⁻¹ ^ m) :
    ‖BT.of ⊤ (Ainf.φ (Ainf.teich a))‖ ≤ (p : ℝ)⁻¹ ^ m := by
  have h : piT p ^ m ∣ a := dvd_emb.mpr (by rwa [map_pow,norm_pow,norm_piT])
  have g := map_dvd (PD.of ⊤ ⊤) (map_dvd Ainf.φ (map_dvd Ainf.teich h))
  rw [map_pow,map_pow,map_pow] at g
  rw [← BT.inc_of, ← Padic.norm_p, BT.norm_dvd]
  exact (pow_dvd_pow_of_dvd phi_pi m).trans g

private lemma phi_teich_le (a : T) :
    ‖BT.of ⊤ (Ainf.φ (Ainf.teich a))‖ ≤ p * ‖emb a‖ ^ M.R.r := by
  by_cases ha : a = 0
  · rw [ha,teich_zero,map_zero,map_zero,norm_zero]; positivity
  have hp := (primeFacts p).2
  have h := norm_pos_iff.mpr ((map_ne_zero_iff _ emb_inj).mpr ha)
  obtain ⟨m,h1,h2⟩ := exists_nat_pow_near_of_lt_one h (norm_emb _) (inv_pos.mpr hp.2.1) hp.2.2
  refine (phi_teich m h2).trans ?_
  rw [← inv_mul_le_iff₀ hp.2.1, ← pow_succ']
  exact h1.le.trans (by simpa using Real.rpow_le_rpow_of_exponent_ge h (norm_emb _) M.upper.le)

private lemma phi_le (x) : ‖BT.of ⊤ (Ainf.φ x)‖ ≤ p * ‖M.of x‖ := by
  let f : B →+* C := (BT.of ⊤).comp Ainf.φ.toRingHom
  refine le_of_tendsto' (expand_limit f (fun _ => BT.norm_of_le ..) x).norm fun n =>
    norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun i _ => ?_)
  rw [← map_natCast (algebraMap ℚ_[p] C), ← map_pow, ← Algebra.smul_def, norm_smul,norm_pow,
    norm_p,norm_of]
  refine (mul_le_mul_of_nonneg_left (M.phi_teich_le _) (by positivity)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (M.R.wt_le x i) (by positivity)

private lemma cone_lift {Y : Type*} [NormedCommRing Y] [NormedAlgebra ℚ_[p] Y] [CompleteSpace Y]
    (f : B →+* Y) (R : ℝ) (hf : ∀ a, ‖f a‖ ≤ R * ‖M.of a‖) :
    ∃ g : M.cone →ₐ[ℚ_[p]] Y, Continuous g ∧ ∀ x, g (M.denseMap x) = invt f x := by
  refine extend p _ M.dense_cone _ R fun x => ?_
  obtain ⟨n,a,h⟩ := Invert.clear x
  change _ ≤ R * ‖(M.denseMap x : M.A)‖
  rw [denseMap_val,invt_scale _ h,invt_scale _ h,norm_smul,norm_smul,mul_left_comm R]
  exact mul_le_mul_of_nonneg_left (hf a) (norm_nonneg _)

/-- If Euclidean-annulus points are represented symbolically by endpoints,
this attaches a crystalline value to the successor of every point in cone.
Its shift represents the next successor. -/
lemma successor {x} (hx : x ∈ M.cone) :
    ∃ (z : M.A) (y : C), M.hi x = M.lo z ∧ M.eval z = BT.pos y ∧ M.hi z = M.lo (M.shift y) := by
  obtain ⟨f,cf,hf⟩ := M.cone_lift (M.of.comp Ainf.φ.toRingHom) 1 (fun a => by
    change ‖M.of (Ainf.φ a)‖ ≤ _
    rw [one_mul,norm_of,norm_of]
    exact M.R.valB_φ_le a)
  obtain ⟨g,cg,hg⟩ := M.cone_lift ((BT.of ⊤).comp Ainf.φ.toRingHom) p M.phi_le
  let u : M.cone := ⟨x,hx⟩
  have h (v) :
      M.hi (M.denseMap v) = M.lo (f (M.denseMap v)) ∧
      M.eval (f (M.denseMap v)) = BT.pos (g (M.denseMap v)) ∧
      M.hi (f (M.denseMap v)) = M.lo (M.shift (g (M.denseMap v))) := by
    obtain ⟨n,a,h⟩ := Invert.clear v
    rw [hf,hg,denseMap_val,invt_scale _ h,invt_scale _ h,invt_scale _ h]
    simp only [RingHom.comp_apply,map_smul,hi_of,eval_of,BT.pos_of,shift_of]
    exact ⟨rfl,trivial,trivial⟩
  change ∃ z y, M.hi ↑u = M.lo z ∧ _
  refine ⟨f u,g u, M.dense_cone.induction_on u (isClosed_eq
    (M.continuous_hi.comp continuous_subtype_val) (M.continuous_lo.comp cf))
      (fun v => (h v).1), BPos.proj_ext (fun n => ?_),
      M.dense_cone.induction_on u (isClosed_eq (M.continuous_hi.comp cf)
        (M.continuous_lo.comp (M.shift_continuous.comp cg))) (fun v => (h v).2.2)⟩
  rw [BT.proj_pos]
  exact M.dense_cone.induction_on u (isClosed_eq ((M.proj_continuous n).comp cf)
    ((BT.continuous_lower _).comp cg)) (fun v => by rw [(h v).2.1,BT.proj_pos])

/-! ## Contraction -/

lemma hi_approx_lo {y} (hy : y ∈ M.cone) :
    M.lo y ∈ closure (M.hi '' (M.cone : Set M.A)) := by
  refine M.cone_induction _ (isClosed_closure.preimage M.continuous_lo) ?_ hy
  intro c a
  obtain ⟨x,rfl⟩ := Ainf.φ.surjective a
  exact subset_closure ⟨_,M.cone.smul_mem (M.cone_of x) c, by rw [map_smul,hi_of,map_smul]⟩

lemma small_hi {x} {r : ℝ} (hr : 0 < r) (hx : ‖M.hi x‖ ≤ r) :
    ∃ y ∈ M.cone, ‖x - y‖ ≤ r := by
  obtain ⟨s,a,h⟩ := M.approx x hr
  have hb := bound_move (y:=M.hi (M.poly s a)) (by
    rw [← map_sub]; exact (M.norm_hi_le _).trans h.le) hx
  let t := s.filter (fun i => ‖a i‖ ≤ 1)
  let u := s.filter (fun i => ¬ ‖a i‖ ≤ 1)
  refine ⟨M.poly t a, M.cone.sum_mem (fun i hi => M.cone_mon _ (Finset.mem_filter.mp hi).2),
    tri h.le ?_⟩
  have e : M.poly t a + M.poly u a = M.poly s a := Finset.sum_filter_add_sum_filter_not ..
  rw [← e,add_sub_cancel_left,poly]
  refine norm_sum_le_of_forall_le_of_nonneg hr.le (fun i hi => ?_)
  obtain ⟨hi,ha⟩ := Finset.mem_filter.mp hi
  rw [norm_A]
  refine (max_le ?_ le_rfl).trans ((M.high.term_le _ hi).trans hb)
  rw [norm_lo_mon,norm_hi_mon]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀
    (Real.one_le_rpow (le_of_not_ge ha) M.R.pos.le) (primeFacts p).1.ne_zero) (by positivity)

lemma near_cone {x y} (hy : y ∈ M.cone) {r : ℝ} (hr : 0 < r) (h : ‖M.hi x - M.lo y‖ ≤ r) :
    ∃ z ∈ M.cone, ‖x - z‖ ≤ r := by
  obtain ⟨_,⟨v,hv,rfl⟩,e⟩ := Metric.mem_closure_iff.mp (M.hi_approx_lo hy) r hr
  rw [dist_eq_norm] at e
  obtain ⟨z,hz,ez⟩ := M.small_hi (x:=x-v) hr (by rw [map_sub]; exact tri h e.le)
  exact ⟨v+z,M.cone.add_mem hv hz, by rwa [← sub_sub]⟩

lemma cone_family {ι : Type*} (s : ι → ι) (c : ι → ℚ_[p]) (hc : ∀ i, ‖c i‖ ≤ (p : ℝ)⁻¹)
    (x : ι → M.A) (hx : ∀ i, M.hi (x i) = c i • M.lo (x (s i)))
    (R : ℝ) (hR : 0 < R) (hb : ∀ i, ‖x i‖ ≤ R) (i) :
    x i ∈ M.cone := by
  have hp := (primeFacts p).2
  have hn := inv_pos.mpr hp.2.1
  have h (n : ℕ) : ∃ y ∈ M.cone, ‖x i - y‖ ≤ (p : ℝ)⁻¹ ^ n * R := by
    induction n generalizing i with
    | zero => exact ⟨0,M.cone.zero_mem,by simpa using hb i⟩
    | succ n ih =>
      obtain ⟨y,hy,e⟩ := ih (s i)
      refine M.near_cone (M.cone.smul_mem hy (c i)) (by positivity) ?_
      rw [hx,map_smul, ← smul_sub, ← map_sub,norm_smul,pow_succ', mul_assoc]
      exact mul_le_mul (hc i) ((M.norm_lo_le _).trans e) (norm_nonneg _) hn.le
  refine M.closed_cone.closure_subset (Metric.mem_closure_iff.mpr fun ε he => ?_)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos he hR) hp.2.2
  obtain ⟨y,hy,e⟩ := h n
  exact ⟨y,hy,by rw [dist_eq_norm]; exact e.trans_lt ((lt_div_iff₀ hR).mp hn)⟩

end Frame
end OAI.NumberTheory.Transcendence.FF.Construction
