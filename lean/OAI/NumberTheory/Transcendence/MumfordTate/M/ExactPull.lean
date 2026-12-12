module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactConn
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactFort

/-!
# Pullback along powers
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH

namespace Power

variable {B C : L.Base} {e : ℕ} (h : Power B C e)

/-! ## Clearing denominators -/

lemma evQ_expand (z) (q : ℚ[X]) :
    evQ z (expand ℚ e q) = evQ (z ^ e) q := by
  rw [expand_eq_comp_X_pow]
  exact (eval₂_comp _).trans (by rw [eval₂_pow, eval₂_X]; rfl)

lemma zero_expand (he : 0 < e) (q : ℚ[X]) :
    (expand ℚ e q).eval 0 = q.eval 0 := by
  rw [expand_eq_comp_X_pow, eval_comp, eval_pow, eval_X, zero_pow he.ne']

include h in
lemma dvd : expand ℚ e C.tailPoly ∣ B.tailPoly := by
  have hz : (expand ℚ e C.tailPoly).eval 0 = 1 := by
    rw [zero_expand h.pos, C.tailPoly_zero]
  have sep : (expand ℚ e C.tailPoly).Separable := by
    unfold Polynomial.Separable
    rw [expand_eq_comp_X_pow, derivative_comp, derivative_X_pow,
      ← expand_eq_comp_X_pow, ← expand_eq_comp_X_pow]
    refine IsCoprime.mul_right (.mul_right ?_ (.pow_right (.symm ?_)))
      (IsCoprime.map C.tailPoly_sep (expand ℚ e).toRingHom)
    · have u : IsUnit (e : ℚ) := Ne.isUnit (by exact_mod_cast h.pos.ne')
      exact ⟨0, _, (by rw [zero_mul, zero_add]; exact Units.inv_mul (u.map Polynomial.C).unit)⟩
    · refine irreducible_X.coprime_iff_not_dvd.mpr ?_
      rw [X_dvd_iff, coeff_zero_eq_eval_zero, hz]
      exact one_ne_zero
  have sc : ((expand ℚ e C.tailPoly).map (algebraMap ℚ ℂ)).Separable := sep.map
  rw [← Polynomial.map_dvd_map' (algebraMap ℚ ℂ)]
  refine (IsAlgClosed.splits _).dvd_of_roots_le_roots sc.ne_zero
    ((Multiset.le_iff_subset (nodup_roots sc)).mpr ?_)
  intro z hroot
  rw [mem_roots sc.ne_zero, IsRoot, ← evQ_eq] at hroot
  rw [mem_roots (Polynomial.map_ne_zero B.tailPoly_sep.ne_zero), IsRoot, ← evQ_eq]
  by_contra hne
  have hzn : z ≠ 0 := by
    rintro rfl
    rw [evQ_zero, hz, map_one] at hroot
    exact one_ne_zero hroot
  have hb : z ∈ B.plane := by
    rw [plane_iff, B.d_eq_tail, map_mul, evQ_X]
    exact mul_ne_zero hzn hne
  apply (plane_iff (z ^ e)).mp (h.ordinary ⟨z,hb⟩)
  rw [C.d_eq_tail, map_mul, evQ_X, ← evQ_expand, hroot, mul_zero]

def factor : ℚ[X] := h.dvd.choose

lemma tail_factor : B.tailPoly = expand ℚ e C.tailPoly * h.factor :=
  h.dvd.choose_spec

lemma factor_zero : h.factor.eval 0 = 1 := by
  have s := B.tailPoly_zero
  rwa [h.tail_factor, eval_mul, zero_expand h.pos, C.tailPoly_zero, one_mul] at s

/-! ## The ring map -/

include h in
lemma denominator :
    IsUnit (algebraMap ℚ[X] B.line.R (expand ℚ e C.line.d)) := by
  rw [C.d_eq_tail, map_mul, map_mul, expand_X, map_pow]
  refine (B.t_unit.pow _).mul (isUnit_of_dvd_unit (_root_.map_dvd _ ?_) B.line.d_unit)
  rw [B.d_eq_tail]
  exact h.dvd.trans (dvd_mul_left ..)

def algebra : C.line.R →+* B.line.R :=
  IsLocalization.Away.lift C.line.d
    (g := (algebraMap ℚ[X] B.line.R).comp (expand ℚ e).toRingHom) h.denominator

lemma algebra_t : h.algebra C.line.t = B.line.t ^ e := by
  rw [algebra, Line.t, IsLocalization.Away.lift_eq, RingHom.comp_apply]
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, expand_X, map_pow]
  rfl

lemma ext_R {R : Type*} [CommRing R] {f g : B.line.R →+* R} (t : f B.line.t = g B.line.t) :
    f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers B.line.d)
    (Polynomial.ringHom_ext' (Subsingleton.elim ..) t)

lemma ev_algebra (r : Route B) :
    r.evR.comp h.algebra = (h.route r).evR := by
  apply ext_R
  rw [RingHom.comp_apply, h.algebra_t, map_pow, r.evR_t, Route.evR_t]
  rfl

variable {m n : Type}

lemma ev_algebra_mat (r : Route B) (A : Matrix m n C.line.R) :
    (A.map h.algebra).map r.evR = A.map (h.route r).evR :=
  Matrix.ext fun _ _ => DFunLike.congr_fun (h.ev_algebra r) _

/-! ## Path and chain rule -/

open Path.Homotopic.Quotient

lemma route_pre (p : B.Loop) (r : Route B) :
    h.route (pre p r) = pre (h.loop p) (h.route r) := by
  simp [route, pre, loop, path, trans_assoc]

lemma eventually_direct (x : B.plane) :
    ∀ᶠ y in 𝓝 x, (direct x y).map h.map = direct _ _ := by
  obtain ⟨d,hd,hs⟩ := Metric.isOpen_iff.mp (isOpen_U _) _ (h.map x).prop
  have ho := Metric.isOpen_ball (x := (h.map x : ℂ)) (ε := d) |>.preimage
    (continuous_id'.pow e)
  filter_upwards [eventually_segment_subset_U x,
    continuous_subtype_val.continuousAt.eventually
      (eventually_segment_subset ho (by
        rw [segment_same]
        exact Set.singleton_subset_iff.mpr (Metric.mem_ball_self hd)))] with y hy hseg
  rw [direct_eq hy, segPath, ← mk_map]
  exact eq_direct (convex_ball ..) hs (fun t => hseg (segPathRep_mem _ t))

lemma eventually_route (r : Route B) :
    ∀ᶠ z in 𝓝 r.z, h.route (r.near z) = (h.route r).near (z ^ e) := by
  filter_upwards [(tendsto_toU r.x).eventually (h.eventually_direct r.x),
    eventually_coe_toU r.x] with z hz he
  have ex : toU C.poles (z ^ e) = h.map (toU B.poles z) :=
    (congrArg (fun z => toU C.poles (z ^ e)) he.symm).trans
      (toU_coe (h.map _))
  simp only [route, Route.near, path]
  rw [ex]
  simp [hz, trans_assoc]

def diff (e : ℕ) (r : Route B) : ℂ := (e : ℂ) * r.z ^ (e - 1)

lemma chain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f f' : Route C → E} (hf : HasD f f') :
    HasD (fun r => f (h.route r)) (fun r => diff e r • f' (h.route r)) := by
  intro r
  exact ((hf (h.route r)).scomp r.z (hasDerivAt_pow e _)).congr_of_eventuallyEq
    ((h.eventually_route r).mono fun _ => congrArg f)

/-! ## Connections and denominators -/

/-- Pullback of connection form (`Power.potential` in Origin). -/
def transform (N : Potential C n) : Potential B n :=
  fun r => diff e r • N (h.route r)

lemma transform_log (N : Potential C n) (r : Route B) :
    r.z • h.transform N r = (e : ℂ) • (h.route r).z • N (h.route r) := by
  rw [transform, diff, smul_smul, mul_left_comm, ← pow_succ', Nat.sub_add_cancel h.pos,
    smul_smul]
  rfl

def logMatrix (e : ℕ) (N : Matrix n n ℚ[X]) : Matrix n n ℚ[X] :=
  (e : ℚ[X]) • N.map (expand ℚ e)

lemma conn_expand (q : ℚ[X]) (N : Matrix n n ℚ[X]) (z) :
    conn (expand ℚ e q) (logMatrix e N) z = (e : ℂ) • conn q N (z ^ e) := by
  have he : (N.map (expand ℚ e)).map (evQ z) = N.map (evQ (z ^ e)) :=
    Matrix.ext fun _ _ => evQ_expand z _
  rw [conn, logMatrix, Matrix.map_smul' _ _ _ (map_mul _), map_natCast,
    he, evQ_expand, smul_comm]
  rfl

def finiteMatrix (N : Matrix n n ℚ[X]) : Matrix n n ℚ[X] :=
  h.factor • logMatrix e N

lemma cuspRes_finiteMatrix (N : Matrix n n ℚ[X]) :
    cuspRes (h.finiteMatrix N) = (e : ℚ) • cuspRes N :=
  Matrix.ext fun i j => by
    change (h.factor * ((e : ℚ[X]) * expand ℚ e (N i j))).eval 0 = _
    rw [eval_mul, h.factor_zero, one_mul, eval_mul, zero_expand h.pos, eval_natCast]
    rfl

lemma _root_.OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis.conn_scale
    (p q : ℚ[X]) (N : Matrix n n ℚ[X]) (z) (hp : evQ z p ≠ 0) :
    conn (q * p) (p • N) z = conn q N z := by
  rw [conn, map_mul, mul_inv, Matrix.map_smul' _ _ _ (map_mul _),
    smul_smul, mul_assoc, inv_mul_cancel₀ hp, mul_one]
  rfl

lemma transform_finite (N : Matrix n n ℚ[X]) :
    h.transform (finiteConn C N) = finiteConn B (h.finiteMatrix N) := by
  funext r
  have ht := r.tail_ne
  rw [h.tail_factor, map_mul] at ht
  apply smul_right_injective _ r.z_ne
  dsimp only
  rw [h.transform_log, finite_log, finite_log, finiteMatrix, h.tail_factor,
    conn_scale _ _ _ _ (right_ne_zero_of_mul ht), conn_expand]
  rfl

lemma transform_reciprocal (q : ℚ[X]) (N : Matrix n n ℚ[X]) :
    h.transform (reciprocal C q N) =
      reciprocal B (expand ℚ e q) (logMatrix e N) := by
  funext r
  apply smul_right_injective _ r.z_ne
  dsimp only
  rw [h.transform_log, reciprocal_log, reciprocal_log, conn_expand, inv_pow, smul_neg]
  rfl

include h in
lemma denom {q : ℚ[X]} (hq : InvDenom C q) :
    InvDenom B (expand ℚ e q) where
  zero := (zero_expand h.pos q).trans hq.zero
  nonzero z := by
    rw [evQ_expand, inv_pow]
    exact hq.nonzero (h.map z)

/-! ## Journeys, maps -/

def strand (f : Strand C m n) : Strand B m n where
  b := f.b
  d := f.d.map h.algebra

open scoped Matrix.Norms.Elementwise

variable [Fintype m] [Fintype n]
    {N : Potential C n}

lemma horizontal {M : Potential C m} {T} (ht : Horizontal M N T) :
    Horizontal (h.transform M) (h.transform N) (T.map h.algebra) := by
  refine (h.chain ht.hasD).replace (fun r => (h.ev_algebra_mat _ _).symm) (fun r => ?_)
  rw [smul_sub, transform, transform, h.ev_algebra_mat, Matrix.mul_smul, Matrix.smul_mul]

variable [DecidableEq m] [DecidableEq n]

lemma regular (hr : Regular N) : Regular (h.transform N) := by
  obtain ⟨q,hq,M,T,ht⟩ := hr
  refine ⟨_, h.denom hq, logMatrix e M, GeneralLinearGroup.map h.algebra T, ?_⟩
  rw [← h.transform_reciprocal]
  exact h.horizontal ht

def pull (J : Journey C n) : Journey B n where
  mon p := J.mon (h.loop p)
  P r := J.P (h.route r)

variable {J : Journey C n}

lemma travels (hj : J.Travels) : (h.pull J).Travels := by
  intro p r
  dsimp only [pull]
  rw [h.route_pre, hj]

lemma runs (hj : J.Runs N) : (h.pull J).Runs (h.transform N) :=
  (h.chain hj.hasD).replace (fun _ => rfl) (fun r => by
    rw [smul_neg, transform, Matrix.smul_mul]
    rfl)

lemma connects {I : Journey C m} {f : Strand C m n} (hf : f.Connects I J) :
    (h.strand f).Connects (h.pull I) (h.pull J) := by
  intro r
  dsimp only [pull, strand]
  rw [h.ev_algebra_mat, hf]

end Power
end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
