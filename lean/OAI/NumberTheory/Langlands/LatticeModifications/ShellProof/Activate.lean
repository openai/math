module

import OAI.NumberTheory.Langlands.CAT0Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.Lit
import OAI.NumberTheory.Langlands.LatticeModifications.RipeAPI

/-!
# Activation: play and fit calibration
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.ShellProof
open Period Traj EN Digit Compression ArithmeticIntersections.Meters

open Real
variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : Geo finiteKit} {P : PhysicalModel p H} {w : ℝ}
    {M : Lab finiteKit} {z : Msg ι Unit M}
    {m : Micro} {K : ℝ}
    {E F : Env p ι} {T : Traj p ι} {a : Bool → ℝ → Fr p ι}
    {x y : State H E.lab.lab} {s t : ℝ}
    [Deps]

lemma litPoint (k : Player P w) (ht : 0 ≤ t) (h : E.Bounds T t) :
    Lit P E (fun _ => T.M) t (E.point P T.M t) :=
  ⟨ht,fun _ => h.bounds,pt P E T.M t,state k ht h.bounds,le_rfl,le_rfl⟩

lemma litRead (k : Player P w) {x : E.Shell} (h : E.Fits (a false) (a true) t x) :
    Lit P E a t (E.read P x) := by
  refine ⟨h.nonneg,?_,_,state_emOf k h.window.valid,?_,?_⟩
  · rintro (_|_); exacts [h.lo_bounds,h.hi_bounds]
  · rw [Em.le_def,state_emOf k h.window.valid,state k h.nonneg h.lo_bounds]
    exact ((emulates E k).emit h.window.valid (valid h.nonneg h.lo_bounds)).mpr h.lo_gap
  · rw [Em.le_def,state_emOf k h.window.valid,state k h.nonneg h.hi_bounds]
    exact ((emulates E k).emit (valid h.nonneg h.hi_bounds) h.window.valid).mpr h.hi_gap

omit [Deps] in
lemma exists_env (h : T.Bounded K) (t : ℝ) :
    ∃ E : Env p ι, E.Bounds T t := by
  obtain ⟨_,_,_,_,b,_⟩ := h
  obtain ⟨E,e,j⟩ := env T.Λ b.step t
  exact ⟨E,e,j⟩

namespace Setup
variable (s₀ : Setup m K P w z)
include s₀

omit [Deps] in
lemma cover (h : T.Bounded K) (j : E.Bounds T t) :
    ∃ F, Spot m K P w z F (fun _ => T.M) ∧ F.Bounds T t ∧ F.Finer E := by
  obtain ⟨d,hd,test⟩ := h
  obtain ⟨G,b,th⟩ := test.bounds
  obtain ⟨F,f,g⟩ := common (j.eq.trans b.eq.symm)
  exact ⟨F,⟨s₀,G,g,th,d,hd,b.bounds,b.bounds⟩,
    ⟨f.eq.trans j.eq,widen f j.bounds⟩,f⟩

lemma cover_test (h : T.Bounded K) (ht : 0 ≤ t) (j : E.Bounds T t) :
    cost z E.dest t (E.point P T.M t) ≤ m.soot * t * w ∧
    red z E.dest t (E.point P T.M t) ≤ m.lg ^ 120 * t * √w := by
  obtain ⟨F,c,b,f⟩ := s₀.cover h j
  have l := litPoint s₀.k ht b
  have r := refines s₀.k f ht j.bounds
  have o := s₀.ok (litPoint s₀.k ht j)
  exact ⟨(o.structural.precision (mark F) r).2.2.ge.trans (c.cheap l),
    (o.r.precision (mark F) r).ge.trans (c.reduced l)⟩

lemma plays_at (ht : 0 ≤ t) (j : E.Bounds T t) :
    played P z T.Λ T.M t = compress z E.dest t (E.point P T.M t) :=
  plays s₀.k s₀.hz.valid ht j.bounds j.eq

lemma plays_norm (h : T.Bounded K) (ht : 0 ≤ t) :
    |dist (played P z T.Λ T.M t) 0 ^ 2 - (z.disp H w + T.mean) * t ^ 2 * w| ≤
      m.soot * t ^ 2 * w := by
  obtain ⟨_,b⟩ := exists_env h t
  obtain ⟨E,c,j,_⟩ := s₀.cover h b
  rw [s₀.plays_at ht j]
  have z0 := s₀.ok (litPoint s₀.k (le_refl _) (E := E) (T := T)
    ⟨j.eq,j.bounds.mono ht⟩)
  have q : (z.disp H w + T.mean) * t ^ 2 * w =
      calPair w z E.dest t (E.point P T.M t) 0 0 := by
    rw [calPair, E.cal_eq s₀.hz.valid, ← (z0.calib.zero rfl).1,
      distance s₀.k le_rfl ht j.bounds, E.rate_eq j.eq]
    ring
  rw [q]; exact c.norm_test (litPoint s₀.k ht j)

lemma plays_radial (h : T.Bounded K) (ht : 0 ≤ t) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    dist (played P z T.Λ T.M (r*t)) (interp 0 (played P z T.Λ T.M t) r) ≤
      m.soot ^ 2 * (r*t) * √w := by
  obtain ⟨_,b⟩ := exists_env h t
  obtain ⟨E,c,j,_⟩ := s₀.cover h b
  have j' : E.Bounds T (r*t) := ⟨j.eq,j.bounds.mono (by nlinarith [hr.2])⟩
  have j0 : E.Bounds T 0 := ⟨j.eq,j.bounds.mono ht⟩
  have hn := mul_nonneg hr.1 ht
  have eq := congrArg Em.state (interp_pt s₀.k le_rfl ht j0.bounds j.bounds hr.1 hr.2)
  rw [Em.state_interp, mul_zero, zero_add, state s₀.k ht j.bounds,
    state s₀.k hn j'.bounds, state s₀.k le_rfl j0.bounds,
    ((s₀.ok (litPoint s₀.k le_rfl j0)).calib.zero rfl).1] at eq
  rw [s₀.plays_at hn j', s₀.plays_at ht j, ← eq]
  exact c.radial (litPoint s₀.k ht j) hr

omit [Deps] [DecidableEq ι] in
lemma step {u} (hs : z.smooth = some u) (j : ℤ) :
    Setup m K P w (z.step u j) :=
  { s₀ with hz := s₀.hz.step hs j }

lemma step_low (h : T.Bounded K) (ht : 0 ≤ t)
    {u} (hs : z.smooth = some u) (j : ℤ) (hj : |u.scale.step j| ≤ 1) :
    (speed H w u.scale * |u.scale.step j| -
      2 * thermalC * (u.scale.d.val * u.scale.step j) ^ 2 - m.soot) * t * √w ≤
      dist (played P z T.Λ T.M t) (played P (z.step u j) T.Λ T.M t) := by
  obtain ⟨d,hd,b⟩ := h
  obtain ⟨E,q,th⟩ := b.bounds
  obtain ⟨r,hr,r1,rt⟩ := short t hd
  have hn := mul_nonneg hr.le ht
  have v : E.Bounds T (r*t) := ⟨q.eq,q.bounds.mono rt⟩
  have lb := (PatchAPI.laws.single s₀.large.accuracy s₀.large.size
    (patch s₀.large.big s₀.hz v.ok th) s₀.k.good (caps s₀.k hn v.bounds)).2 hs j hj
  rw [inv_inv,← s₀.plays_at hn v,← (s₀.step hs j).plays_at hn v] at lb
  have a := s₀.plays_radial ⟨d,hd,b⟩ ht (r := r) ⟨hr.le,r1⟩
  have c := (s₀.step hs j).plays_radial ⟨d,hd,b⟩ ht (r := r) ⟨hr.le,r1⟩
  rw [dist_comm] at c
  have bound := lb.trans ((dist_triangle _ _ _).trans
    (add_le_add a ((dist_triangle _ _ _).trans
      (add_le_add (dist_interp_interp_le _ _ _ _ hr.le r1) c))))
  rw [dist_self] at bound
  refine (mul_le_mul_iff_right₀ hr).mp ?_
  linear_combination bound + (r*t*√w)*s₀.large.split

omit s₀ [Deps] [Fintype ι] in
lemma step_step (z : Msg ι Unit M) (u : Smooth ι M) (i j : ℤ) :
    (z.step u i).step u (j-i) = z.step u j := by
  simp only [Msg.step]
  congr 1
  funext v
  refine Prod.ext (funext fun k => ?_) rfl
  simp [Smooth.offset,Scale.step]
  split <;> ring

omit [Deps] in
lemma spot {lo hi} (b : E.Bracket K lo hi) : Spot m K P w z E (fun i => cond i hi lo) :=
  ⟨s₀,b⟩

lemma lit {lo hi} {x : E.Shell} (hx : E.Fits lo hi t x) :
    Lit P E (fun i => cond i hi lo) t (E.read P x) :=
  litRead s₀.k hx

theorem laws : ShellLaws m K P w z where
  toPlayLaws := playProof s₀.k
  ripe := s₀.hz
  disp := s₀.hz.disp s₀.k.good s₀.large.thermal
  thick_base := thick_base s₀.hz
  mean h := (mean s₀.hz h).trans
    (pow_le_pow_right₀ ((one_le_pow₀ (by norm_num)).trans s₀.large.big) (by decide))
  played_zero h := by
    obtain ⟨_,b⟩ := exists_env h 0
    rw [s₀.plays_at le_rfl b]
    exact ((s₀.ok (litPoint s₀.k le_rfl b)).calib.zero rfl).2.1
  radial h t r ht hr := (s₀.plays_radial h ht hr).trans (by
    have := mul_nonneg hr.1 ht
    gcongr
    exact s₀.large.low')
  norm_sq h _ ht := s₀.plays_norm h ht
  played_cost h _ ht _ b := (s₀.cover_test h ht b).1
  played_red h _ ht _ b := (s₀.cover_test h ht b).2
  step_lower h _ ht _ hs i j hij := by
    have lb := (s₀.step hs i).step_low h ht hs (j-i) hij
    rwa [step_step] at lb
  step_upper h t ht _ hs i j := by
    obtain ⟨_,b⟩ := exists_env h t
    rw [(s₀.step hs i).plays_at ht b,(s₀.step hs j).plays_at ht b]
    exact (s₀.ok (litPoint s₀.k ht b)).y.step hs i j
  fit_cost b _ _ hx := (s₀.spot b).cheap (s₀.lit hx)
  fit_red b _ _ hx := (s₀.spot b).reduced (s₀.lit hx)
  fit_bound b _ _ hx := (s₀.spot b).bound (s₀.lit hx)
  fit_norm_le b _ _ hx := (s₀.spot b).norm_le (s₀.lit hx) le_rfl
  fit_chord_cost b _ _ _ _ hx hy _ hr :=
    (s₀.spot b).cheap ((s₀.lit hx).mix s₀.k (s₀.lit hy) hr.1 hr.2)
  fit_pair b _ _ _ _ hx hy := by
    rw [sub_sq_comm, ← (moves s₀.k s₀.hz.valid).calPair_read _ _ hx.window.valid hy.window.valid]
    exact (s₀.spot b).pair (s₀.lit hx) (s₀.lit hy)
  fit_norm b t x hx := by
    have q := (s₀.spot b).norm_test (s₀.lit hx)
    rw [calPair, Env.cal_eq _ s₀.hz.valid, sub_sq_comm, sub_zero,
      (moves s₀.k s₀.hz.valid).read_norm _ hx.window.valid] at q
    rw [mul_comm w] at q
    rw [add_mul]
    exact q

end Setup

theorem shellProof : ShellAPI where
  fire := by
    filter_upwards [eventually_large] with m large
    constructor
    · intro p ι _ _ H M K P w z k hz
      exact Setup.laws ⟨large,k,hz⟩
    · intro p ι _ _ M K z hz E
      exact patch large.big hz
  moves k hz := moves k hz

end OAI.NumberTheory.Langlands.LatticeModifications.ShellProof
