module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Rig
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Heating from per-slot guarantees
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open scoped Ac
open Lab Bays

variable [GenericKit.{0}] [VelocityKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes}
variable {m : Micro} {B : ℝ} {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {h : Chassis c}


open EN Real

variable {G : Geo K} {J L : Lab K}

lemma beta_beam_push (x : Echo G J) (e : Gate J L) (a b : State G J) :
    beta (x.push e).dir (push e a) (push e b) = beta x.dir a b :=
  congrArg Neg.neg (x.dir_busemann_map _ (push e) (Isometry.of_dist_eq (dist_push e))
    (by intros; rfl) _ _)

lemma ray_beam_push (x : Echo G J) (e : Gate J L) (a : State G J) {u : ℝ} (hu : 0 ≤ u) :
    (x.push e).dir.ray (push e a) u = push e (x.dir.ray a u) :=
  x.dir_ray_map _ _ (Isometry.of_dist_eq (dist_push e)) (by intros; rfl) _ hu

lemma beta_beam_tens (x : Echo G J) (y : Echo G L) (a b : State G J)
    (c d : State G L) :
    beta (x.tens y).dir (a ⊗ₑ c) (b ⊗ₑ d) = beta x.dir a b + beta y.dir c d := by
  rw [beta,beta,beta,RayBeam.dir_busemann_tens,neg_add]

lemma beta_beam_pi {ι : Type*} [Fintype ι] {D : ι → Lab K} (p : Parts J D)
    (x : ∀ i, Echo G (D i)) (a b : ∀ i, State G (D i)) :
    beta (RayBeam.pi p x).dir (tensPi p a) (tensPi p b) =
      ∑ i, beta (x i).dir (a i) (b i) := by
  simp only [beta,RayBeam.dir_busemann_pi,Finset.sum_neg_distrib]


lemma Reel.wt_eq (R : Reel c) (m : Micro) (j : R.Packet) :
    R.wt m j = workerClock m * R.rate j := by unfold Reel.wt workerClock; ring

namespace Rig

variable {R : Reel c} {w : Stock m} {b : Band h R} {k : Hire w R} {t : Tuner} {D : ℝ}
    (r : Rig A t b k) (v : Vocalist A p C)

abbrev day (x : w.Songs h p) : Day A t h w :=
  ⟨p,v.geo,v.choir,x⟩

abbrev rider (x : w.Songs h p) := (day (t:=t) v x).rider k

private lemma current_spool (ht : v.tuner = t) (x : w.Songs h p) :
    (r.vault B D).current v x =
      (((day v x).bus k).tens (r.spool.idle (day v x))).push r.link := by
  subst t
  rw [← r.spool.exact]
  exact echo_ext fun u => push_trans _ _ _

structure Charged (B D : ℝ) : Prop extends (r.vault B D).Valid v where
  tuner : v.tuner = t
  total : R.total m ≤ B
  leaves : Fintype.card w.Leaf ≤ m.lg ^ 10
  range (j) : (r.p j).Range r.f v.geo m (R.rate j.1)
  runs {x} : (r.vault B D).Test v x →
    ∀ j, (r.p j).Runs r.f B (R.rate j.1)
      ((day (t:=t) v x).rider k j) (b.note v.choir j (k.film x j))

namespace Charged

variable {r v} (hr : r.Charged v B D) {u : ℝ} (hu : 0 < u)

include hr

private lemma sum_le {g : R.Slot → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ j, g j ≤ (R.rate j.1 : ℝ) * q) :
    workerClock m * (∑ j, g j) ≤ B*q := by
  calc
    _ ≤ workerClock m * (∑ j : R.Slot, (R.rate j.1 : ℝ) * q) := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h j) (by positivity)
    _ = R.total m * q := by
      simp_rw [Reel.total,Reel.wt_eq, ← Finset.sum_mul, ← Finset.mul_sum]
      exact (mul_assoc ..).symm
    _ ≤ _ := by gcongr; exact hr.total

include hu

private lemma span :
    √(workerClock m) * dist 0 ((r.vault B D).base v u) ≤ u * m.M ^ (0.1 : ℝ) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow (√_), sq_sqrt (by positivity)]
  change workerClock m * dist 0 ((r.burner B).base v.geo u) ^ 2 ≤ _
  rw [← r.deck_base, dist_comm, dist_push_zero, dist_tens_zero_sq,
      dist_self,zero_pow (by decide),add_zero,song,← tensPi_zero (.pack _),dist_tensPi]
  refine (hr.sum_le (q:=(u * m.M ^ (0.08 : ℝ)) ^ 2) (by positivity) ?_).trans ?_
  · intro j
    rw [chord,dist_push_zero,dist_comm]
    exact hr.range j u hu
  · growth [hr.fast,hr.cash.hi hr.fast,hr.cash.pos,hu]

variable {x : w.Songs h p} (hx : (r.vault B D).Test v x)

include hx

private lemma center :
    |((r.vault B D).current v x).due m 0 ((r.burner B).base v.geo u) - r.center*u| ≤ u/B^3 := by
  rw [Echo.due,current_spool _ _ hr.tuner,← r.deck_base]
  conv_lhs => arg 1; lhs; rhs; arg 2; rw [← push_zero _ r.link]
  rw [beta_beam_push]
  conv_lhs => arg 1; lhs; rhs; arg 2; rw [← zero_tens_zero]
  rw [beta_beam_tens,beta_self,add_zero,Day.bus,signal,song]
  conv_lhs => arg 1; lhs; rhs; arg 2; rw [← tensPi_zero (.pack _)]
  rw [beta_beam_pi,Rig.center,Finset.sum_mul]
  simp only [Reel.wt_eq,mul_assoc,← Finset.mul_sum,← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul,abs_of_pos (workerClock_pos m)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..)
    (workerClock_pos m).le).trans ?_
  have := hr.cash.pos
  refine (hr.sum_le (q:=u/B^5) (by positivity) ?_).trans (by growth [hr.cash.lo,hu])
  intro j
  rw [← beta_beam_push _ (r.p j).screen,push_zero,chord,push_push_symm,← mul_assoc]
  exact (hr.runs hx j).center hu

private lemma tracks : ∃ z, (r.vault B D).Tracks v x u z := by
  choose z hz using fun j => (hr.runs hx j).warms hu
  let a : Day A t h w := day v x
  refine ⟨(RayBeam.pi (.pack _) z).tens (r.spool.idle a),?_⟩
  let d := reach B u
  have hB := hr.cash.pos
  have hd : 0 < d := by unfold d reach; positivity
  let y (j) := (b.note v.choir j (k.film x j)).point d
  let t (j) := (z j).point d
  change √(workerClock m) * dist
      (((r.vault B D).current v x).dir.ray ((r.burner B).base v.geo u) d)
      ((r.burner B).board u (bench r.g y) (tensPi (.pack _) t ⊗ₑ (r.spool.idle a).point d)) ≤
    d/B^1000
  rw [current_spool _ _ hr.tuner, ← r.deck_base, ← r.deck_board,ray_beam_push _ _ _ hd.le,dist_push,
    RayBeam.dir_ray_tens _ _ _ _ hd.le, RayBeam.dir_ray _ hd.le,dist_tens_tens_right]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,sq_sqrt (by positivity),Day.bus,signal,song,song,
    RayBeam.dir_ray_pi _ _ _ hd.le,dist_tensPi]
  refine (hr.sum_le (q:=(d/B^1002)^2) (by positivity) ?_).trans (by growth [hr.cash.lo,hd])
  intro j
  rw [← dist_push (r.p j).screen,← ray_beam_push _ _ _ hd.le,chord,chord,push_push_symm,push_push_symm]
  exact hz j

omit hx hu

lemma heats : (r.vault B D).Heats v r.center where
  toValid := hr.toValid
  leaves := hr.leaves
  lo := rfl
  hi := rfl
  span := hr.span
  center hx hu := hr.center hu hx
  tracks hx hu := hr.tracks hu hx

end Charged
end Rig
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
