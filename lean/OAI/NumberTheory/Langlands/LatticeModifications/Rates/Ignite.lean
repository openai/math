module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Press.Burner
import OAI.NumberTheory.Langlands.CAT0Line
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Igniting a vault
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

/-- Projection duration for detecting cylinder support. -/
def reach (B u : ℝ) := u * B^2000

namespace Vault

variable (r : Vault A h m B) (v : Vocalist A p C)

/-- Actual gated worker. -/
abbrev current (x : r.w.Songs h p) : Echo v.geo r.M.out := (r.w.actual v x).push r.M.gate

/-- Base heated at time u. -/
abbrev base (u : ℝ) := r.M.base v.geo u

/-- Predicting the current by a rectangle at time u. -/
def Tracks (x : r.w.Songs h p) (u : ℝ) (z : Echo v.geo r.M.rest) :=
  let D := reach B u
  √(workerClock m) * dist ((r.current v x).dir.ray (r.base v u) D)
    (r.M.board u ((r.pool v x).point D) (z.point D)) ≤ D/B^1000

/-- The geometric condition for a vault heater. -/
structure Heats (c : ℝ) : Prop extends r.Valid v where
  leaves : Fintype.card r.w.Leaf ≤ m.lg ^ 10
  lo : r.M.lo = c - 8/B^3
  hi : r.M.hi = c + 8/B^3
  span {u} : 0 < u → √(workerClock m) * dist 0 (r.base v u) ≤ u * m.M ^ (0.1 : ℝ)
  center {x u} : r.Test v x → 0 < u →
    |(r.current v x).due m 0 (r.base v u) - c*u| ≤ u/B^3
  tracks {x u} : r.Test v x → 0 < u → ∃ z, r.Tracks v x u z


abbrev currentCut (x : r.w.Songs h p) :=
  v.rep.fiber.sub.act r.M.gate (r.w.coupon v.vox x)

variable {r v} [BT.AptAPI.{0}] {μ : ℝ} {x : r.w.Songs h p}

lemma current_energy (hx : r.Test v x) : (r.current v x).energy m = r.w.energy :=
  Stock.actual_energy hx.1

lemma Valid.current_bond (h : r.Valid v) (hx : r.Test v x) :
    Bond v m (r.current v x) r.gross (r.currentCut v x) :=
  (Stock.actual_bond hx.1 h.singer).push h.singer _

lemma Valid.current_rank (h : r.Valid v) (hx : r.Test v x) :
    rk (r.currentCut v x) = r.w.target := by
  rw [← h.rank hx]
  exact (len _).sb_push_monic (v.rep.fiber.gate r.M.gate).hom_monic _

variable {f : r.M.Prep v.vox}

private lemma Valid.ignition (h : r.Valid v) (hf : r.M.Fueled v f)
    (a : Arcade m B) :
    ∃ g, (gen C).map g = (r.M.slit v.geo a.u).clerk ∧
      r.locker v f a.H x =
        ((win a.H).map g).push (genRed a.H (r.currentCut v x)) := by
  obtain ⟨g,hg,rfl⟩ := r.M.unburn h.singer hf a.pos
  refine ⟨g,hg,?_⟩
  rw [locker,AF.map_seq,Mor.seq_push]
  congr 1
  exact (genRed_push (v.rep.gate r.M.gate).hom_isIso.strictMono ..).symm

private lemma forward (u : ℝ) :
    (r.M.slit v.geo u).Step (r.base v u) (r.base v (u*2)) 1 ∧
    dist (r.base v u) (r.base v (u*2)) = dist 0 (r.base v u) := by
  let s := r.M.slit v.geo u
  have e : s.line 1 = r.base v u := by simp [s,Press.slit,base]
  have e' : s.line (1+1) = r.base v (u*2) := by norm_num; rfl
  have z : s.line 0 = 0 := by simp [s,Press.slit,Press.base_zero]
  rw [← e',← e]
  constructor
  · refine ⟨_,s.geo.shift 1,by rw [add_zero],rfl,dist (s.line 1) (s.line 0),fun t => ?_⟩
    change dist _ (s.line t) ≤ _
    rw [s.geo,add_sub_cancel_right,abs_one,one_mul]
  · rw [s.geo,z,dist_comm 0]
    norm_num

namespace Heats

variable (hr : r.Heats v μ) (hx : r.Test v x)

include hr

private lemma short (a : Arcade m B) :
    √(workerClock m) * dist 0 (r.base v a.u) ≤ a.u * m.M ^ (0.2 : ℝ) :=
  (hr.span a.pos).trans (by growth [a.data,a.pos])

include hx

private lemma crosses (a : Arcade m B) :
    (r.M.rotor v.geo a.u).Crosses a (m.M ^ (0.2 : ℝ)) (r.current v x) (r.base v a.u) := by
  intro s hs
  rw [(r.M.mem_rotor _).mp hs]
  have slack : 2*a.tick ≤ a.u/B^3 := by growth unfold [Arcade.tick] [a.scope]
  have h₁ := (abs_le.mp (hr.center hx a.pos)).2
  constructor
  · refine ⟨_,1,(forward a.u).1,by norm_num,?_,by rw [(forward a.u).2]; exact hr.short a⟩
    change 1*(a.u*r.M.lo) + _ ≤ _
    rw [hr.lo]
    have h₂ := (abs_le.mp (hr.center hx (show 0 < a.u*2 by positivity))).1
    linear_combination h₁ + h₂ + 5*slack + 8*a.tick_pos -
      (r.current v x).due_add m 0 (r.base v a.u) (r.base v (a.u*2))
  · refine ⟨0,-1,(r.M.ignite ..).rev,by norm_num,?_,by rw [dist_comm]; exact hr.short a⟩
    change -1*(a.u*r.M.hi) + _ ≤ _
    rw [hr.hi]
    have e := (r.current v x).due_add m 0 (r.base v a.u) 0
    rw [Echo.due_self] at e
    linear_combination h₁ - e + 7*slack + 12*a.tick_pos

variable [ResidueKit.{0}] [TangentAPI.{0,0}]
  (hf : r.M.Fueled v f)

include hf

lemma shows (a : Arcade m B) :
    Exhibit a.H (r.locker v f a.H x) r.w.target a.bump (r.stipend a) := by
  obtain ⟨g,hg,e⟩ := hr.ignition hf a (x:=x)
  rw [← r.M.clerk] at hg
  rw [e,← hr.current_rank hx]
  refine (Rotor.deliver hr.singer (hr.current_bond hx) a.suburbs (r.M.lit _ _)
    ?_ ?_ hg ((r.M.mem_rotor _).mpr rfl) (r.M.ignite ..) (hr.short a)
    (hr.crosses hx a) a.bump_pos.le ?_).weaken le_rfl ?_
  · intro s hs
    rw [(r.M.mem_rotor _).mp hs]
    exact (r.M.ignite ..).rev.left
  · change ((1:ℕ):ℝ) ≤ _
    rw [Nat.cast_one]
    growth [a.scope]
  · change _ - a.u*r.M.lo + _ ≤ _
    rw [hr.lo]
    have : 9*(a.u/B^3) + a.tick ≤ a.bump := by
      growth unfold [Arcade.tick, Arcade.bump] [a.scope]
    linear_combination this + (abs_le.mp (hr.center hx a.pos)).2
  · apply le_trans _ (save hr.leaves a)
    growth unfold [loss,Arcade.minor] [a.scope,a.tip_pos (m.M ^ (0.2 : ℝ)),quota_pos m r.gross]

/-- Rectangle enlargement at a detected cylinder. -/
lemma cylinder {a : Arcade m B} {y : Echo v.geo r.M.out} {t d : ℝ} {q : State v.geo r.M.out}
    (ht : 0 < t)
    (s : (r.M.slit v.geo a.u).Step (y.point t) q 1)
    (small : √(workerClock m) * dist (r.base v a.u) q ≤ a.u * m.M ^ (0.1 : ℝ))
    (due : t*d + a.u * B^30 ≤ (r.current v x).due m (r.base v a.u) q) :
    gap (r.locker v f a.H x) (genRed a.H (tailCut v y d)) ≤ r.loss a := by
  obtain ⟨g,hg,e⟩ := hr.ignition hf a (x:=x)
  obtain ⟨_,k,hk,p⟩ := exists_strict (tailCut v y d)
  have pays : Admits v (g ≫ₐ k) q (a.u*r.M.hi+t*d) := by
    erw [Admits,AF.map_seq,hg]
    refine CForm.Integral.seq ?_ (admits_ray hr.singer (y:=y) p.ge ht)
    rw [← CForm.integral_eshift (t*d), ← EBT.Cell.val_shift, ← EBT.Cell.val_shift,
      shift_shift,shift_shift,neg_add_cancel,shift_zero,neg_add,add_assoc,neg_add_cancel,add_zero]
    exact s.fees hr.singer (fun r hr => by rw [one_mul]; exact hr.2)
  rw [e, ← p,genRed_ker hk]
  apply Blackout.through
  erw [blackout_iff (hk _), ← Mor.seq_push, ← AF.map_seq]
  refine (hr.current_bond hx).ship hr.singer pays a.suburbs ?_ ?_ a.Hpos.le
  · refine (mul_le_mul_of_nonneg_left (dist_triangle _ (r.base v a.u) _) (by positivity)).trans ?_
    rw [mul_add]
    exact (add_le_add (hr.span a.pos) small).trans (by growth [a.data,a.pos])
  · rw [hr.hi, ← Echo.due_add _ _ _ (r.base v a.u)]
    have : a.H + 9*a.u/B^3 + a.tick ≤ a.u*B^30 := by
      growth unfold [Arcade.tick] [a.scope,a.Hpos]
    linear_combination this + (abs_le.mp (hr.center hx a.pos)).1 + due

end Heats
end Vault
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
