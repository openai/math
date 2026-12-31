module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.BeamCost
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.FarFace
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Reel.Bids

import OAI.NumberTheory.Langlands.CAT0Line
import OAI.NumberTheory.Langlands.CAT0Ray
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# A glass of slits

Geometry used for the high probe. An ambient prism for the slates,
with a salary (absolute offset) per probe point; secants are computed
on the relative bill. Delivery price on lift is before the final
`u/B` allowance: this leaves room for ignition.

A viable beam (i.e. one earning a lift) also bounds bids made on
other samples with the same glass; useful for enlarging windows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open scoped Ac
open EN Real

variable {K : LabelKit} {A : Lab K} {G : Geo K} {m : Micro} {B : ℝ}

lemma Echo.due_sq (x : Echo G A) (m : Micro) (y z : State G A) :
    x.due m y z ^ 2 ≤ x.energy m * (√(workerClock m) * dist y z)^2 := by
  rw [← x.speed_eq,due,beta,mul_pow,mul_pow,sq_sqrt (by positivity),neg_sq]
  have h := sq_le_sq.mpr ((x.dir.abs_busemann y z).trans (le_abs_self _))
  linear_combination workerClock m ^ 2 * h


/-- Fee reserve to fit ignition. -/
def Arcade.bump (a : Arcade m B) := a.u/B/2

lemma Arcade.bump_pos (a : Arcade m B) : 0 < a.bump := by
  unfold bump; have := a.cash.pos; positivity
positivity_by Arcade.bump _ using Arcade.bump_pos

/-- Cap for non-vacuous fees. -/
def Arcade.limit (a : Arcade m B) := a.u * B^16

lemma Arcade.limit_pos (a : Arcade m B) : 0 < a.limit := by
  unfold limit; have := a.cash.pos; positivity
positivity_by Arcade.limit _ using Arcade.limit_pos

variable {Leg : Type} {c : ClockData Leg} {R : Reel c} {s : ℝ}

structure Glass (G : Geo K) (A : Lab K) (R : Reel c) where
  z : R.Temp → State G A
  salary : R.Temp →ₗ[ℝ] ℝ
  zero : z 0 = 0
  shift (y v : R.Temp) : dist (z y) (z (y+v)) = dist 0 (z v)
  scale (t : ℝ) (y : R.Temp) : dist 0 (z (t • y)) = |t| * dist 0 (z y)

/-- Temperatures on which the bill is tested. -/
def Arcade.Temps (a : Arcade m B) (t : R.Temp) :=
  0 ≤ t ∧ ∀ j, t j ≤ a.u*B^6

namespace Glass

variable (g : Glass G A R) (a : Arcade m B)

def Cool :=
  ∀ t, a.Temps t → √(workerClock m) * dist 0 (g.z t) ≤ a.u*B^10

/-- Accuracy against any rehearsed bill. -/
def Reads (x : Echo G A) (C : R.Temp → ℝ) :=
  ∀ t, a.Temps t → |x.due m 0 (g.z t) - g.salary t - C t| ≤ a.tick

lemma line (y v : R.Temp) : IsGeoLine (fun t : ℝ => g.z (y+t • v)) := by
  refine IsGeoLine.of_dist (dist 0 (g.z v)) (fun s t => ?_)
  rw [dist_comm,show y + s • v = y + t • v + (s-t) • v by rw [sub_smul]; abel,
    g.shift,g.scale]

def center (d : R.Slate) := g.salary d.t + d.ell

def slit (d : R.Slate) : Slit G A where
  line t := g.z (t • d.t)
  geo := by simpa using g.line 0 d.t
  lo := g.center d - 8 * a.bend
  hi := g.center d + 8 * a.bend

lemma step (y : R.Temp) (d : R.Slate) (t : ℝ) :
    (g.slit a d).Step (g.z y) (g.z (y+t • d.t)) t := by
  refine ⟨_,g.line y d.t,by simp,rfl,dist 0 (g.z y),fun u => ?_⟩
  dsimp [slit]
  rw [dist_comm,add_comm y,g.shift]

lemma step_zero (d : R.Slate) (t : ℝ) :
    (g.slit a d).Step 0 (g.z (t • d.t)) t := by
  simpa only [g.zero,zero_add] using g.step a 0 d t

variable {g}
section
variable {p : Arcade m (cap s)} {x : Echo G A}
  {C : R.Temp → ℝ} {d e : R.Slate}

lemma fits_smul (p : Arcade m (cap s)) (hd : d.Fits s p.u) {t : ℝ}
    (ht : 0 ≤ t) (hb : t ≤ cap s) :
    p.Temps (t • d.t) :=
  ⟨fun j => mul_nonneg ht (hd j).1, fun j => by
    change t * d.t j ≤ _
    growth [ht,hb,hd j,p.riches,p.pos]⟩

lemma fits_temp (p : Arcade m (cap s)) (hd : d.Fits s p.u) : p.Temps d.t :=
  ⟨fun j => (hd j).1, fun j => by growth [hd j,p.riches,p.pos]⟩

lemma Reads.secants (read : g.Reads p x C)
    (he : e.Fits s p.u) (hd : d.Fits s p.u) (hs : Reel.Secants s p.u C e.t d) :
    ∃ t, (cap s)⁻¹ ≤ t ∧ t ≤ 1 ∧
      t*(g.center d - 2*p.bend) ≤ x.due m (g.z e.t) (g.z (e.t + t • d.t)) ∧
      -(t*(g.center d + 2*p.bend)) ≤ x.due m (g.z e.t) (g.z (e.t - t • d.t)) := by
  obtain ⟨t,ht,h1,hp,hm,plus,minus⟩ := hs
  have vp := (abs_le.mp (read _ ⟨hp,fun j => by
    change e.t j + t*d.t j ≤ _
    growth [p.riches,p.pos,ht,h1,hd j,he j]⟩)).1
  have vm := (abs_le.mp (read _ ⟨hm,fun j => by
    change e.t j - t*d.t j ≤ _
    growth [p.riches,p.pos,ht,h1,hd j,he j]⟩)).1
  have v := (abs_le.mp (read _ (fits_temp p he))).2
  rw [map_add,map_smul,smul_eq_mul, ← x.due_add _ _ (g.z e.t)] at vp
  rw [map_sub,map_smul,smul_eq_mul, ← x.due_add _ _ (g.z e.t)] at vm
  have : 2*p.tick ≤ t*p.bend := by growth unfold [Arcade.tick, Arcade.bend] [p.riches,p.pos,ht]
  change C e.t + t*(d.ell - p.bend) ≤ _ at plus
  change C e.t - t*(d.ell + p.bend) ≤ _ at minus
  refine ⟨t,ht,h1,?_,?_⟩ <;> unfold center <;> linarith

lemma Reads.cross (read : g.Reads p x C) (cool : g.Cool p)
    (he : e.Fits s p.u) (hd : d.Fits s p.u) (hs : Reel.Secants s p.u C e.t d) :
    (g.slit p d).Crosses p (cap s ^ 10) x (g.z e.t) := by
  obtain ⟨t,ht,h1,hp,hm⟩ := read.secants he hd hs
  have h0 := (inv_pos.mpr (cap_pos _)).le.trans ht
  have : 2*p.tick ≤ 6*t*p.bend := by growth unfold [Arcade.tick, Arcade.bend] [p.riches,p.pos,ht]
  have short : √(workerClock m)* (t*dist 0 (g.z d.t)) ≤ p.u * cap s ^ 10 :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left dist_nonneg h1) (by positivity))
      (cool d.t (fits_temp p hd))
  refine ⟨⟨_,_,g.step _ _ _ _,h0,?_,?_⟩,
    ⟨_,_,g.step _ _ _ _,neg_nonpos.mpr h0,?_,?_⟩⟩
  · dsimp [slit]; linarith only [hp,this]
  · rwa [g.shift,g.scale,abs_of_nonneg h0]
  · dsimp [slit]; rw [neg_smul, ← sub_eq_add_neg]; linarith only [hm,this]
  · rwa [g.shift,g.scale,abs_neg,abs_of_nonneg h0]

/-- Root center cannot overdraw. -/
lemma Reads.root_sep (read : g.Reads p x C)
    (hd : d.Fits s p.u) (hs : Reel.Secants s p.u C d.t d) :
    g.center d - 2*p.bend ≤ x.due m 0 (g.z d.t) := by
  obtain ⟨t,ht,h1,hp,_⟩ := read.secants hd hd hs
  refine x.due_prior ((inv_pos.mpr (cap_pos _)).trans_le ht) ?_ hp
  have q := (g.slit p d).geo.ray.interp_zero zero_le_one
    (show 1 ≤ 1+t by linarith [inv_pos.mpr (cap_pos s)])
  simpa [slit,g.zero, add_smul] using q

/-- Root center also can't give unbounded debt if lifted. -/
lemma Reads.root_credit (read : g.Reads p x C) (cool : g.Cool p)
    (hd : d.Fits s p.u) (hs : Reel.Secants s p.u C d.t d)
    (hx : x.energy m ≤ cap s ^ 4) :
    -g.center d ≤ p.u * cap s ^ 14 := by
  obtain ⟨t,ht,h1,_,hm⟩ := read.secants hd hd hs
  rw [sub_eq_add_neg, ← neg_smul] at hm
  have h0 := (inv_pos.mpr (cap_pos _)).trans_le ht
  have h := x.due_sq m (g.z d.t) (g.z (d.t + -t • d.t))
  rw [g.shift,g.scale,abs_neg,abs_of_pos h0] at h
  apply le_of_mul_le_mul_left _ h0
  have bound : x.due m (g.z d.t) (g.z (d.t + -t • d.t)) + t*(2*p.bend)
      ≤ t*(p.u * cap s ^ 14) := by
    have z : 0 ≤ x.energy m := by rw [← x.speed_eq]; positivity
    growth unfold [Arcade.bend] [p.riches,p.pos,h0,h,hx,z,cool _ (fits_temp p hd),
      dist_nonneg (x:=0) (y:=g.z d.t),workerClock_pos m]
  linarith only [hm,bound]

end

variable {p : Arcade m (cap s)} {x : Echo G A} {C : R.Temp → ℝ}
  {j : R.Groups} {P : R.Plan j} {D : R.Levels}

/-- Glass composed, root first. -/
def stack (g : Glass G A R) (a : Arcade m B) (P : R.Plan j) : Rotor G A :=
  g.slit a P.root :: Finset.univ.toList.map (fun i => g.slit a (P.coat i))

lemma length (g : Glass G A R) : (g.stack a P).length = Fintype.card j.Color + 1 := by
  simp [Rotor.length,stack]

lemma lit (g : Glass G A R) (y : R.Temp) : (g.stack a P).Lit (g.z y) := by
  intro d h
  rcases List.mem_cons.mp h with rfl|h
  · exact (g.step a y P.root 0).left
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact (g.step a y (P.coat i) 0).left

lemma at_zero (g : Glass G A R) : (g.stack a P).Lit 0 := by
  rw [← g.zero]; exact g.lit a _

lemma root_mem (g : Glass G A R) :
    g.slit a P.root ∈ g.stack a P := List.mem_cons_self

lemma coat_mem (g : Glass G A R) (i : j.Color) :
    g.slit a (P.coat i) ∈ g.stack a P :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,by simp,rfl⟩)

/-- A lift at any one site funds the whole operation as to debt bound. -/
def Credit (g : Glass G A R) (a : Arcade m B) (P : R.Plan j) :=
  -g.center P.root ≤ a.u * B ^ 14

private lemma debt_le (credit : g.Credit p P) (cool : g.Cool p)
    (hx : x.energy m ≤ cap s ^ 4) {v : R.Temp} (hv : p.Temps v)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ cap s) :
    x.due m 0 (g.z v) - t*g.center P.root + 2*p.bump ≤ p.limit := by
  rw [sub_eq_add_neg, ← mul_neg]
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left credit ht)) le_rfl).trans ?_
  have z : 0 ≤ x.energy m := by rw [← x.speed_eq]; positivity
  growth unfold [Arcade.bump, Arcade.limit] [p.riches,p.pos,x.due_sq m 0 (g.z v),hx,z,
    dist_nonneg (x:=0) (y:=g.z v),workerClock_pos m,ht,ht',cool _ hv]

lemma Reads.bid_due (read : g.Reads p x C) (fit : P.Fits D s p.u)
    {l : ℝ} (bid : P.Bid s p.u C l) :
    ∃ t, 0 ≤ t ∧ t ≤ cap s ∧
      l + t*(g.slit p P.root).hi + p.tick ≤ x.due m 0 (g.z (t • P.root.t)) := by
  obtain ⟨t,ht,ht',hb⟩ := bid
  refine ⟨t,ht,ht',?_⟩
  have h := (abs_le.mp (read _ (fits_smul p fit.root ht ht'))).1
  rw [map_smul,smul_eq_mul] at h
  have : 2*p.tick + t*8*p.bend ≤ p.u/cap s := by
    growth unfold [Arcade.tick,Arcade.bend] [p.riches,p.pos,ht,ht']
  dsimp [slit,center]
  linarith only [hb,h,this]

lemma Reads.bid_limit (read : g.Reads p x C) (fit : P.Fits D s p.u)
    (cool : g.Cool p) (credit : g.Credit p P) (hx : x.energy m ≤ cap s ^ 4)
    {l : ℝ} (bid : P.Bid s p.u C l) : l ≤ p.limit := by
  obtain ⟨t,h,j,u⟩ := read.bid_due fit bid
  dsimp [slit] at u
  linarith only [u,debt_le credit cool hx (fits_smul p fit.root h j) h j,
    p.bump_pos,p.tick_pos,mul_nonneg h p.bend_pos.le]

structure Lifted (g : Glass G A R) (p : Arcade m B) (P : R.Plan j)
    (x : Echo G A) (h : ℝ) : Prop where
  credit : g.Credit p P
  crossing : (g.stack p P).Crosses p (B^10) x (g.z P.root.t)
  pos : 0 ≤ min p.limit h - p.bump
  fee : x.due m 0 (g.z P.root.t) - (g.slit p P.root).lo + p.tick ≤ min p.limit h - p.bump

lemma Reads.raise (read : g.Reads p x C) (fit : P.Fits D s p.u)
    (cool : g.Cool p) (hx : x.energy m ≤ cap s ^ 4)
    {h : ℝ} (high : P.Lift s p.u C h) :
    g.Lifted p P x h := by
  have credit : g.Credit p P := read.root_credit cool fit.root high.root hx

  have cost :
      x.due m 0 (g.z P.root.t) - g.center P.root + 8*p.bend + p.tick ≤ min p.limit h - p.bump := by
    rw [le_sub_iff_add_le]
    have margin : 8*p.bend + p.tick ≤ p.bump := by
      growth unfold [Arcade.bump,Arcade.tick,Arcade.bend] [p.riches,p.pos]
    refine le_min ?_ ?_
    · have u := debt_le credit cool hx (fits_temp p fit.root) zero_le_one
        (by linarith only [p.riches])
      linarith only [u,margin]
    · have slack : 8*p.bend + 2*p.tick + p.bump ≤ p.u / cap s := by
        growth unfold [Arcade.bump,Arcade.tick,Arcade.bend] [p.riches,p.pos]
      unfold center
      linarith only [slack,high.cost,(abs_le.mp (read _ (fits_temp p fit.root))).2]
  refine ⟨credit,?_,?_,?_⟩
  · intro d hd
    rcases List.mem_cons.mp hd with rfl|hd
    · exact read.cross cool fit.root fit.root high.root
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd
    exact read.cross cool fit.root (fit.coat _) (high.coat _)
  · linarith only [cost, read.root_sep fit.root high.root,p.tick_pos,p.bend_pos]
  · dsimp [slit]; linarith only [cost]

end Glass


variable [GenericKit.{0}] [VelocityKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] {F : RateAtlas K} {p₀ : Nat.Primes}
  [BT.AptAPI.{0}] {q : Vocalist F p₀ C}
  [ResidueKit.{0}] [TangentAPI.{0,0}]

namespace Glass

variable {g : Glass q.geo A R} {p : Arcade m (cap s)}
  {x : Echo q.geo A} {Cst : R.Temp → ℝ}
  {j : R.Groups} {P : R.Plan j} {D : R.Levels}
  {v : q.vox.cuts A} {L : ℝ}
  {f : Mor (q.rep.wire A) (q.rep.wire A)}
  (hq : q.Valid)
  (cool : g.Cool p)
  (fit : P.Fits D s p.u)
  (hf : (gen C).map f = (g.stack p P).clerk)
  (bv : Bond q m x L v)

include hq cool fit hf bv

theorem Reads.seals (read : g.Reads p x Cst) {l : ℝ} (bid : P.Bid s p.u Cst l) :
    Sealed (((win p.H).map f).push (genRed p.H v)) l
      (p.u * p.tiny * quota m L) := by
  obtain ⟨t,ht,ht',b⟩ := read.bid_due fit bid
  exact bv.ship hq (Rotor.admits_move hq (g.at_zero p) hf (g.lit p _)
    (g.root_mem p) (g.step_zero ..) ht)
    p.streets (cool _ (fits_smul p fit.root ht ht')) b p.Hpos.le

theorem Lifted.delivers (count : Fintype.card j.Color ≤ cap s)
    {h : ℝ} (k : g.Lifted p P x h) :
    Exhibit p.H (((win p.H).map f).push (genRed p.H v)) (rk v)
      (min p.limit h - p.bump) (p.dust * quota m L) := by
  refine Rotor.deliver hq bv p.streets (g.at_zero p) (g.lit p _) ?_ hf (g.root_mem p) ?_
    (cool _ (fits_temp p fit.root)) k.crossing k.pos k.fee
  · rw [g.length,Nat.cast_add,Nat.cast_one]
    growth [p.riches,count]
  · simpa only [one_smul] using g.step_zero p P.root 1

end Glass
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
