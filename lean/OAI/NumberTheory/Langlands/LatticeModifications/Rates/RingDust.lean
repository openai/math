module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.HomePricing
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Smog

import OAI.NumberTheory.Langlands.CAT0Ray
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Coverage at one work register

A register coupon uses the echo threshold widened by `extra`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands
open scoped Ac
open EN Real

variable {K : LabelKit} {A : Lab K} {G : Geo K} {m : Micro} {B E : ℝ}

lemma Echo.pace (x : Echo G A) (m : Micro) {T : ℝ} (ht : 0 ≤ T) :
    workerClock m * dist 0 (x.point T)^2 = T^2 * x.energy m := by
  rw [← x.start,x.ray le_rfl ht, energy]
  ring

lemma Echo.speed_eq (x : Echo G A) (m : Micro) :
    workerClock m * dist x.dir 0 ^ 2 = x.energy m := by rw [x.speed]; rfl

/-- Keep a fraction f of the probe against x. -/
lemma ring_due (x y : Echo G A) (hx : x.energy m = E) (hy : y.energy m = E)
    {T f : ℝ} (ht : 0 < T) (hf : 0 < f) (hf' : f < 1) (w : ℝ) :
    RingFee m x y w T f + T*f * (E-w) ≤ x.due m 0 (y.point (T*f)) := by
  have h := le_beta_short x.dir 0 (y.point T) ht hf.le hf'
  have h1 : 0 ≤ T*f := by positivity
  have z := y.dir.interp_ray_div 0 h1 (mul_le_of_le_one_right ht.le hf'.le)
  rw [y.dir_ray h1,y.dir_ray ht.le,mul_div_cancel_left₀ _ ht.ne'] at z
  rw [z,x.dir_ray ht.le,dist_comm (y.point T)] at h
  have : 0 < 1-f := sub_pos.mpr hf'
  have sp := y.pace m ht.le
  rw [hy] at sp
  unfold RingFee Echo.due
  linear_combination (norm := (field_simp; ring_nf; exact le_rfl))
    workerClock m * h / (2*T) - f*T/2 * ((x.speed_eq m).trans hx) - f/(2*T) * sp

def tag (B E : ℝ) := E/2 - extra B

/-- Common per-bank dust charge before multiplying by quota. -/
def Arcade.dust (a : Arcade m B) := a.u * B^50 * a.tiny

namespace Arcade

lemma dust_pos (a : Arcade m B) : 0 < a.dust :=
  mul_pos (mul_pos a.pos (pow_pos a.cash.pos _)) (by positivity)
positivity_by dust _ using dust_pos

lemma fog (a : Arcade m B) (E : ℝ) :
    netFog m B E ≤ a.tiny * quota m (tag B E) := by
  rw [netFog,show E/2 + 1/B^20 = (1/B^20 + extra B) + tag B E by unfold tag; ring,
    ← quota,quota_add]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  growth unfold [quota,extra,tiny,tip] [a.data]

end Arcade

variable [GenericKit.{0}] [VelocityKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] {F : RateAtlas K} {p : Nat.Primes}
  [BT.AptAPI.{0}] {q : Vocalist F p C}
  {x : Echo q.geo A} {a : Arcade m B}

/-- Generic coupon at one bank. -/
def slip (q : Vocalist F p C) (B E : ℝ) (x : Echo q.geo A) :=
  pruning q.vox x E (extra B)

omit [BT.AptAPI] in
lemma pruning_bond (hx : x.energy m = E) (w : ℝ) :
    Bond q m x (E/2 - w) (pruning q.vox x E w) := by
  rw [Bond,hx,show E/2-w+E/2 = E-w by ring]
  exact le_rfl

omit [BT.AptAPI] in
lemma slip_bond (B : ℝ) (hx : x.energy m = E) :
    Bond q m x (tag B E) (slip q B E x) :=
  pruning_bond hx _

variable [TangentAPI.{0,0}] [ResidueKit.{0}]

theorem Rings.blackout (hq : q.Valid) {y : Echo q.geo A} {w l : ℝ}
    (hx : x.energy m = E) (hy : y.energy m = E) (hs : E ≤ B^2)
    (h : Rings m B a.u x y w l) :
    Blackout (genRed a.H (slip q B E x)) (genRed a.H (pruning q.vox y E w))
      (l - a.tick) (a.u * a.tiny * quota m (tag B E)) := by
  obtain ⟨T,f,ht,hT,hf,hf',hl⟩ := h
  refine (slip_bond B hx).blackout hq y (mul_pos ht hf) a.streets ?_ ?_ a.Hpos.le
  · growth [y.pace m (mul_pos ht hf).le,hy,hs,a.riches,a.pos,ht,hf,hT,hf',
      dist_nonneg (x:=0) (y:=y.point (T*f)),workerClock_pos m]
  linarith only [ring_due x y hx hy ht hf hf' w,hl]

theorem Hides.blackout (hq : q.Valid) (hx : x.energy m = E) (hs : E ≤ B^2)
    {l : ℝ} {s : q.vox.cuts A} (h : Hides q.vox m B a.u a.H E s x l) :
    Blackout (genRed a.H (slip q B E x)) (genRed a.H s)
      (l - a.tick) (a.dust * quota m (tag B E)) := by
  rcases h with hl | ⟨y,w,hy,hr,g⟩
  · exact .free (by linarith [a.tick_pos]) (by positivity)
  refine ((hr.blackout hq hx hy hs).fog g).trans ?_
  growth unfold [Arcade.dust] [a.fog E,a.scope, a.tip_pos (B^10),
    quota_pos m (tag B E),netFog_pos m B E]

omit [BT.AptAPI] [TangentAPI] [ResidueKit] in
/-- Generic bank denominator in sparse or radial pricing. -/
def fen (q : Vocalist F p C) (E : ℝ) (n : Net q.geo A) :=
  Finset.univ.sup fun i => pruning q.vox (n.ray i) E (n.loss i)

omit [BT.AptAPI] [TangentAPI] [ResidueKit] in
lemma fen_ge (n : Net q.geo A) (E : ℝ) (i : n.Idx) :
    pruning q.vox (n.ray i) E (n.loss i) ≤ fen q E n :=
  Finset.le_sup (f := fun i => pruning q.vox (n.ray i) E (n.loss i)) (Finset.mem_univ i)

omit [BT.AptAPI] [TangentAPI] [ResidueKit] in
lemma forest_le_fen (n : Net q.geo A) (E H : ℝ) :
    forest q.vox H E n ≤ genRed H (fen q E n) :=
  Finset.sup_le fun _ _ => genRed_mono _ (fen_ge ..)

omit [BT.AptAPI] [TangentAPI] [ResidueKit] in
theorem Haze.fen {k : q.vox.cuts A} {n : Net q.geo A}
    (h : Haze q.vox m B a.H E k n) :
    gap (genRed a.H k) (genRed a.H (fen q E n)) ≤ a.dust * quota m (tag B E) := by
  refine (gap_anti_right (forest_le_fen ..) _).trans (h.trans ?_)
  growth unfold [Arcade.dust] [a.fog E,a.scope, a.tip_pos (B^10),
    quota_pos m (tag B E),netFog_pos m B E]

omit [BT.AptAPI] [VelocityKit] [TangentAPI] [ResidueKit]
  [LocalCore C] [SemTensor C] [TailTensor C] in
lemma genRed_kill {X Y : FB C} {f : Mor X Y} {s : Sb (gen C X)}
    (hf : s ≤ ((gen C).map f).ker) (H : ℝ) :
    genRed H s ≤ ((win H).map f).ker := by
  have h := genRed_le_pull H ⊥ f
  rw [Mor.pull_bot,genRed_bot,Mor.pull_bot] at h
  exact (genRed_mono H hf).trans h

theorem Net.Covers.seal (hq : q.Valid) {n : Net q.geo A} (hn : n.Fits m E)
    (hx : x.energy m = E) (hs : E ≤ B^2)
    {l : ℝ} (h : n.Covers m B a.u x l)
    {Y : FB C} {f : Mor (q.rep.wire A) Y} (hf : fen q E n ≤ ((gen C).map f).ker) :
    Sealed (((win a.H).map f).push (genRed a.H (slip q B E x)))
      (l - a.tick) (a.u * a.tiny * quota m (tag B E)) := by
  rcases h with hl | ⟨i,r⟩
  · exact .free (by linarith [a.tick_pos]) (by positivity)
  have z := (r.blackout hq hx (hn.energy i) hs).push ((win a.H).map f)
  have k := ((win a.H).map f).push_mono (genRed_kill ((fen_ge n E i).trans hf) a.H)
  rw [Mor.push_ker,le_bot_iff] at k
  rw [Blackout,k,
    sup_bot_eq] at z
  exact z

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
