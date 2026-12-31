module

public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Margins
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Sound

import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.Geometry.Langlands.DisplacementConv

/-!
# Paying on clear songs

Combines the BT budget for a finite-duration clip, Gaussian displacement
at seat, strict rank estimates, and saturation by velocity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

open Geometry.Langlands

open EN ArithmeticIntersections Arith

variable [HaveSys] [GenericKit.{0}]
variable {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [Coherent B.R] [SlopeTensor B.R] {p : Nat.Primes}
  [(B.prime p).Central]

variable (f : Festival B T R) (e : EncoreSeat (B.prime p))

abbrev sing {A} (x : State (f.sky.fiber e.s.e) A) :=
  f.lift.singPrint 1 e.s x

lemma sing_zero (A) : sing f e (0 : State (f.sky.fiber e.s.e) A) = 0 := by
  rw [sing, GLift.singPrint, Print.map_zero, LMS.Embedding.map_zero]

variable [f.lift.Sound]

lemma sing_displacement {A} (x y : State (f.sky.fiber e.s.e) A) :
    displacement (sing f e x) (sing f e y) = gust (dist x y) := by
  have h := f.lift.fiberLaw 1 _ x y
  simp at h
  rw [gust, ← h]
  refine displacement_of_gap ?_
  intro t
  rw [sing, sing, GLift.singPrint, GLift.singPrint,
    ← LMS.Embedding.map_shift, LMS.Embedding.gap_map]

lemma readClip {A} (x : State (f.sky.loc (B.prime p)) A) (hx : f.sky.reg x) (r b : ℝ) :
    read f e (clip 0 (shift (f.lift.loc 1 _ x) r) b) =
      clip 0 (shift (sing f e (f.sky.eval e.s.e x)) r) b := by
  have hz := (B.prime p).sections.good_zero (f.lift.row 1 A)
  have hg := f.lift.sections 1 x hx
  rw [read, clip, (hz.shift (-b)).rep_sup ((hg.shift r).inf hz),
    (hg.shift r).rep_inf hz, hz.rep_shift, LMS.Sections.rep_zero_exact,
    hg.rep_shift, f.lift.eval 1 _ _ hx, LMS.Embedding.map_sup,
    LMS.Embedding.map_inf, LMS.Embedding.map_shift, LMS.Embedding.map_shift,
    LMS.Embedding.map_zero]
  rfl

variable [BT.AptAPI.{0}] [VelocityKit.{0}] [NeutralTensor B.R]

omit [f.lift.Sound] in
lemma sing_gate (hd : f.Ready p)
    {A} (r : RayBeam (State (f.sky.fiber e.s.e) A))
    {t : ℝ} (ht : 0 < t) (q b : ℝ) :
    Gate (clip 0 (shift (sing f e (r.point t)) (-(q*t))) b)
      (((vox f e).score r).ge q) := by
  let v := (f.soloist e.s).vocal
  refine Gate.velocity (sing f e (r.point t)) (v.score r.dir) q ht b ?_
  have hv : v.Good := (hd.member _ e.actual).vocal
  have hy := hv.ray r.dir 0 t
  erw [hv.cold, r.dir_ray ht.le] at hy
  exact hy.symm

variable [Complete B.R]
variable {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c}
variable {m : Micro}

lemma pays_tail {l : m.Leaf} {x : Chip} {s : h.Songs p m l}
    (hd : f.Ready p)
    (taut : ((vox f e).vibe s).Taut x)
    {w W t : ℝ} (hw : 0 < w) (hW : w ≤ W) (ht : W ≤ t)
    (play : f.Plays 64 x s t)
    {q : ℝ} (margin : Margin m q) :
    Pays f e w (tail f x s q t) ((vox f e).leaf x s q)
      (price m q (low m)) (price m q (high m W t)) := by
  let X := f.sky.eval e.s.e (f.recorded x s t)
  let r : RayBeam (State (f.sky.fiber e.s.e) _) := ((vox f e).vibe s).voltage x
  have ht' : 0 < t := hw.trans_le (hW.trans ht)
  have mm : 1 ≤ m.M := by linarith [M_two m]
  have b : w ≤ m.M * t := (hW.trans ht).trans (le_mul_of_one_le_left ht'.le mm)
  have oy : displacement 0 (sing f e (r.point t)) = gust (t*m.peak) := by
    rw [← sing_zero f e, sing_displacement, dist_comm]
    have h := r.dist_eq ht'.le le_rfl
    have v : r.variance = m.peak^2 := taut.voltage
    rw [v, RayBeam.start, sub_zero, abs_of_pos ht', Real.sqrt_sq m.peak_pos.le] at h
    rw [h]
  have near : dist X (r.point t) ≤ t / m.M^64 := play.error e.s.e
  obtain ⟨lo,hi⟩ := margin.pays ht' hw hW dist_nonneg near 0 (sing f e X) _
    (sing_displacement ..)
    (by rw [sing_displacement, dist_comm]) oy
  refine ⟨(B.prime p).allBounded (tail_bound ..), ?_⟩
  rw [tail, readClip _ _ _ play.reg, Vox.leaf_eq _ _ taut]
  exact leaf _ _ _ _ _ _ _ _ (by positivity) b (by positivity)
    (sing_gate f e hd r ht' _ _) (price_pos ..).le lo hi

def package (m : Micro) (u : TrimBits) (s r : ℝ) :=
  ∏ l ∈ u.leaves m, price m (m.fee s l) r

lemma pays_chip (conv : (FB.system e.C).Convolution)
    (hd : f.Ready p)
    (x : Chip) (u : TrimBits) (s : ∀ l, h.Songs p m l)
    {w W t q : ℝ} (hw : 0 < w) (hW : w ≤ W) (ht : W ≤ t)
    (g : ∀ l ∈ u.leaves m, ((vox f e).vibe (s l)).Taut x ∧
      f.Plays 64 x (s l) t ∧ Margin m (m.fee q l)) :
    Pays f e w (chip f x u s q t) ((vox f e).chip x u s q)
      (package m u q (low m)) (package m u q (high m W t)) :=
  pays_batch conv _ _ _ _ _ fun l hl =>
    pays_tail _ _ hd (g l hl).1 hw hW ht (g l hl).2.1 (g l hl).2.2

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
    (r : Station I l y) (A : Badges)

def lowB (i : I) (b : Badge) := low (r.micro i b)

def highB (W : I → ℝ) (d : I → Badge → ℝ) (i : I) (b : Badge) :=
  high (r.micro i b) (W i) (d i b)

def bid (i : I) (v : Badge → ℝ) :=
  ∏ b : A, package (r.micro i b) ((⊤ : Reserve).bits b) ((r.s i).score b) (v b)

omit [HaveSys] [GenericKit] [BT.AptAPI] [VelocityKit] in
lemma bid_pos (i : I) (v : Badge → ℝ) : 0 < bid r A i v :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => price_pos ..

omit [HaveSys] [GenericKit] [BT.AptAPI] [VelocityKit] in
lemma bid_reindex (i : I) (v : Badge → ℝ) :
    bid r A i v =
    ∏ j ∈ r.word A i, package ((r.lens i).layer j) ((⊤ : Reserve).bits j.1)
      ((r.s i).score j.1) (v j.1) := by
  rw [← Finset.prod_attach]
  exact Fintype.prod_equiv (r.zoomEquiv A i) _ _ (fun _ => rfl)

lemma pays_rectangle (conv : (FB.system e.C).Convolution)
    (hd : f.Ready p)
    (d : I → Badge → ℝ) (i : I) (X : r.poses A i)
    {w : ℝ} {W : I → ℝ} (hw : 0 < w) (hW : w ≤ W i) (ht : ∀ b ∈ A, W i ≤ d i b)
    (loud : r.Loud (vox f e) ⊤ A i X)
    (g : ∀ j : r.threads ⊤ A i,
      f.Plays 64 (r.x j.1) (r.route ⊤ A i X j) (d i j.1) ∧
      Margin (r.micro i j.1) (r.pitch ⊤ A i j)) :
    Pays f e w (rectangle f r A d i X) (r.cut (vox f e) ⊤ A i X)
      (bid r A i (lowB r i)) (bid r A i (highB r W d i)) := by
  rw [bid_reindex, bid_reindex]
  refine pays_batch conv _ _ _ _ _ ?_
  rintro ⟨b,z⟩ hz
  obtain ⟨hb,rfl⟩ := Badges.mem_withZoom.mp hz
  have hslot : b.slot ∈ A.slots := Finset.mem_image_of_mem _ hb
  rw [signal, dite_eq_left hslot, Vox.signalCut_eq _ _ _ _ _ _ _ hslot]
  refine pays_chip _ _ conv hd _ _ _ hw hW (ht _ hb) (fun l hl => ?_)
  let j : r.threads ⊤ A i := ⟨⟨b,hb⟩, l,hl⟩
  exact ⟨loud j, g j⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
