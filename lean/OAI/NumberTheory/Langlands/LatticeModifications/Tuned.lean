module

public import OAI.NumberTheory.Langlands.WaveChoir
public import OAI.NumberTheory.Langlands.LatticeModifications.ActivationAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.NaturalAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ThermalAPI

import OAI.NumberTheory.Langlands.Fr.Clear

import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Shell coherence and the straightening estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open EN Real _root_.Filter Lab Compression Digit

namespace Choir

variable {K : LabelKit} {R : RateAtlas K} {G : Geo K}
variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι] {A : Lab finiteKit}

structure Valid (Q : Choir R G p) : Prop where
  split : Split G
  player (w : PosReal) : Player (Q.model w) w
  join {a b w : PosReal} (h : a + b = w) (D : ALab finiteKit) (U : DShell p D) :
    R.joinState h ((Q.model a).read D U) ((Q.model b).read D U) = (Q.model w).read D U

variable {Q : Choir R G p} {z : Msg ι Unit A} {T : Traj p ι}

lemma Valid.good (hq : Q.Valid) (w : PosReal) :
    Good (G.pull (R w)) w := (hq.player w).good

lemma song_eq (Q : Choir R G p) (z : Msg ι Unit A) (T : Traj p ι)
    {t} (ht : 0 ≤ t) (w) :
    Q.song z T t w = played (Q.model w) z T.Λ T.M t := by
  simp [song,ht]

lemma Valid.coherent_aux [SpliceAPI] (hq : Q.Valid)
    (hz : z.Valid) (hs : StepOn T.M (slit p))
    (hP : ∀ w : PosReal, PlayLaws ι (Q.model w) w) :
    RateAtlas.Family.Coherent (Q.song z T) := by
  intro t ht a b w h
  have hb : ∃ g b, Fr.Bounds g b T.M t := by
    obtain ⟨_,h⟩ := (Fr.eventually_bounds 1 hs t).exists
    exact ⟨_,_,h⟩
  obtain ⟨g,r,hb⟩ := hb
  let E : Traj.Env p ι := ⟨T.Λ,g,r⟩
  let x (u : PosReal) := E.point (Q.model u) T.M t
  have eq u : Q.song z T t u = compress z E.dest t (x u) :=
    (Q.song_eq z T ht u).trans ((hP u).played_eq E hz ht hb)
  rw [eq,eq,eq, ← show R.joinState h (x a) (x b) = x w from hq.join ..]
  let := hq.split
  exact (SpliceAPI.splice (R.splice G h) ((hP a).ok E hz ht hb)
    ((hP b).ok E hz ht hb) (hq.good w)).2.1.symm

lemma Valid.coherent [PlayedAPI] [SpliceAPI] (hq : Q.Valid)
    (hz : z.Valid) (hs : StepOn T.M (slit p)) :
    RateAtlas.Family.Coherent (Q.song z T) :=
  hq.coherent_aux hz hs (fun w => (hq.player w).play _)

lemma Valid.sameConstants [ThermalNaturalAPI] (hq : Q.Valid) (a b : PosReal) :
    SameConstants (G.pull (R a)) (G.pull (R b)) a b :=
  letI := hq.split
  ThermalNaturalAPI.constants _ hq.good (fun _ _ => ⟨R.splice G rfl⟩) a b

lemma Valid.sing_eq [ShellAPI] (hq : Q.Valid) (m : Micro)
    (hz : z.Valid) (hs : T.Sane) {T' : Traj p ι} (hs' : T'.Sane)
    (hT : T.Fully T' 1) :
    Q.sing m z T = Q.sing m z T' := by
  have h : Q.song z T = Q.song z T' := by
    funext t w
    exact ((hq.player w).moves hz).see_eq hs.step hs'.step (le_max_left _ _) (hT _)
  simp only [sing,h,hs.mean,hs'.mean]

end Choir

/-- The microscope hypotheses needed to straighten. -/
structure Resonant (m : Micro) : Prop extends Fired m where
  small : 3 * m.soot < 1

namespace Choir

open RateAtlas.Family
variable {K : LabelKit} {R : RateAtlas K} {G : Geo K}
variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι] {A : Lab finiteKit}

variable {Q : Choir R G p} {z : Msg ι Unit A} {T : Traj p ι}
variable {m : Micro} {B : ℝ}

structure InTune (Q : Choir R G p) (m : Micro) (z : Msg ι Unit A) (T : Traj p ι) :
    Prop where
  variance_eq : (Q.sing m z T).variance = z.disp (G.pull (R 1)) 1
  variance : (Q.sing m z T).variance ∈ Set.Icc (m.lg^4) (m.lg^11)
  error (w : PosReal) {t : ℝ} (ht : 0 ≤ t) :
    dist ((Q.sing m z T).point t w) (played (Q.model w) z T.Λ T.M t) ≤ 5*m.soot*t*√w

lemma Valid.inTune [SpliceAPI] (hq : Q.Valid) (hf : Resonant m) (hz : RipeAt m B z)
    (hs : T.Sane) (hT : T.Bounded B) :
    Q.InTune m z T := by
  have hl (w) := hf.shell (hq.player w) hz
  have coh : Coherent (Q.song z T) :=
    hq.coherent_aux hz.valid hs.step fun w => (hl w).toPlayLaws
  let f := gather (Q.song z T)
  have feq {t} (ht : 0 ≤ t) w : f t w = played (Q.model w) z T.Λ T.M t :=
    (gather_apply coh ht _).trans (Q.song_eq z T ht w)
  let V := z.disp (G.pull (R 1)) 1 + T.mean
  have eV : V = z.disp (G.pull (R 1)) 1 := by simp [V, hs.mean]
  have hV : 1 ≤ V :=
    eV.symm ▸ (one_le_pow₀ m.lg_gt.le).trans (hl 1).disp.1
  have hsq := sq_sqrt (zero_le_one.trans hV)
  have hv : 1 ≤ √V := by simpa using sqrt_le_sqrt hV
  have tracks : (Q.sing m z T).Tracks f √V m.soot := by
    refine RayBeam.tracks_straighten_family (by positivity) ?_ ?_ (hf.small.trans_le hv)
    · intro s hs
      filter_upwards [eventually_ge_atTop s] with t ht
      have tp := hs.trans_le ht
      have H := (hl 1).radial hT tp.le (r := s/t) ⟨by positivity, (div_le_one tp).mpr ht⟩
      rw [feq hs.le, feq tp.le,mul_comm s]
      simpa [div_mul_cancel₀ _ tp.ne'] using H
    · let x := dist (f 1 1) 0
      have hx : |x^2 - V| ≤ m.soot := by
        simpa [x, feq zero_le_one] using (hl 1).norm_sq hT zero_le_one
      rw [dist_comm]
      apply le_trans _ hx
      rw [show x^2 - V = (x - √V)*(x + √V) by linear_combination hsq, abs_mul]
      exact le_mul_of_one_le_right (abs_nonneg _) (hv.trans
        ((le_add_of_nonneg_left (show 0 ≤ x from dist_nonneg)).trans (le_abs_self _)))
  have e := tracks.1.trans (hsq.trans eV)
  refine ⟨e, e.symm ▸ (hl 1).disp, fun w t ht => ?_⟩
  rcases ht.eq_or_lt with rfl | ht
  · rw [RayBeam.start, (hl w).played_zero hT]
    simp
  · rw [← feq ht.le]
    exact ((tracks.atRate w).2 t ht).trans_eq (by ring)

end Choir

private lemma radial_dist {X : Type*} [MetricSpace X] [CAT0 X]
    (f : ℝ → X) (o : X)
    (hf : ∀ {T}, 0 ≤ T → ∀ {t}, 0 ≤ t → t ≤ 1 → f (t*T) = interp o (f T) t) :
    f 0 = o ∧ ∀ {s t}, 0 ≤ s → 0 ≤ t →
      dist (f s) (f t) = |s-t| * dist o (f 1) := by
  refine ⟨by simpa using hf zero_le_one le_rfl zero_le_one, fun {s t} hs ht => ?_⟩
  let D := s+t+1
  have d : 0 < D := by unfold D; positivity
  have h (u : ℝ) (h : u ≤ D) : u/D ≤ 1 := (div_le_one d).mpr h
  have he (u : ℝ) (hu : 0 ≤ u) (h' : u/D ≤ 1) : f u = interp o (f D) (u/D) :=
    by simpa only [div_mul_cancel₀ u d.ne'] using hf d.le (by positivity) h'
  have a := h s (by unfold D; linarith)
  have b := h t (by unfold D; linarith)
  have c := h 1 (by unfold D; linarith)
  rw [he _ hs a, he _ ht b, he _ zero_le_one c,
    dist_interp_interp _ _ (by positivity) a (by positivity) b,
    dist_comm o (interp ..), dist_interp_left _ _ (by positivity) c,
    ← sub_div,abs_div,abs_of_pos d]
  ring


private lemma splice_pi {K : LabelKit} {G H J : Geo K} {ι : Type*} [Fintype ι]
    {A : ι → Lab K} {L : Lab K} (p : Splice G H J) (q : Parts L A)
    (x : ∀ i, State G (A i)) (y : ∀ i, State H (A i)) :
    p.join (tensPi q x) (tensPi q y) = tensPi q (fun i => p.join (x i) (y i)) := by
  classical
  exact tensPi_induct q (fun _ _ g =>
    p.join (g G x) (g H y) = g J (fun i => p.join (x i) (y i))) (p.join_zero _)
    (fun _ _ _ _ _ ih => by dsimp only; rw [p.join_tens,ih])
    (fun _ _ _ ih => by dsimp only; rw [p.join_push,ih])

lemma Thermal_meter_exact {ι : Type} [Fintype ι] {C w : ℝ} {G : Geo finiteKit}
    (th : ThermalLaws C G w) (b : Box ι) :
    b.thermal G 0 = 0 ∧ ∀ {s t}, 0 ≤ s → 0 ≤ t →
      dist (b.thermal G s) (b.thermal G t) = |s-t| * dist 0 (b.thermal G 1) := by
  apply radial_dist
  intro T hT t ht ht'
  have e := th.ray b (M := finiteKit.unit) none hT ht ht'
  simp only [Box.state] at e
  rw [← zero_tens_zero G b.noise.lab finiteKit.unit, interp_tens] at e
  exact (tens_inj.mp e).1

namespace Choir
variable {K : LabelKit} {R : RateAtlas K} {G : Geo K} {p : Nat.Primes} {Q : Choir R G p}
variable [ThermalAPI] [ThermalNaturalAPI]

lemma Valid.hum (hq : Q.Valid) (m : Micro) (ι : Type) [Fintype ι] :
    ∀ {t}, 0 ≤ t → ∀ w, (m.hum (R := R) (G := G) ι).point t w = m.thermals ι t w := by
  let H := G.pull (R 1)
  have he s := Thermal_meter_exact (hq.good 1).thermal (m.box ι s)
  intro T
  unfold Micro.hum
  refine RateAtlas.Family.assemble_apply ?_ ?_
    (∑ s, dist 0 ((m.box ι s).thermal H 1) ^ 2) ?_
  · let := hq.split
    intro t ht a b w h
    let q := R.splice G h
    have sp := ThermalNaturalAPI.splice q (hq.good _) (hq.good _) (hq.good _)
    change q.join _ _ = _
    unfold Micro.thermals
    rw [splice_pi]
    simp only [sp.thermal _ ht]
  · unfold Micro.thermals
    simp only [fun s => (he s).1,tensPi_zero]
  · intro t u ht hu
    unfold Micro.thermals
    rw [dist_tensPi,Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [(he s).2 ht hu,mul_pow,sq_abs]

lemma Valid.hum_variance (hq : Q.Valid) (m : Micro) (ι : Type) [Fintype ι] :
    (m.hum (R := R) (G := G) ι).variance =
      ∑ s, dist ((m.box ι s).thermal (G.pull (R 1)) 1) 0 ^ 2 := by
  rw [RayBeam.variance_eq]
  change dist ((m.hum (R := R) (G := G) ι).point 1 1) 0 ^ 2 = _
  rw [hq.hum _ _ zero_le_one]
  unfold Micro.thermals
  rw [← tensPi_zero (Parts.fpi _),dist_tensPi]

end Choir

end OAI.NumberTheory.Langlands.LatticeModifications
