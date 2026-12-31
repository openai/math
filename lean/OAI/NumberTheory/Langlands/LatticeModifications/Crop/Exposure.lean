module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Lane
public import OAI.NumberTheory.Langlands.LatticeModifications.ActivationAPI
import OAI.NumberTheory.Langlands.LatticeModifications.WarmBounds
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# The three measurements on one message

In a warm posture we have direct norm and pair estimates. For the
straight case we can use warm measurements too if there is a bracket;
to allow arbitrary bounds we also check directly by approximating
both ends by points on a single ray.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open EN Traj Real Compression ArithmeticIntersections.Meters

variable {m : Micro} {w h s t : ℝ}

/-- Error budget in one row, before multiplying by the physical rate. -/
abbrev slack (m : Micro) (h : ℝ) := m.M ^ (0.04:ℝ) * h^2

lemma Massive.hundred (hm : Massive m) : 100 ≤ m.M := by growth [hm]

lemma Massive.soot (hm : Massive m) : m.soot ≤ (m.M^900)⁻¹ := by
  simpa [Real.rpow_neg (by positivity : 0 ≤ m.M)] using
    (Micro.soot_le (m := m) (x := 900) (by growth [hm]))

private lemma warm_err (hm : Massive m) (hh : 0 < h) (hw : 0 < w) (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ m.M^51 * h) :
    2 * m.soot * t^2 * w + (m.soot*s^2*w + (m.offsets h)^2*w) ≤ w * slack m h := by
  growth unfold [Micro.offsets] [hm,hm.soot,m.soot_pos,hh,hw,hs,hst,ht]

private lemma close_err (hm : Massive m) (hh : 0 < h) (hw : 0 < w) (ht₀ : 0 ≤ t)
    (ht : t ≤ m.M^51 * h) :
    (m.offsets h * √w + 5*m.soot*t*√w)^2 ≤ w * slack m h := by
  growth unfold [Micro.offsets] [hm,hm.soot,m.soot_pos,hh,hw,ht₀,ht]

private lemma straight_err (hm : Massive m) (hh : 0 < h) (hw : 0 < w) (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ m.M^51 * h)
    {a b V : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hv : V ≤ m.lg^11)
    (he : b^2 = (t-s)^2 * (V * w))
    (hd : |a-b| ≤ 5*m.soot*t*√w + 5*m.soot*s*√w) :
    |a^2 - (t-s)^2 * (V * w)| ≤ w * slack m h := by
  have hb' : b ≤ m.M^52*h*√w := by
    growth [hm,hh,hw,hs,hst,ht,hb,hv,he]
  have hd' : |a-b| ≤ (m.M^800)⁻¹*h*√w := hd.trans (by
    growth [hm,hm.soot,m.soot_pos,hh,hw,hs,hst,ht])
  rw [← he,sq_sub_sq,abs_mul]
  growth [hm,hh,hw,ha,hb,hb',hd']

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    {E : Env p ι} {x : E.WarmPair} {z : Traj p ι}
    {H : Geo finiteKit} {P : PhysicalModel p H}
    {M : Lab finiteKit} {a : Msg ι Unit M}

/-- Calibration and cocoon measurements from one message. -/
structure Tested (m : Micro) (P : PhysicalModel p H) (w : ℝ)
    (a : Msg ι Unit M) (r : Traj p ι → ℝ → State H M) : Prop where
  massive : Massive m
  shell : ShellLaws m m.coarse P w a
  moves : ShellMoves P w a
  error {z : Traj p ι} : z.Sane → z.Bounded m.coarse → ∀ {t}, 0 ≤ t →
    dist (r z t) (played P a z.Λ z.M t) ≤ 5*m.soot*t*√w
  ray {z : Traj p ι} : z.Sane → z.Bounded m.coarse → ∀ {t s}, 0 ≤ t → 0 ≤ s →
    dist (r z t) (r z s)^2 = (t-s)^2 * (a.disp H w * w)

lemma Pose.bound {G} (k : Pose m G t s E x z) (hg : 0 ≤ G) : |x.moment| ≤ G := by
  rcases k.experiment with a | ⟨_, _, _, _, _, _, rfl⟩
  · exact a.ready.moment
  · simpa [straight]

variable {r : Traj p ι → ℝ → State H M}

lemma Tested.chart (ok : Tested m P w a r)
    (hh : 0 < h) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ m.M^51 * h)
    (k : Pose m (m.offsets h) t s E x z) :
    Chart t s (a.disp H w * w) (x.moment*w) (w * slack m h)
      (r z t) (E.run P a t x.upper) (E.run P a s x.lower) := by
  have ht₀ := hs.trans hst
  have hw := ok.shell.good.pos
  have err := warm_err ok.massive hh hw hs hst ht
  have errS : m.soot*s^2*w + (m.offsets h)^2*w ≤ w * slack m h :=
    (le_add_of_nonneg_left (by positivity)).trans err
  have errT : m.soot*t^2*w ≤ w * slack m h :=
    (le_trans (by gcongr; exact le_mul_of_one_le_left (by positivity) (by norm_num))
      ((le_add_of_nonneg_right (by positivity)).trans err))
  have close := close_err ok.massive hh hw ht₀ ht
  have dp : dist (played P a z.Λ z.M t) (r z t) ≤ 5*m.soot*t*√w :=
    by rw [dist_comm]; exact ok.error k.sane k.bounded ht₀
  rcases k.experiment with u | ⟨y,ys,yb,yz,bt,bs,rfl⟩
  · refine ⟨?_,?_,?_,?_⟩
    · have := (abs_add_le ..).trans <| (add_le_add
        (ok.shell.warm_diff u hst) (ok.shell.warm_lower u)).trans err
      convert! this using 2
      ring
    · convert! (ok.shell.warm_lower u).trans errS using 2
      ring
    · convert! (ok.shell.warm_pair u hst).trans errT using 2
      ring
    · exact (pow_le_pow_left₀ dist_nonneg
        ((dist_triangle ..).trans (add_le_add (ok.moves.warm u) dp)) 2).trans close
  · have eq {d} (hd : 0 ≤ d) (bd : E.Bounds y d) :
        E.run P a d (E.path y.M d) = played P a y.Λ y.M d := by
      rw [← bd.eq]
      exact (ok.shell.played_eq _ ok.shell.ripe.valid hd bd.bounds).symm
    dsimp only [straight]
    rw [eq ht₀ bt, eq hs bs]
    refine ⟨?_,?_,?_,?_⟩
    · have := (ok.shell.norm_sq yb ht₀).trans errT
      rw [ys.mean] at this
      convert! this using 2
      ring
    · have := (ok.shell.norm_sq yb hs).trans
        ((le_add_of_nonneg_right (by positivity)).trans errS)
      rw [ys.mean] at this
      convert! this using 2
      ring
    · apply straight_err ok.massive hh hw hs hst ht dist_nonneg dist_nonneg
        ok.shell.disp.2 (ok.ray ys yb ht₀ hs)
      rw [abs_sub_comm]
      exact (dist_dist_dist_le ..).trans
        (add_le_add (ok.error ys yb ht₀) (ok.error ys yb hs))
    · rw [ok.moves.see_eq ys.step k.sane.step ht₀ yz]
      have : 0 < m.offsets h := by unfold Micro.offsets; positivity
      exact (pow_le_pow_left₀ dist_nonneg
        (dp.trans (le_add_of_nonneg_left (by positivity))) 2).trans close

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
