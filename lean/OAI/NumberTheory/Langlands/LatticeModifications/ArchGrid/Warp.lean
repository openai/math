module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid.Kick
public import OAI.NumberTheory.Langlands.LatticeModifications.Tuned
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ReadAPI
import OAI.NumberTheory.Langlands.Fr.Clear

/-!
# Playing across a small warp

A message comparison gives a parallel comparison of the straightened
outputs. We only require the two trajectories to match through the
duration in question.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid

open Compression Choir Real Period Matrix

def playErr (ι : Type) (m : Micro) (δ : ℝ) : ℝ :=
  11 * m.soot + realC * dimCost ι *
    (tiny m ^ (1 / 16 : ℝ) + δ ^ (1 / 3 : ℝ))

variable [ShellAPI] [RealAPI] [ReadAPI] [SpliceAPI]
  {ι : Type} [Fintype ι] [DecidableEq ι] {D : Lab finiteKit}
  {p : Nat.Primes} {m : Micro} {T U : Traj p ι}
  {K : LabelKit} {R : RateAtlas K} {G : EN.Geo K} {Q : Choir R G p}
  {A : GL ι ℝ} {v : Msg ι Unit D} {δ t : ℝ}

structure Testimony (Q : Choir R G p) (m : Micro) (v : Msg ι Unit D)
    (T U : Traj p ι) (A : GL ι ℝ) (t : ℝ) : Prop where
  choir : Q.Valid
  large : Resonant m
  small : tiny m ≤ 1 / 2
  ripe : RipeAt m m.coarse v
  left : T.Sane ∧ T.Bounded m.coarse
  right : U.Sane ∧ U.Bounded m.coarse
  time : 0 ≤ t
  see : T.See U A t

omit [ShellAPI] [RealAPI] [ReadAPI] [SpliceAPI] in
private theorem metric {X : Type*} [MetricSpace X] {x x' y y' a b : X}
    {e f g : ℝ}
    (hx : dist x a ≤ e) (hy : dist y y' ≤ e) (ha : dist a b ≤ f)
    (hb : dist b x' ≤ g) :
    |dist x y - dist x' y'| ≤ 2*e + f + g := by
  have bnd : dist x x' ≤ e + f + g := by
    linarith [dist_triangle x a x', dist_triangle a b x']
  rw [abs_le]
  constructor <;> linarith [dist_triangle x x' y, dist_triangle x' x y,
    dist_comm x x', dist_triangle x' y y', dist_triangle x' y' y, dist_comm y y']

namespace Testimony

private theorem warp (h : Testimony Q m v T U A t)
    {w : Msg ι Unit D} (hs : w.Valid) (hw : Displaced A v w (tiny m) δ) :
    |dist ((Q.sing m v T).point t) ((Q.sing m v U).point t) -
      dist (played (Q.model 1) w U.Λ U.M t) (played (Q.model 1) v U.Λ U.M t)| ≤
      (playErr ι m δ - m.soot) * t := by
  let z := v.push (lin A) (.refl Unit)
  have hz : z.Valid := ⟨h.ripe.valid.pos,h.ripe.valid.fair⟩
  have ht := h.time
  have k := (h.choir.player 1).moves h.ripe.valid
  have word : dist (played (Q.model 1) z U.Λ U.M t) (played (Q.model 1) w U.Λ U.M t) ≤
      realC * dimCost ι * δ ^ (1 / 3 : ℝ) * t * √(1:ℝ) := by
    have params : ∃ g b, Fr.Bounds g b U.M t := by
      obtain ⟨_,e⟩ := (Fr.eventually_bounds 1 h.right.1.step t).exists
      exact ⟨_,_,e⟩
    obtain ⟨g,b,e⟩ := params
    let E : Traj.Env p ι := ⟨U.Λ,g,b⟩
    change dist (played _ _ E.Λ _ _) (played _ _ E.Λ _ _) ≤ _
    rw [k.played_eq E hz ht e, k.played_eq E hs ht e, dist_comm]
    refine (k.ok E hs ht e).y.message z hw.blur hw.smooth (fun _ => rfl)
      (FinLaw.expect_le _ (fun i _ => ?_))
    rw [← hw.blur]
    exact hw.letter i
  refine le_trans (metric
    ((h.choir.inTune h.large h.ripe h.left.1 h.left.2).error 1 ht)
    ((h.choir.inTune h.large h.ripe h.right.1 h.right.2).error 1 ht)
    (k.transport h.left.1.step h.right.1.step ht h.see (tiny_pos m).le h.small hw.near) word) ?_
  change _ + realC * dimCost ι * _ * _ * √(1:ℝ) + _ ≤ _
  unfold playErr
  simp
  exact le_of_eq (by ring)

theorem quiet (h : Testimony Q m v T U A t)
    (hw : Displaced A v v (tiny m) δ) :
    dist ((Q.sing m v T).point t) ((Q.sing m v U).point t) ≤ playErr ι m δ * t := by
  have a := h.warp h.ripe.valid hw
  rw [dist_self,sub_zero] at a
  exact le_trans (le_abs_self _) (a.trans (mul_le_mul_of_nonneg_right
    (sub_le_self _ m.soot_pos.le) h.time))

omit [ShellAPI] [RealAPI] [ReadAPI] [SpliceAPI] in
private theorem scalar {a b c s t x y : ℝ}
    (w : |x - y| ≤ (a-s)*t) (l : (b-c-s)*t ≤ y) (u : y ≤ b*t) :
    |x - b*t| ≤ (a+c)*t := by
  rw [abs_le] at *
  constructor <;> linarith

theorem kick (h : Testimony Q m v T U A t)
    {s : Smooth ι D} (hs : v.smooth = some s)
    {k : ℤ} (hk : |s.scale.step k| ≤ 1)
    (hw : Displaced A v (v.step s k) (tiny m) δ) :
    |dist ((Q.sing m v T).point t) ((Q.sing m v U).point t) -
      speed (G.pull (R 1)) 1 s.scale * |s.scale.step k| * t| ≤
      (playErr ι m δ + 2 * thermalC * (s.scale.d.val * s.scale.step k)^2) * t := by
  have z : v.step s 0 = v := by
    have zz : ∀ i, s.offset v.σ 0 i = 0 := fun _ => by funext; simp [Smooth.offset,Scale.step]
    apply Msg.ext
    · rfl
    · rfl
    · simp [Msg.step,zz]
  have law := h.large.shell (h.choir.player 1) h.ripe
  refine scalar (h.warp (h.ripe.valid.step ..) hw) ?_ ?_
  · rw [dist_comm]
    simpa [z] using law.step_lower h.right.2 h.time hs 0 k (by rwa [sub_zero])
  · rw [dist_comm]
    simpa [z] using law.step_upper h.right.2 h.time hs 0 k

end Testimony
end OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid
