/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Incline
import OAI.NumberTheory.RankCircuits.Assembly.NearFlag

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


namespace Slope
open Stairs

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κD : HX.Sig G} {D : HX G κD} {V : C.Obj} {W : D.Obj}
variable (S : Slope V) (u : ℝˢ)

def apron (r : ℝˢ) := if r ≤ u then (⊤ : V.Sub) else S.tail r
@[legal] theorem legal_apron : Legal (S.apron u) := by unfold apron; legal

def shelf := ramp (S.apron u)
lemma shelf_follows : Follows (S.apron u) (S.shelf u) :=
  Nested.follows (by
    intro r q hr hq h
    unfold apron
    split_ifs with a b
    · exact le_rfl
    · exact (b (h.trans a)).elim
    · exact le_top
    · exact S.nested hr hq h)

lemma shelf_lift {f : CutMap V W} (R : Slope W)
    (h : ∀ r, StairFrac r → f (S.tail r) = R.tail r) :
    f.map (S.shelf u) = R.shelf u := by
  ext1 x
  refine (S.shelf_follows u).through (R.shelf_follows u)
    (fun a b => f a = b) f.top f.bot ?_ x
  intro r hr
  unfold apron; split
  · exact f.top
  · exact h r hr



lemma shelf_small (p : 0 ≤ u) (hu : u ≺ 1) : (S.shelf u).nd S.flag ≺ 1 := by
  have on := (S.shelf_follows u).on
  have off := S.follows.on
  have n : (S.shelf u).Nudged S.flag (2*u) := by
    constructor
    · intro t
      by_cases l : t - 2*u ≤ (grid G).lo
      · rw [off.low l]; exact le_top
      apply le_trans _ (S.flag.antitone (show t-2*u ≤ t by trop))
      rcases (grid G).cases t with a|b|⟨i,h⟩
      · rw [off.low a]; exact le_top
      · rw [on.high b]; exact bot_le
      rw [lo] at l
      rw [(S.shelf_follows u).cell h, S.follows.cell h,
          apron, ite_eq_right (by linarith [(frac_spec i).1,(frac_spec i).2.1,h.2])]
    · intro t
      apply le_trans _ ((S.shelf u).antitone (show t-2*u ≤ t by trop))
      refine S.follows.through (S.shelf_follows u) (· ≤ ·) le_rfl le_rfl ?_ t
      intro r _; unfold apron; split
      · exact le_top
      · exact le_rfl
  have m : G.Mod (2*u) := by trop
  rtrop only [n.nd_sq m,n.nd₁ m,hu]


private lemma drop {f : index G → G.R} (l : Legal f)
    (h : ∀ i, 1 ≼ frac i → f i ≺ 1) :
    ∃ u : ℝˢ, 0 ≤ u ∧ u ≺ 1 ∧ ∀ i, ¬ frac i ≤ u → f i ≺ 1 := by
  obtain ⟨g,t⟩ := l.approxRes
  have m j : (⊥ : Scale).Tiny (min (frac j) |g j|) := by
    by_cases a : 1 ≼ frac j
    · rtrop only [t j,(part j).1,h j a]
    trop only [a,(part j).1]
  obtain ⟨u,m,p,e⟩ := Legal.exists_tiny_bound (by legal) m
  refine ⟨u,p.le,by trop,fun i hi => ?_⟩
  rtrop only [t i, m, hi, e i]

def beep (X : V.Flag) (i : index G) :=
  profile (S.apron u) X i * V.volumeUnit⁻¹

@[legal] lemma legal_beep : Legal (S.beep u) := by unfold beep profile; legal

private lemma shelf_pair (X : V.Flag) :
    (S.shelf u).npair X = avg (S.beep u X) := by
  rw [Flag.npair_eq,(S.shelf_follows u).pair,div_eq_mul_inv]
  exact (avg_mul _ _ ((S.shelf_follows u).profile_legal X)).symm


private lemma beep_eq (X : V.Flag) (i) :
    S.beep u X i = if frac i ≤ u then G.res (frac i) * X.ntr else S.signal X i := by
  rw [beep,profile,apron]
  split
  · rw [wish_eq, Flag.moment_top,Flag.ntr_eq]
    ring
  rfl

lemma compare (R : Slope W) (X : V.Flag) (Y : W.Flag)
    (t : X.ntr - Y.ntr ≼ 1)
    (h : ∀ i, 1 ≼ frac i → S.signal X i - R.signal Y i ≺ 1) :
    ∃ u : ℝˢ, 0 ≤ u ∧ u ≺ 1 ∧ (S.shelf u).npair X - (R.shelf u).npair Y ≺ 1 := by
  obtain ⟨u,p,q,e⟩ := drop (f:=fun i => S.signal X i - R.signal Y i) (by legal) h
  obtain ⟨i,k⟩ := some_average (fun i => S.beep u X i - R.beep u Y i)
  have b : S.beep u X i - R.beep u Y i ≺ 1 := by
    rw [beep_eq,beep_eq]
    split
    · rename_i s
      rw [← mul_sub]
      rtrop only [s,q,(part i).1,t]
    exact e i (by assumption)
  refine ⟨u,p,q,?_⟩
  rw [shelf_pair,shelf_pair, ← avg_sub (S.beep u X) (R.beep u Y)]
  trop only [b,k]


lemma neutral_of_signal (X Y : V.Flag) (d : X.nd Y ≼ 1)
    (h : ∀ i, 1 ≼ frac i → S.signal X i - S.signal Y i ≺ 1) :
    S.flag.npair X - S.flag.npair Y ≺ 1 := by
  obtain ⟨u,p,q,k⟩ := S.compare S X Y (by trop [X.abs_ntr_sub_le_nd₁ Y,X.nd₁_le_nd Y]) h
  trop only [d,k,S.shelf_small u p q,(S.shelf u).abs_npair_diff S.flag X Y]


end Slope
end OAI.NumberTheory.RankCircuits.Collision
