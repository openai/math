module
public import OAI.NumberTheory.RankCircuits.Dynamo.TwinGerm
public import OAI.NumberTheory.RankCircuits.Dynamo.Tracking

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

open RP

open Crystal.Deck

namespace Anchor

open Zoom

variable {D} {S : V.Pt} {P : Sync.Play V} {f : Ramp.Profile}
variable {a : Bay} (q : D.Anchor S a) (l : D.Listener S P f)
variable {h : Hist} {r : Row} (z : a.HasRow h r)
variable {d : Duet} (w : a.Has h d)

open HighSeas

variable {c b : Clocks}
variable (x : ifst b - ifst c ≼ 1) (y : isnd b - isnd c ≼ 1)


@[trop_unfold] private abbrev leaps : ℕˢ := powerN 0 918

@[internal] def extend (c b : Clocks) (i : ℕˢ) : Clocks :=
  ipair (ifst c + i*(ifst b-ifst c)) (isnd c + i*(isnd b-isnd c))

@[simp] theorem extend_zero (c b) : extend c b 0 = c := by standardize; simp
@[simp] theorem extend_one (c b) : extend c b 1 = b := by standardize; simp

variable (a1 : |ifst c| ≤ 11*W^3) (a2 : |isnd c| ≤ 11*W^3)

include x y a1 a2

private theorem fits {i} (h : i ≤ leaps) :
    |ifst (extend c b i)| ≤ 12*W^3 ∧ |isnd (extend c b i)| ≤ 12*W^3 := by
  simp [extend]
  xrtrop +cash

omit x y a1 a2 in
private theorem leap (c b : Clocks) (i) :
    (ifst (extend c b (i+1)) - ifst (extend c b i) = ifst b-ifst c) ∧
    (isnd (extend c b (i+1)) - isnd (extend c b i) = isnd b-isnd c) := by
  standardize; push_cast; constructor <;> ring

include q w


include l in
private theorem to_chord :
    (D.twin S h d b).d ((D.twin S h d c).seg
      (D.twin S h d (extend c b leaps)) (ρ leaps)⁻¹) ≺ 1 := by
  have fit (i) (hi : i ≤ leaps) : Center (extend c b i) := by
    constructor <;> trop only [fits x y a1 a2 hi]
  have m := Polygon.deviation (fun i => D.twin S h d (extend c b i)) (by legal) leaps
    (by trop)
    (show 0 ≤ 1/uR^920 by trop) (by
      intro i hi
      have a := leap c b i
      have b' := leap c b (i+1)
      have g := q.twin_defect l w (by trop) (by trop)
        (fit i (by xrtrop +cash)) (fit (i+1+1) (by xrtrop +cash)) (fit (i+1) hi.le)
        (by trop) (by trop)
      trop) (j:=1) (by xrtrop +cash)
  simp at m
  xrtrop only [m] unfold [uR]


private theorem wide_tail {z : 𝕜} (hz : |z| ≤ ρ (U^930)) :
    (D.twin S h d c).tail (D.twin S h d (extend c b leaps)) z -
      Normal.rtail (ρ leaps * ρ (hsqrt (separation c b))) z ≺ ρ leaps := by
  let e := extend c b leaps
  have m := fits x y a1 a2 (le_refl leaps)
  have swing : (both d c).Swing (both d e) := by
    simp only [both,Fuel.swing_pair,Fuel.ok_pair]
    refine ⟨⟨duet_ne d,by trop,by trop⟩,⟨duet_ne d,?_,?_⟩,?_,?_⟩
    · unfold e; trop
    · unfold e; trop
    · simp [e,extend]; trop
    · simp [e,extend]; trop
  have eq : (both d c).sigma (both d e) = leaps * hsqrt (separation c b) := by
    simp only [both,Fuel.sigma_pair,e,extend,separation]
    standardize
    rw [← Real.sqrt_sq (show 0 ≤ (_:ℝ) from Nat.cast_nonneg _), ← Real.sqrt_mul (sq_nonneg _)]
    rw [Real.sqrt_sq (Nat.cast_nonneg _)]
    congr 1; ring
  have u := (q.plate w)
  obtain ⟨_,pa,fa,fb⟩ := u.passive
  have n := u.physics.normal pa (by simp [both,fa,fb]) swing hz

  have sm : hsqrt (separation c b) ≼ 1 := by unfold separation; xrtrop +cash
  rw [eq,Scale.res_mul (by trop) (by trop)] at n
  have tc : (D.twin S h d c).d (D.spark (both d c) (D.start S h)) ≤ ρ (U^911) :=
    u.track (by trop) (by trop)
  have te : (D.twin S h d e).d (D.spark (both d e) (D.start S h)) ≤ ρ (U^911) :=
    u.track m.1 m.2
  change (D.twin S h d c).tail (D.twin S h d e) _ - _ ≺ _
  rtrop only [n,tc,te,(D.twin S h d c).abs_tail_sub (D.twin S h d e)
    (D.spark (both d c) (D.start S h)) (D.spark (both d e) (D.start S h)) z]

-- As Assembly/Sheet
omit [A.BoxCompact] q w x y a1 a2 in
private theorem seg_tail (X Y : V.Pt) {t : 𝕜} (ht : 0 ≤ t) (ht' : t ≤ 1) (u : 𝕜) :
    X.tail (X.seg Y t) (t*u) = t * X.tail Y u := by
  suffices X.tail (X.seg Y t) (t*u) ^ 2 = t^2 * X.tail Y u^2 by cash
  flat X Y
  rw [← mul_pow]; congr 1; cash

include l

theorem gaussian {z : 𝕜} (hz : |z| ≤ uR) :
    (D.twin S h d c).tail (D.twin S h d b) z =ₐ[2]
      Normal.rtail (ρ (hsqrt (separation c b))) z := by
  have k := q.to_chord l w x y a1 a2
  have m := q.wide_tail w x y a1 a2 (z:=(ρ leaps)*z) (by xrtrop unfold [uR])
  rw [Normal.rtail_scale _ _ (by rtrop)] at m
  have lip := (D.twin S h d c).abs_tail_sub (D.twin S h d b) (D.twin S h d c)
    ((D.twin S h d c).seg (D.twin S h d (extend c b leaps)) (ρ leaps)⁻¹) z
  have eq := seg_tail (D.twin S h d c) (D.twin S h d (extend c b leaps))
    (t:=(ρ leaps)⁻¹) (by rtrop) (by rtrop) ((ρ leaps)*z)
  have p : 0 < ρ leaps := by rtrop
  rw [inv_mul_cancel_left₀ p.ne'] at eq
  rw [Pt.d_self,eq] at lip
  xtrop only [p,lip,k,m]


theorem gaussian_ui :
    (D.twin S h d c).UITail (D.twin S h d b) := by
  intro a p r
  let z := min a uR
  have sm : hsqrt (separation c b) ≼ 1 := by unfold separation; xrtrop +cash
  have u := Normal.rtail_ui (b:=1) (σ:=ρ (hsqrt (separation c b))) (a:=z)
    (by trop) (by rtrop) (by unfold z; trop) (by unfold z; rtrop)
  have g := q.gaussian l w x y a1 a2 (z:= -z) (by unfold z; trop)
  have j := (D.twin S h d c).tail_mono (D.twin S h d b) _ _ le_rfl le_rfl
    (show -a ≤ -z by unfold z; trop)
  rtrop only [u,g,j]

end Anchor
end OAI.NumberTheory.RankCircuits.Harp.Instrument
