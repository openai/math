module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Fabric
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Eye
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.LiftBasic

/-!
# Window lift through word presentations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open Shadow Standard
open scoped Ac

variable {B : Base} [B.R.NeutralTensor]

/-- Reflection of rationality in ambient neutral wires. -/
def Reflect (B : Base) [B.R.NeutralTensor] : Prop :=
  ∀ (X Y : B.R.NG) (f : Mor X X), 0 < B.R.rkNG (aid Y) →
    (B.R.ofNG (X ⊗ₒ Y)).Rat (B.R.ofNG (X ⊗ₒ Y)) (f ▷ₐ Y) →
    (B.R.ofNG X).Rat (B.R.ofNG X) f

variable (T : Tower B) [SecondCountableTopology T.K] [T.low.CoreScores]
  {p : Nat.Primes} (e : Evaluations B p)

local notation "W" => T.low.wires
local notation "F" => T.low.frame
local notation "H" => T.low.frame_good

omit [T.low.CoreScores] in
theorem rank_size (Y : (W).C) : (B.R.ofNG Y).rank = (W).size Y :=
  ((len B.R.G).rk_aid (B.R.ofNG Y).gen).symm

theorem word_rank (w : B.pool.Word) (f : Mor w.baseObj w.baseObj) :
    T.low.score.rank ((F).put w f) = B.R.rkNG f / (W).size w.baseObj := by
  rw [((H).pres w).rank,div_eq_mul_inv]; rfl

variable [B.R.Spot]

theorem open_of_clear {X Y : (W).C} {f : Mor X Y} (h : (W).score.Clear f) :
    Opened e (B.R.ofNG X) (B.R.ofNG Y) 0 f :=
  opened_of_integral ((T.low.clear_iff_integral f).mp h)

variable (k : Reflect B)
include k

theorem pole_put (w : B.pool.Word) (a) (f : Mor w.baseObj w.baseObj) :
    (T.ambientAperture e).pole a ((F).put w f) ↔
    Opened e (B.R.ofNG w.baseObj) (B.R.ofNG w.baseObj) a f := by
  refine iff_of_eq ((H).toSound.lift_eq (fun u => wPole e u a) ?_ w f)
  intro u v Y i pos hi _ g
  have r : 0 < (B.R.ofNG Y).rank := (T.rank_size Y).symm ▸ pos
  have map := opened_iff (a := a) (f := g ▷ₐ Y)
    (T.open_of_clear e hi) (T.open_of_clear e ((W).clear_inv hi)) i.hom_inv
  exact propext ((Iff.intro (fun h => h.wr r) (opened_of_wr (k _ _ g pos) r)).trans map.symm)

omit k in
private theorem cancelRatio {x a b c d r : ℝ} (p : r ≠ 0)
    (h : c = a*r) (k : d = b*r) : x = a/b ↔ x = c/d := by
  rw [h,k,mul_div_mul_right _ _ p]

theorem q_put {w : B.pool.Word} {a} {f : Mor w.baseObj w.baseObj}
    (h : (T.ambientAperture e).pole a ((F).put w f)) (s) :
    (T.ambientAperture e).q a s ((F).put w f) =
      radius e (B.R.ofNG w.baseObj) (B.R.ofNG w.baseObj) a s f / (W).size w.baseObj := by
  refine (H).toSound.lift_rel (fun u g x =>
    (T.ambientAperture e).pole a ((F).put u g) → x = wRead e u a s g)
    (fun u g => wRead e u a s g) ?_ (fun _ _ _ => rfl) w f h
  intro x u v Y i pos hi eq g
  dsimp only
  rw [← eq]
  refine imp_congr_right fun o => ?_
  have og := (T.pole_put e k _ _ _).mp o
  have r : 0 < (B.R.ofNG Y).rank := (T.rank_size Y).symm ▸ pos
  have map := radius_eq (f := g ▷ₐ Y) (T.open_of_clear e hi)
    (T.open_of_clear e ((W).clear_inv hi)) i.hom_inv (og.wr r) s
  have num := map.trans (e.qShift_wr og r s)
  have denom := ((W).size_iso i).symm.trans ((W).size_tensor ..)
  refine cancelRatio r.ne' num ?_
  rw [T.rank_size]; exact denom

namespace Glass
local notation "A" => T.ambientAperture e
local notation "P" => T.pole_put e k
local notation "Q" => T.q_put e k

omit [B.R.Spot] k in
private theorem pair (x y : B.model.R) :
    ∃ w f g, (F).put w f = x ∧ (F).put w g = y := by
  classical
  obtain ⟨s,m⟩ := B.model.cover x
  obtain ⟨t,n⟩ := B.model.cover y
  obtain ⟨w,i⟩ := B.pool.exists_word (s ∪ t)
  obtain ⟨f,h⟩ := (H).exists_put w (B.model.mono (by rw [i]; exact Finset.subset_union_left) m)
  obtain ⟨g,h'⟩ := (H).exists_put w (B.model.mono (by rw [i]; exact Finset.subset_union_right) n)
  exact ⟨_,_,_,h,h'⟩

variable {x y : B.model.R} {a b : ℝ}

theorem scalar (c) : (A).pole 0 (algebraMap B.k _ c) := by
  obtain ⟨w,_⟩ := B.pool.exists_word ∅
  rw [← (H).scalar w, P]
  exact T.open_of_clear e ((W).clear_scalar ..)

theorem plus (hx : (A).pole a x) (hy : (A).pole a y) :
    (A).pole a (x+y) ∧ ∀ s, (A).q a s (x+y) ≤ (A).q a s x + (A).q a s y := by
  obtain ⟨w,f,g,rfl,rfl⟩ := pair T x y
  have i := (P w _ _).mp hx
  have j := (P w _ _).mp hy
  rw [← (H).add]
  have m := (P w a (f+g)).mpr (le_trans (le_min i j) (e.spot.depth_add _ _ f g))
  refine ⟨m,fun s => ?_⟩
  rw [Q hx,Q hy,Q m, ← add_div]
  exact div_le_div_of_nonneg_right (e.qShift_add i j s) (Wires.word_pos («W» := W) w).le

theorem prod (hx : (A).pole a x) (hy : (A).pole b y) :
    (A).pole (a+b) (x*y) ∧ ∀ s,
      (A).q (a+b) s (x*y) ≤ min ((A).q a s x) ((A).q b s y) := by
  obtain ⟨w,f,g,rfl,rfl⟩ := pair T x y
  have i := (P w _ _).mp hx
  have j := (P w _ _).mp hy
  rw [← (H).seq,add_comm a b]
  have m := (P w (b+a) (g ≫ₐ f)).mpr (j.seq i)
  refine ⟨m,fun s => ?_⟩
  rw [Q hx,Q hy,Q m]
  obtain ⟨l,r⟩ := le_min_iff.mp (e.qShift_seq j i s)
  have pos := (Wires.word_pos («W» := W) w).le
  exact le_min (div_le_div_of_nonneg_right r pos) (div_le_div_of_nonneg_right l pos)

theorem slide (hx : (A).pole a x) (p) :
    (A).pole a (B.model.move p x) ∧ ∀ s,
      (A).q a s (B.model.move p x) = (A).q a s x := by
  obtain ⟨w,f,rfl⟩ := (H).toSound.cover x
  rw [(H).move]
  have m := (P (w.move p) a f).mpr ((P w _ _).mp hx)
  exact ⟨m,fun s => (Q m s).trans (Q hx s).symm⟩

theorem bounds (hx : (A).pole a x) (s) :
    0 ≤ (A).q a s x ∧ (A).q a s x ≤ T.low.score.rank x := by
  obtain ⟨w,f,rfl⟩ := (H).toSound.cover x
  rw [Q hx,T.word_rank]
  have r := (Wires.word_pos («W» := W) w).le
  exact ⟨div_nonneg (e.qShift_nonneg ..) r, div_le_div_of_nonneg_right
    (e.qShift_le ((P w _ _).mp hx) _) r⟩

theorem glass : (A).Laws T.low.score.rank where
  pole_scalar := scalar T e k
  pole_mono {a b x} hx h := by
    obtain ⟨w,f,rfl⟩ := (H).toSound.cover x
    exact (P w _ _).mpr (((P w _ _).mp hx).mono h)
  pole_add i j := (plus T e k i j).1
  pole_mul i j := (prod T e k i j).1
  pole_move i p := (slide T e k i p).1
  nonneg i _ := (bounds T e k i _).1
  zero {s} _ := by
    have h := scalar T e k 0
    rw [map_zero] at h
    have r := bounds T e k h s
    rw [T.low.score.rank_eq_zero.mpr rfl] at r
    exact r.2.antisymm r.1
  le_rank i _ := (bounds T e k i _).2
  add i j _ := (plus T e k i j).2 _
  mul i j _ := (prod T e k i j).2 _
  move i _ p := (slide T e k i p).2 _
  mono {a s t x} hx _ st := by
    obtain ⟨w,f,rfl⟩ := (H).toSound.cover x
    rw [Q hx,Q hx]
    exact div_le_div_of_nonneg_right (e.qShift_mono _ _ f _ st)
      (Wires.word_pos («W» := W) w).le
  shift {a b s x} hx hb hs := by
    obtain ⟨w,f,rfl⟩ := (H).toSound.cover x
    have i := (P w _ _).mp hx
    rw [Q hx,Q ((P w _ _).mpr (i.mono (le_add_of_nonneg_right hb)))]
    rw [← mul_div_assoc, ← mul_div_assoc, mul_comm (s+b), mul_comm s]
    exact congrArg (· / _) (e.qShift_delay i hs.le hb)

end Glass

variable [∀ L : T.Level, L.CoreScores]

omit [T.low.CoreScores] in
lemma apertureAt_laws (b : Option T.Level) :
    (T.apertureAt b e).Laws T.low.score.rank where
  pole_scalar c := ⟨(Glass.glass T e k).pole_scalar c,
    fun L _ => (L.score.clear_algebraMap _).rat⟩
  pole_mono h l := ⟨(Glass.glass T e k).pole_mono h.1 l,h.2⟩
  pole_add h g := ⟨(Glass.glass T e k).pole_add h.1 g.1,fun L x =>
    L.score.rat_add (h.2 L x) (g.2 L x)⟩
  pole_mul h g := ⟨(Glass.glass T e k).pole_mul h.1 g.1,fun L x =>
    L.score.mul.rat (h.2 L x) (g.2 L x)⟩
  pole_move h p := ⟨(Glass.glass T e k).pole_move h.1 p,fun L x =>
    (L.score.pres_move _).rat_iff.mpr (h.2 L x)⟩
  nonneg h := (Glass.glass T e k).nonneg h.1
  zero := (Glass.glass T e k).zero
  le_rank h := (Glass.glass T e k).le_rank h.1
  add h g := (Glass.glass T e k).add h.1 g.1
  mul h g := (Glass.glass T e k).mul h.1 g.1
  move h := (Glass.glass T e k).move h.1
  mono h := (Glass.glass T e k).mono h.1
  shift h := (Glass.glass T e k).shift h.1

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
