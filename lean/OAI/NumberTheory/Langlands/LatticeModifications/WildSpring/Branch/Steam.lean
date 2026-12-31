module

public import OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch.Trickle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sway

/-!
# Height pulled through branch; old precision keeps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch

open _root_.CategoryTheory AG Space Wall

variable {R : Roster} {S : Shape R} {A B : R.Alg} {O : Layer S} {b : Branch R.toGround}

open Polynomial

lemma Clear.relaxed_dvd {t : R.Coord A} (h : b.Clear t) (m n) :
    R.relaxed m (b.run.app t) n ∣ R.relaxed m t (b.stretch n) := by
  cases n with
  | none => exact dvd_zero _
  | some n =>
    change R.margin m (aeval t b.f) ^ (R.p ^ (m+1) * n.val - 1) ∣
      R.margin m t ^ (R.p ^ (m+1) * (b.e.val * n.val) - 1)
    unfold Ground.margin
    rw [f_eval,map_mul,map_pow,mul_pow,← pow_mul, ← mul_one (_ ^ (_ * (_ * _) - 1) : R.Coord A)]
    refine mul_dvd_mul (pow_dvd_pow _ ?_) ((h.up.map _).pow _).dvd
    rw [Nat.mul_sub,mul_one,mul_left_comm b.e.val]
    exact Nat.sub_le_sub_left b.e.pos _

lemma Clear.nudges {t : R.Coord A} (h : b.Clear t)
    (T : Trait S) (N : Precision S) (m) (z : S.inputs A) :
    ∃ y, (b.trait T).nudge (b.prec N) m t z = T.nudge N m (b.run.app t) y := by
  choose y hy using fun i => dvd_mul_of_dvd_left (h.relaxed_dvd m (N i)) (z i)
  have eq : (b.trait T).input.app t = T.input.app (b.run.app t) := b.eval_trait _ _
  exact ⟨y,funext fun i => congrArg₂ (· + ·) (congrFun eq i) (hy i)⟩

namespace Trickle

variable {T : Trait S} (d : Trickle b O) (h : VHeight (O.param T))

abbrev now (b : Branch R.toGround) (O : Layer S) (T : Trait S) :=
  O.param (b.trait T)

lemma away (T : Trait S) : ((now b O T).over (b.enter O.t)).Away (O.param T) d.go := by
  intro A x hx
  change IsUnit (drop (O.t.app (d.go.app x)))
  rw [d.t]
  exact (b.clear _ x).away hx

open Classical in
def steam : VHeight (now b O T) := fun C x =>
  if h' : b.Clear (O.t.app x.val) then
    VHeight.pull (d.away T) h C ⟨⟨x.val,h'⟩,x.2⟩
  else 0

lemma tip_ne (C : ValEnv R.k) (x : O.space C.R)
    (hx : (now b O T).val x ≠ 0) (hc) : (O.param T).val (d.tip x hc) ≠ 0 :=
  @Parameter.Away.ne _ _ (b.Reach O.t) _ _ _ _ _ d.go C ⟨x,hc⟩ (d.away T) hx

lemma steam_clear (C : ValEnv R.k) (x : O.space C.R)
    (hx) (hc : b.Clear (O.t.app x)) :
    d.steam h C ⟨x,hx⟩ = h C ⟨d.tip x hc,d.tip_ne _ _ hx hc⟩ :=
  dite_eq_left hc

lemma steam_enter :
    (d.steam h).over (b.enter O.t) = VHeight.pull (d.away T) h := by
  funext C x
  exact d.steam_clear h C x.val.val x.2 (b.clear _ _)

lemma steam_regular (hr : h.Regular) : (d.steam h).Regular := by
  have hu (C : ValEnv R.k) (x : O.space C.R) (hx) (un : IsUnit ((now b O T).val x)) :
      d.steam h C ⟨x,hx⟩ = 0 := by
    by_cases hc : b.Clear (O.t.app x)
    · rw [d.steam_clear h C x hx hc]
      exact hr.unit _ _ (d.away T ⟨_,hc⟩ un)
    · exact dite_eq_right hc
  refine ⟨?_, fun {C} => hu C⟩
  intro C D e x hx hy
  by_cases un : IsUnit ((now b O T).val x)
  · rw [hu _ _ _ un, hu]
    rw [← Parameter.map]
    exact un.map e.r.hom
  have hc : b.Clear (O.t.app x) := b.clear_local un
  rw [d.steam_clear h C x hx hc,
    d.steam_clear h D _ hy (by rw [O.t.naturality]; exact hc.map _)]
  exact hr.map e (d.map_tip ..) _ _

private lemma kept {N m} (hk : Layer.Keeps N m h)
    (C : ValEnv R.k) (x : O.space C.R) (z)
    (q : S.inputs C.R) (e : q = T.nudge N m (O.t.app x) z)
    (a ha hq hx hy) :
    h C ⟨x,hx⟩ = h C ⟨O.lift q a x ha hq,hy⟩ := by
  subst q
  exact hk C x z a ha hx hy

lemma steam_keeps [LiningAPI R] (v : O.Valid) {N m} (hk : Layer.Keeps N m h) :
    Layer.Keeps (T:=b.trait T) (b.prec N) m (d.steam h) := by
  intro C x z a ha hx hy
  let q := (b.trait T).nudge (b.prec N) m (O.t.app x) z
  have hq : Allowed (O.t.app x) q := (b.trait T).allowed_nudge _ _ _ _
  let y := O.lift q a x ha hq
  have eq : O.t.app y = O.t.app x := O.t_lift ..
  by_cases hc : b.Clear (O.t.app x)
  · have hc' : b.Clear (O.t.app y) := eq.symm ▸ hc
    obtain ⟨w,hw⟩ := hc.nudges T N m z
    rw [d.steam_clear h C x hx hc, d.steam_clear h C y hy hc']
    have act : O.lift q a (d.tip x hc) ha (d.allowed hq hc) = d.tip y hc' :=
      d.lift_tip v x hc q a ha hq
    refine (kept h hk C _ w q ?_ a ha (d.allowed hq hc) _
      (act.symm ▸ d.tip_ne (T:=T) C y hy hc')).trans (congrArg _ (Subtype.ext act))
    rw [d.t_tip]; exact hw
  · have hc' : ¬ b.Clear (O.t.app y) := eq.symm ▸ hc
    refine Eq.trans (dite_eq_right hc) ?_
    symm
    change d.steam h C ⟨y,hy⟩ = 0
    exact dite_eq_right hc'

end Trickle

end OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch
