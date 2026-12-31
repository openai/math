module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Arctic
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-!
# Transverse projection supply for trim; stability at shared retained points
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
open Shadow Recovery Sample ArithmeticIntersections Arith
open Set Filter _root_.Topology
open scoped Ac Classical

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]

/-- Approximate the range of a completed idempotent. A low-rank transverse test `t`
will be used to trim so that an intersection with a complement stays exactly zero. -/
def Haul (L : T.Level) : Prop :=
  ∀ (u : B.pool.Word) (f : Mor u.baseObj u.baseObj), f ∈ range L.liftArrow →
    IsIdempotentElem (B.put u f) →
    ∀ ε, 0 < ε → ∀ w, Disjoint u.rows w →
    ∃ v i t, u.rows ⊆ v ∧ Disjoint v w ∧
      i ∈ B.model.onWord v ∧ t ∈ B.model.onWord v ∧ L.score.Strict i ∧ L.score.rat t ∧
      L.score.rank ((1-i)*B.put u f) < ε ∧ L.score.rank ((1-B.put u f)*i) < ε ∧
      L.score.rank t < ε ∧
      ∀ z, (1-i)*z = 0 → t*z = 0 → B.put u f * z = 0 → z = 0

section
variable (F : T.Level) [F.CoreScores]

private theorem pair_gap (a b i j : B.model.R) (h : Commute b i) :
    F.score.rank ((1-a*b)*(i*j)) ≤ F.score.rank ((1-a)*i) + F.score.rank ((1-b)*j) := by
  rw [show 1-a*b = (1-a) + a*(1-b) by rw [mul_sub,mul_one,← add_sub_assoc,sub_add_cancel],
    add_mul,← mul_assoc, mul_assoc a,← mul_assoc (1-b),
    ((Commute.one_left _).sub_left h),mul_assoc i, ← mul_assoc a]
  exact (F.score.rank_add ..).trans (add_le_add (F.score.mul.rank_left ..)
    (F.score.mul.rank_right ..))

private theorem gap_hold {u a : B.model.R} (i) (e : u*a = 0) :
    F.score.rank (u*i) ≤ F.score.rank ((1-a)*i) :=
  calc
    _ = F.score.rank (u*((1-a)*i)) := by rw [← mul_assoc,mul_sub,mul_one,e,sub_zero]
    _ ≤ _ := F.score.mul.rank_right ..

private theorem save_rank [F.score.Sylvester] (a i i' : B.model.R)
    {u} {p : F.Pt} (hu : F.score.StrictAt p u)
    (hi : F.score.StrictAt p i) (hj : F.score.StrictAt p i')
    (e : F.score.tan p i = F.score.tan p i') :
    F.score.rank a ≤ F.score.rank ((1-i)*a) +
      (F.score.rank (u*i) + F.score.rank ((1-u)*i')) := by
  have hv := (F.score.strictAt_one p).sub hu
  have ht : F.score.tan p (1-i) +
      (F.score.tan p (u*i) + F.score.tan p ((1-u)*i')) = 1 := by
    rw [F.score.mul.tan hu hi,F.score.mul.tan hv hj,← e,← add_mul,

      ← F.score.tan_add hu hv,add_sub_cancel, F.score.tan_one,one_mul,
      ← F.score.tan_add ((F.score.strictAt_one p).sub hi) hi,sub_add_cancel,F.score.tan_one]
  have one : F.score.rank 1 ≤ F.score.rank (1-i) +
      (F.score.rank (u*i) + F.score.rank ((1-u)*i')) := by
    calc
      _ = _ := congrArg _ ht.symm
      _ ≤ _ := F.score.rank_add ..
      _ ≤ _ := add_le_add (F.score.rank_tan_le ((F.score.strictAt_one p).sub hi))
        ((F.score.rank_add ..).trans (add_le_add (F.score.rank_tan_le (hu.mul hi))
          (F.score.rank_tan_le (hv.mul hj))))
  have h := F.score.sylvester (1-i) 1 a
  rw [mul_one,one_mul] at h
  linarith

end

variable [MetricSpace B.model.R]
variable {K : Type} [Group K] [TopologicalSpace K] {ρ : K →ₜ* T.K}
variable {L : T.Level} [L.CoreScores] {ω : L.Sea K}

theorem Arctic.trim (h : L.Arctic ρ ω) (haul : L.Haul) : ω.Trim := by
  intro x a ha ia fix ε pos w dis
  obtain ⟨u,rfl⟩ := B.pool.exists_word x
  obtain ⟨_,rfl⟩ := L.put_of u (ω.supp ha)
  obtain ⟨v,i,t,_,d,mi,mt,hi,ht,l,_,s,joint⟩ :=
    haul u _ (h.fixed u ha fix) ia _ (half_pos pos) w dis
  exact ⟨_,_,_,d,sub_mem (one_mem _) mi,mt,L.score.rat_sub L.score.rat_one hi.rat,ht,
    (add_lt_add l ((L.score.mul.rank_left ..).trans_lt s)).trans_eq (add_halves ε),joint⟩

local notation "F" => (full (T:=T))

private theorem Arctic.approx (h : L.Arctic ρ ω) (haul : (F).Haul)
    {x a} (ha : a ∈ ω.ice x) (ia : IsIdempotentElem a)
    {ε} (pos : 0 < ε) {w} (dis : Disjoint x w) :
    ∃ v i, x ⊆ v ∧ Disjoint v w ∧ i ∈ ω.ice v ∧ (F).score.Strict i ∧
      (F).score.rank ((1-i)*a) < ε ∧ (F).score.rank ((1-a)*i) < ε := by
  obtain ⟨u,rfl⟩ := B.pool.exists_word x
  obtain ⟨_,rfl⟩ := L.put_of u (ω.supp ha)

  obtain ⟨_,_,_,s,d,mi,_,hi,_,l,r,_⟩ :=
    haul u _ ((h.ice u _).mp ha) ia _ pos _ dis
  exact ⟨_,_,s,d,h.cold hi.rat mi,hi,l,r⟩

variable [(full (T:=T)).CoreScores]
theorem Arctic.storm [(F).score.Sylvester] (h : L.Arctic ρ ω)
    (haul : L.Haul) (haulF : (F).Haul) (root : ω.Rooted) : L.Storm ρ ω := by
  refine ⟨h.trim haul,root,h.cold,h.turn,?_⟩
  intro g p fix x y dis a b ma mb ida idb na nb u hu e e'
  let s := (F).score
  let ε := s.rank (a*b) / 6
  have pos : 0 < ε := div_pos (s.rank_pos.mpr (ω.independent dis ma mb na nb)) (by norm_num)
  obtain ⟨v,i,xv,dv,mi,hi,l,r⟩ := h.approx haulF ma ida pos dis
  obtain ⟨w,j,_,dw,mj,hj,l',r'⟩ := h.approx haulF mb idb pos dis.symm
  let a' := ω.tr g a
  let k := ω.tr g i
  have mk : k ∈ ω.ice v := ω.tr_mem g mi
  have turn : k = s.tr (1,ρ g) i := h.turn g hi.rat
  have hk : s.Strict k := turn.symm ▸ hi.tr _
  have tan : s.tan p k = s.tan p i := by
    rw [turn,s.tan_tr p _ (hi.strictAt _),fix]
  have rk : s.rank ((1-a')*k) < ε := by
    have ma' := ω.mono xv ma
    have de (u v) : dist u v = s.rank (u-v) :=
      (ω.dist_eq _ _).trans (congrFun (L.put_rank_agree F) _)

    change s.rank ((1-a)*i) < ε at r
    rw [sub_mul,one_mul, ← de] at r ⊢
    dsimp only [a',k]
    rwa [← ω.tr_prod _ ma' mi,ω.tr_dist _ mi (mul_mem ma' mi)]
  apply lt_irrefl (s.rank (a*b))
  calc
    _ ≤ _ := (F).save_rank _ (i*j) (k*j) hu
      ((hi.mul hj).strictAt _) ((hk.mul hj).strictAt _)
      (by rw [s.mul.tan (hi.strictAt _) (hj.strictAt _),
        s.mul.tan (hk.strictAt _) (hj.strictAt _),tan])
    _ < (ε+ε) + ((ε+ε)+(ε+ε)) := add_lt_add
      (((F).pair_gap i j a b (B.model.commute (ω.supp mj) (ω.supp ma) dw)).trans_lt (add_lt_add l l'))
      (add_lt_add
        (((F).gap_hold _ e).trans_lt (((F).pair_gap a b i j
          (B.model.commute (ω.supp mb) (ω.supp mi) dv.symm)).trans_lt (add_lt_add r r')))
        (((F).gap_hold _ e').trans_lt (((F).pair_gap a' b k j
          (B.model.commute (ω.supp mb) (ω.supp mk) dv.symm)).trans_lt (add_lt_add rk r'))))
    _ = _ := by dsimp [ε]; ring

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
