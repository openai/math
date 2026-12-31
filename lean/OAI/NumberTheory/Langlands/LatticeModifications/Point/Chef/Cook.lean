module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Chef
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Brew.Porridge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Riff

/-!
# Brew on rigged till

The gate is a large rational multiple of good-key price, independent of
crop. Needed only as positive/zero gate.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Chef
open Wall AG Ordnance Filter

variable {V I : Type*} [Fintype V] [LinearOrder I] [OrderTop I] [Fintype I]
  {J : Type*} [LinearOrder J] [Fintype J]
  {R : Roster} {S : Shape R} {A : Ordnance S}
  {X Y : A.Rig} {w : Bean X.Fingers V I} {f : Flare I} {r : Riff X}
  (a : Chef w f J) (k : r.Keys Y) (n : ℕ) (L : V → X.Chord)

def toast := a.brew k.a.drop ((n:ℝ) • k.volume a.money)

def buds (v : V) : (Y.till a.money).Horizon := a.B • k.chord (L v)

lemma buds_chunk :
    a.k.chunk (a.buds k L) = k.chord (a.chunk L) := by
  rw [chunk,map_smul,blend,map_sum,Kettle.chunk,Kettle.blend,Finset.smul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_smul,buds,smul_comm _ a.B,← mul_smul,mul_comm _ a.B,mul_one_div]
  rfl

lemma horizon :
    (a.toast k n).horizon (a.buds k L) = k.chord (a.list L) := by
  change (∑ _j : J, a.k.chunk (a.buds k L)) = _
  rw [buds_chunk,Finset.sum_const,Finset.card_univ,list,map_smul,Nat.cast_smul_eq_nsmul]

def spared (L : V → X.Chord) : Drink I J → X.Chord :=
  courses (a.list L) (a.list L - a.chunk L)

lemma toast_spared (d) :
    (a.toast k n).spared (a.buds k L) d = k.chord (a.spared L d) := by
  cases d
  · exact a.horizon ..
  · rw [spared,courses,map_sub,Brew.spared,horizon]
    congr 1
    exact a.buds_chunk ..

variable {a k L n} {p : Album A} {U : r.Labels} {H : X.Chord}

lemma gate_eq (a : Chef w f J) (k : r.Keys Y) (n) (z) :
    (a.toast k n).gate z = n * (k.good z / a.money) := rfl

private lemma made
    (club : A.Klavier)
    (on : Riff.Keys.Play p k U w L H)
    (large : ∀ d, 2*a.m.credit d * a.B * r.boost ≤ n) :
    (a.toast k n).WellMade (a.buds k L) where
  valid := club.good Y a.pos a.cash_money
  etch := by
    have h := (on.etch a.pos a.cash_money).rescale (t := a.u)
      (a.cash_money.div a.cash) a.pos a.u_pos
    rwa [rate] at h
  paid := (on.earn a.pos a.cash_money).paid.smul (.nat n)
  localize z := mul_nonneg (Nat.cast_nonneg _) (div_nonneg (on.nonneg z) a.pos.le)
  large := by
    intro d z t fare
    rw [gate_eq] at *
    have eq : k.good z = k.full z :=
      (on.cut z).resolve_right (by intro h; simp [h] at fare)
    obtain ⟨b,x,y⟩ := t.far
    have u : a.u ≤ r.boost * k.good z := by
      rw [eq]
      exact ((le_mul_of_one_le_left a.u_pos.le ((a.toast k n).range d).1).trans y).trans
        (on.broad _ _ x)
    change 2*a.m.credit d ≤ _
    rw [← mul_div_assoc]
    refine (le_div_iff₀ a.pos).mpr ?_
    rw [money,← mul_assoc]
    have q := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (a.m.credit_pos d).le) a.sugar.le
    apply (mul_le_mul_of_nonneg_left u q).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (large d) (on.nonneg z)

structure Permit (a : Chef w f J) (r : Riff X) (t : ℝ)
    (L : V → X.Chord) (M : Drink I J → X.Chord) : Prop where
  thick : 0 < t
  cash : Till.Cash t
  slim : t * a.cap * a.B * r.boost ≤ 1
  dom : r.J - t • a.list L ∈ X.farm.special.gd.weak
  rem (d) : M d - a.spared L d ∈ X.farm.special.gd.weak

variable {M : Drink I J → X.Chord} {t : ℝ}

theorem Permit.funds (per : a.Permit r t L M) (club : A.Klavier)
    (on : Riff.Keys.Play p k U w L H)
    (large : ∀ d, 2*a.m.credit d * a.B * r.boost ≤ n) :
    (a.toast k n).Funds (a.buds k L) (fun d => k.chord (M d)) := by
  refine ⟨made club on large,fun d => ?_⟩
  rw [toast_spared,← map_sub]
  exact k.chord_weak (per.rem d)

theorem Permit.loss (per : a.Permit r t L M) (hr : r.Works p w L H)
    (on : Riff.Keys.Play p k U w L H) (hn : 0 < n)
    (cook : (a.toast k n).WellMade (a.buds k L)) :
    ∀ᶠ i : Y.Above in atTop,
      (a.toast k n).Loss (Y.till a.money) i (a.buds k L) (p.crop i.val)
        (r.waste p U / t^S.dim) := by
  let b := a.toast k n
  have dom : (Y.till a.money).Weak (k.chord r.J - t • b.horizon (a.buds k L)) := by
    rw [a.horizon,← map_smul,← map_sub]
    exact k.chord_weak per.dom
  filter_upwards [on.ration a.pos a.cash_money cook.top .zero
    (fun z => zero_le_one.trans (b.pays none z)) per.thick.le per.cash dom] with i h s hs
  refine (le_div_iff₀' (pow_pos per.thick _)).mpr (h s (fun j hj => ?_))
  obtain ⟨gate,b',x,y⟩ := hs j hj
  rw [gate_eq] at gate
  intro z
  have full : a.u ≤ r.boost * k.full z := y.trans (on.broad _ _ x)
  have g : k.good z = 0 := by
    have d : k.good z / a.money = 0 :=
      (mul_eq_zero.mp gate).resolve_left (Nat.cast_pos.mpr hn).ne'
    exact (div_eq_zero_iff.mp d).resolve_right a.pos.ne'
  have high := pos_of_mul_pos_right (a.u_pos.trans_le full) hr.boost.le
  refine ⟨g.trans_lt high,?_⟩
  rw [sub_zero]
  have money := a.pos
  have top : b.top z ≤ a.cap := b.capped none _
  apply le_of_mul_le_mul_right _ hr.boost
  calc
    _ ≤ t * a.cap * a.money * r.boost :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left top per.thick.le) money.le)
        hr.boost.le
    _ = t * a.cap * a.B * r.boost * a.u := by
      rw [show a.money = a.B*a.u from rfl,← mul_assoc,mul_right_comm]
    _ ≤ a.u := mul_le_of_le_one_left a.u_pos.le per.slim
    _ ≤ _ := full.trans_eq (mul_comm ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Chef
