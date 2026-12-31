module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Advance

/-!
# Choosing wells: some cap, label and batch arithmetic
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open Wall

variable {R : Roster} {D : Setting R} {S : Shape R}

lemma note_nat {d : ℝ} (h : R.Note d) (n : ℕ) : R.Note (n*d) := by
  obtain ⟨q,rfl⟩ := h
  exact ⟨n*q, by push_cast; ring⟩

lemma note_small (R : Roster) {ε : ℝ} (h : 0 < ε) :
    ∃ d ∈ Set.Ioo 0 ε, R.Note d := by
  have hp : 1 < (R.p : ℝ) := by exact_mod_cast R.prime.out.one_lt
  have hp' := Real.log_pos hp
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (div_pos h hp')
  exact ⟨_, ⟨mul_pos hq hp',(lt_div_iff₀ hp').mp hq'⟩,q,rfl⟩

/-- One address on the avenue. -/
structure Key (v : Avenue D S) where
  spot : v.Spot
  label : Set D.D
  ok : v.Ok spot label

variable {v : Avenue D S}

namespace Key

variable (k : Key v)

def basin (d : ℝ) := v.well k.spot k.label d

lemma valid (hv : v.Valid) {d} (hd : R.Note d) (hd' : 0 < d) : (k.basin d).Valid :=
  Avenue.valid_well hv k.ok hd hd'

lemma valid' (hv : v.Valid) {r d} (hd : Arcade.Allows (R := R) r d) :
    (k.basin d).Valid := k.valid hv hd.1 hd.2.1

section
variable {F : FieldOver R.toGround} {c : Scene S F} {x : c.Strings} {a : D.D}

def Hit (x : c.Strings) (a : D.D) (t : ℝ) : Prop :=
  (k.basin t).Hit x a t

lemma height_lower (hv : v.Valid) {r d} (hd : Arcade.Allows (R := R) r d)
    {t} (ht : k.Hit x a t) (htd : t ≤ d) :
    t ≤ (k.basin d).height x a :=
  (k.valid' hv hd).le_height htd ht

lemma hit_mono (hv : v.Valid) {s t} (hst : s ≤ t) :
    k.Hit x a t → k.Hit x a s := by
  obtain ⟨d,hd,hd'⟩ := note_small R one_pos
  exact (k.valid hv hd' hd.1).hit_mono hst

lemma full (hv : v.Valid) {r d} (hd : Arcade.Allows (R := R) r d)
    (h : k.Hit x a d) : (k.basin d).height x a = d :=
  ((k.valid' hv hd).height_le x a).antisymm (k.height_lower hv hd h le_rfl)

/-- Reading the gain between two caps. -/
lemma diff (hv : v.Valid) {r s t} (hs : Arcade.Allows (R := R) r s)
    (ht : Arcade.Allows (R := R) r t) (hst : s ≤ t)
    (x : c.Strings) (a : D.D) :
    let δ := (k.basin t).height x a - (k.basin s).height x a
    0 ≤ δ ∧ δ ≤ t-s ∧ (0 < δ → k.Hit x a s) := by
  dsimp only
  have ps := k.valid' hv hs
  have pt := k.valid' hv ht
  rw [sub_nonneg]
  refine ⟨?_,?_⟩
  · by_contra! lt
    obtain ⟨u, hu,hu'⟩ := exists_between lt
    have us : u ≤ s := hu'.le.trans (ps.height_le x a)
    exact hu.not_ge <| k.height_lower hv ht
      (ps.hit ((pt.height_nonneg x a).trans hu.le) hu') (us.trans hst)
  · by_cases e : k.Hit x a s
    · rw [k.full hv hs e]
      exact ⟨sub_le_sub (pt.height_le x a) le_rfl,fun _ => e⟩
    suffices h : (k.basin t).height x a ≤ (k.basin s).height x a from
      ⟨(sub_nonpos.mpr h).trans (sub_nonneg.mpr hst), fun he => (h.not_gt (sub_pos.mp he)).elim⟩
    have h : (k.basin t).height x a ≤ s :=
      le_of_not_gt fun lt => e (pt.hit hs.2.1.le lt)
    by_contra! lt
    obtain ⟨u,hu,hu'⟩ := exists_between lt
    exact hu.not_ge <| k.height_lower hv hs
      (pt.hit ((ps.height_nonneg x a).trans hu.le) hu') (hu'.le.trans h)
end

section
variable {Z : Type*} {g : Arcade D S Z} {r κ B : ℝ}

def volume (g : Arcade D S Z) :=
  g.μ k.label / g.vol (v.depot k.spot).stab

lemma earned (p : g.Prize v r κ B)
    {y d a} (hy : 0 < y) (hd : Arcade.Allows (R := R) r d)
    (ha : a ∈ Set.Icc 0 (κ*y)) :
    g.earns y (a • g.well (k.basin d))
      (g.scale / S.dim.factorial / v.w.jacobian * k.volume g * d *
        a^(S.dim+1) / (S.dim+1:ℝ)) := by
  let b : v.Batch Unit := ⟨fun _ => k.spot, fun _ => k.label⟩
  have hb : b.Valid := ⟨fun _ => k.ok, fun _ _ ne => (ne (Subsingleton.elim ..)).elim⟩
  have e := p.pack hb hy (d := fun _ => d) (a := fun _ => a) (fun _ => ⟨hd,ha⟩)
  simp only [Avenue.Batch.blend, Arcade.dividend, Fintype.sum_unique, Basin.energy] at e
  convert e using 1
  · rfl
  change _ = g.scale * (k.volume g * d * a^(S.dim+1) /
    ((S.dim+1).factorial : ℝ) / v.w.jacobian)
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one, div_mul_eq_div_div_swap]
  ring

end
end Key

/-- Keys for a label fan. -/
structure Pad (v : Avenue D S) where
  I : Type
  [fin : Fintype I]
  root : I → Key v
  inner : I → Key v
  outer : I → Key v

attribute [instance] Pad.fin

namespace Pad
variable (p : Pad v)

def batch : v.Batch p.I := ⟨fun i => (p.root i).spot, fun i => (p.root i).label⟩

variable {Z : Type*} (g : Arcade D S Z)

def all (d a : ℝ) :=
  p.batch.all g.well d a

lemma all_apply (d a : ℝ) (z : Z) :
    p.all g d a z = ∑ i, a * g.well ((p.root i).basin d) z :=
  p.batch.all_apply ..

def changeOne (d d' a : ℝ) (i : p.I) : Z → ℝ :=
  a • (g.well ((p.root i).basin d') - g.well ((p.root i).basin d))

lemma changeOne_apply (d d' a : ℝ) (i : p.I) (z : Z) :
    p.changeOne g d d' a i z = a * (g.well ((p.root i).basin d') z -
      g.well ((p.root i).basin d) z) := rfl

lemma changeOne_symm (d d' a : ℝ) (i : p.I) :
    p.changeOne g d d' a i = - p.changeOne g d' d a i := by
  simp only [changeOne, ← smul_neg, neg_sub]

lemma sum_changeOne (d d' a : ℝ) :
    ∑ i, p.changeOne g d d' a i = p.all g d' a - p.all g d a := by
  ext z
  simp only [Finset.sum_apply, changeOne_apply, Pi.sub_apply, all_apply, mul_sub,
    Finset.sum_sub_distrib]

def adjust (d d' a : ℝ) (i : p.I) : Z → ℝ :=
  p.all g d a + p.changeOne g d d' a i

lemma adjust_eq [DecidableEq p.I] (d d' a : ℝ) (i : p.I) :
    p.adjust g d d' a i = p.batch.blend g.well (fun j => if i = j then d' else d)
      (fun _ => a) := by
  rw [adjust, all, Avenue.Batch.all, Avenue.Batch.blend,Avenue.Batch.blend]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => a • g.well (p.batch.basin j (if i = j then d' else d)))
      (Finset.mem_univ i), ite_eq_left rfl,add_right_comm]
  congr 1
  · rw [changeOne, ← smul_add]
    rw [show (p.root i).basin = p.batch.basin i from rfl,add_sub_cancel]
  · exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.mem_erase.mp hj).1.symm]

variable {p g} {r d d' a x κ B : ℝ}

private lemma within [DecidableEq p.I] (i : p.I)
    (hd : Arcade.Allows (R := R) r d) (hd' : Arcade.Allows (R := R) r d')
    (ha : a ∈ Set.Icc 0 κ) :
    Arcade.Within R r κ (fun j => if i = j then d' else d) (fun _ => a) := by
  intro j
  exact ⟨by dsimp only; split <;> assumption,ha⟩

lemma all_offers (pr : g.Prize v r κ B)
    (hp : p.batch.Valid) (hx : 0 < x)
    (hd : Arcade.Allows (R := R) r d)
    (ha : a ∈ Set.Icc 0 (κ*x)) :
    g.Offers x (p.all g d a) :=
  ⟨_,pr.pack hp hx (d := fun _ => d) (a := fun _ => a) (fun _ => ⟨hd,ha⟩)⟩

lemma adjust_offers (pr : g.Prize v r κ B)
    (hp : p.batch.Valid) (i : p.I) (hx : 0 < x)
    (hd : Arcade.Allows (R := R) r d) (hd' : Arcade.Allows (R := R) r d')
    (ha : a ∈ Set.Icc 0 (κ*x)) :
    g.Offers x (p.adjust g d d' a i) := by
  classical
  rw [p.adjust_eq g]
  exact ⟨_,pr.pack hp hx (within i hd hd' ha)⟩

lemma voucher_offers {ε k t : ℝ} {f : Z → ℝ}
    (vo : g.Voucher v r B ε x f t k)
    (hp : p.batch.Valid) (i : p.I)
    (hd : Arcade.Allows (R := R) r d) (hd' : Arcade.Allows (R := R) r d')
    (ha : a ∈ Set.Icc 0 k) :
    g.Offers x (f + p.all g d a + p.changeOne g d d' a i) := by
  classical
  rw [add_assoc, ← adjust, adjust_eq]
  exact vo.blend hp (within i hd hd' ha)

lemma range_blend (caps : p.I → ℝ) (ha : 0 ≤ a) (z : Z)
    (hw : ∀ i, g.well ((p.root i).basin (caps i)) z ∈ Set.Icc 0 d) :
    p.batch.blend g.well caps (fun _ => a) z ∈ Set.Icc 0 (Fintype.card p.I * a * d) := by
  rw [p.batch.blend_apply]
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg ha (hw i).1
  · have hi (i : p.I) : a * g.well (p.batch.basin i (caps i)) z ≤ a * d :=
      mul_le_mul_of_nonneg_left (hw i).2 ha
    convert Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i) using 1
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_assoc]

end Pad
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
