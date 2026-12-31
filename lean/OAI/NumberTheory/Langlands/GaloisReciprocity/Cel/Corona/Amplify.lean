module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona.Kite

/-!
# Four-factor amplification
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


namespace Corona

variable {s : Corona L} {b : s.Feed} {F G : Score L}


private def fan (X : Score L) (t : ℝ) :=
  shift t ((4:ℝ) • X) + shift (-t) ((4:ℝ) • X) +
    shift (2*t) X + shift (-2*t) X

private lemma fan_kite (h : Wet b F) : Kite b (fan F) := by
  have h' := h.smul (by norm_num : (0:ℝ) ≤ 4)
  exact (((Kite.first h').add (.neg h')).add (.strand 2 (by norm_num) h)).add
    (.strand (-2) (by norm_num) h)

private lemma double (X Y : Score L) (t) :
    (X+shift t X) * (Y+shift (-t) Y) = X*Y + X*Y + shift t (X*Y) + shift (-t) (X*Y) := by
  rw [add_mul,mul_add,mul_add,shift_mul,shift_mul,mul_shift,shift_shift,
    add_neg_cancel,shift_zero]
  abel

private lemma expand (X Y Z W : Score L) (t : ℝ) :
    (6:ℝ) • (X*Y*(Z*W)) + fan (X*Y*(Z*W)) t =
    (X+shift t X) * (Y+shift (-t) Y) * ((Z+shift t Z) * (W+shift (-t) W)) := by
  rw [double,double, fan, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
  generalize X*Y = P; generalize Z*W = R
  simp only [add_mul,mul_add,shift_mul,mul_shift,shift_shift,add_neg_cancel,
    neg_add_cancel,shift_zero,two_mul,neg_mul,neg_add]
  module

private structure Roof (f : ℝ → ℝ) (c : ℝ) : Prop where
  pos : ∀ t, 0 ≤ f t
  bound : Ceiling f c

private lemma Roof.mul {f g} {a b} (h : Roof f a) (k : Roof g b) :
    Roof (fun t => f t * g t) (a*b) :=
  ⟨fun _ => mul_nonneg (h.pos _) (k.pos _), h.bound.mul k.bound h.pos k.pos⟩

private lemma up (h : Wet b F) {d : ℝ} (hd : d ≠ 0) :
    Roof (fun t => s.defect (F + shift (d*t) F)) (2*s.defect F) := by
  rw [two_mul]
  exact ⟨fun _ => (h.add (h.slide _)).nonneg,h.merge h hd⟩

private lemma down (h : Wet b F) {d : ℝ} (hd : d ≠ 0) :
    Roof (fun t => s.defect (F + shift (-(d*t)) F)) (2*s.defect F) := by
  simpa only [neg_mul] using up h (neg_ne_zero.mpr hd)

private def Bound (b : s.Feed) (c : ℝ) : Prop :=
  ∀ ⦃X Y Z W⦄, Wet b X → Wet b Y → Wet b Z → Wet b W →
    s.defect (X*Y*(Z*W)) ≤ c * (s.defect X * s.defect Y * s.defect Z * s.defect W)

private lemma base (b : s.Feed) : Bound b 8 := by
  intro X Y Z W h i j k
  refine ((h.mul i).two (j.mul k)).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul (h.two i) (j.two k) (j.mul k).nonneg
    ((h.mul i).nonneg.trans (h.two i))) (by norm_num)).trans_eq (by ring)

private lemma improve {c : ℝ} (hc : 0 ≤ c) (hb : Bound b c) :
    Bound b ((8/9)*c) := by
  intro X Y Z W h i j k
  have good := (h.mul i).mul (j.mul k)
  have hn : (0:ℝ) ≤ 6 := by norm_num
  have gain :
      s.defect ((6:ℝ) • (X*Y*(Z*W))) ≤
        2 * (c * (2*s.defect X * (2*s.defect Y) * (2*s.defect Z) * (2*s.defect W))) := by
    apply isolate (fan_kite good) (good.smul hn)
    intro d hd
    simp_rw [expand]
    have r := (((up h hd).mul (down i hd)).mul (up j hd)).mul (down k hd)
    exact (r.bound.mul_const_left hc).mono' fun _ =>
      hb (h.add (h.slide _)) (i.add (i.slide _)) (j.add (j.slide _)) (k.add (k.slide _))
  rw [s.defect_smul good.sunny hn] at gain
  linarith

theorem Wet.four {X Y Z W} (h : Wet b X) (i : Wet b Y) (j : Wet b Z) (k : Wet b W) :
    s.defect (X*Y*(Z*W)) = 0 := by
  have hb (n : ℕ) : Bound b ((8/9)^n * 8) := by
    induction n with
    | zero => simpa using base b
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact improve (by positivity) ih
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 8/9 by norm_num) (by norm_num)).mul_const 8).mul_const
    (s.defect X * s.defect Y * s.defect Z * s.defect W)
  rw [zero_mul,zero_mul] at ht
  exact le_antisymm (ge_of_tendsto ht (Eventually.of_forall fun n => hb n h i j k))
    ((h.mul i).mul (j.mul k)).nonneg

namespace Feed

def coat (b : s.Feed) : Score L :=
  let yy := b.u * b.u
  let z := b.u * yy
  yy * z * (z * z)

variable (b : s.Feed)

lemma coat_sunny : Sunny b.coat :=
  have y := b.sunny.mul b.sunny
  have z := b.sunny.mul y
  (y.mul z).mul (z.mul z)

lemma coat_ink : ink b.coat = 1 := by
  rw [← Complex.ofReal_inj, ← b.coat_sunny.mean_eq]
  simp [coat, mean_mul,b.sunny.mean_eq,b.ink_one]

theorem damp (hf : Sunny F) : s.price (F*b.coat) ≤ s.Q F := by
  refine le_trans (b := s.Q (F*b.coat)) ?_ ?_
  · let y := b.u * b.u
    let z := b.u * y
    have x : Wet b (F*y) := ⟨_,hf,rfl⟩
    have zz : Wet b z := ⟨_,b.sunny,rfl⟩
    have p := (x.mul zz).mul (zz.mul zz)
    have h := sub_eq_zero.mp (show s.fee _ - s.q _ = 0 from x.four zz zz zz)
    rw [show F*b.coat = F*y*z*(z*z) by simp only [coat,y,z,mul_assoc],
      s.Q_eq p.fine, ←h, Oxide.fee, ENNReal.ofReal_toReal p.fin]
  · simpa [b.coat_ink] using s.Q_contract F b.coat

end Feed
end Corona

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
