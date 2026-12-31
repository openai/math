module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tile.Geometry
import Mathlib.Data.Int.Interval

/-!
# Capturing the small shear by redundancy

Digit-wrap errors in the redundant expansion have low entropy
under uniform input: an individual kick can only wrap near an
endpoint of a wide auxiliary digit.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tile

open Finset Real

variable {Ω : Type}

private lemma coding (p : FinLaw Ω) (s : Finset Ω) (h : p.support ⊆ s)
    (c : Ω → ℝ) :
    p.shannon ≤ p.expect c + (∑ x ∈ s, exp (-c x)) - 1 := by
  rw [FinLaw.shannon,p.expect_of_subset h,p.expect_of_subset h,← p.sum_one_of_subset h,
    ← sum_add_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro x _
  rcases (p.nonneg x).eq_or_lt with hx | hx
  · simpa [← hx] using (exp_pos (-c x)).le
  have e := add_one_le_exp (-c x - log (p x))
  rw [exp_sub, exp_log hx, le_div_iff₀ hx] at e
  unfold FinLaw.info
  linarith

variable {b : ℕ} [NeZero b]

def wrap (t : ZMod b) (d : ℤ) : ℤ := ((t.val:ℤ) + d) / b

lemma wrap_spec (t : ZMod b) (d : ℤ) :
    (t.val:ℝ) + d = ((t + d).val:ℝ) + b * (wrap t d : ℝ) := by
  have h : ((t + d).val:ℤ) = ((t.val:ℤ) + d) % b := by
    simpa using ZMod.val_intCast (n := b) ((t.val:ℤ) + d)

  have h' : ((t + d).val:ℤ) + b * wrap t d = (t.val:ℤ) + d := by
    rw [h, wrap, Int.emod_add_mul_ediv]
  exact_mod_cast h'.symm

@[simp] lemma wrap_zero (t : ZMod b) : wrap t 0 = 0 := by
  rw [wrap, add_zero]
  exact Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast ZMod.val_lt t)

lemma wrap_mono (t : ZMod b) : Monotone (wrap t) := fun _ _ h =>
  Int.ediv_le_ediv (by exact_mod_cast Nat.pos_of_neZero b) (by linarith)

lemma wrap_box (t : ZMod b) (B : ℕ) {d : ℤ} (h : |d| ≤ B) :
    wrap t d ∈ Icc (-(B:ℤ)) B := by
  obtain ⟨hl,hr⟩ := abs_le.mp h
  have hb : (1:ℤ) ≤ b := by exact_mod_cast Nat.pos_of_neZero b
  have ht : (t.val:ℤ) < b := by exact_mod_cast ZMod.val_lt t
  have hB : (B:ℤ)*1 ≤ B*(b:ℤ) := by gcongr
  rw [wrap, mem_Icc]
  constructor
  · rw [Int.le_ediv_iff_mul_le (by omega)]
    linarith
  · rw [← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul (by omega)]
    linarith


theorem wrap_entropy (p : FinLaw Ω) (t : Ω → ZMod b)
    (ht : ∀ z : ZMod b, p.expect (fun x => ((t x + z).val:ℝ)) =
      p.expect (fun x => ((t x).val:ℝ)))
    (B : ℕ) (d : Ω → ℤ) (hd : ∀ x, |d x| ≤ B) :
    p.entropy (fun x => wrap (t x) (d x)) ≤ (4 * (B:ℝ) + 1) / √b := by
  have hb : (0:ℝ) < b := by exact_mod_cast Nat.pos_of_neZero b
  have hb' := sqrt_pos.mpr hb
  have mean (z : ℤ) : p.expect (fun x => (wrap (t x) z : ℝ)) = z / (b:ℝ) := by
    have he := p.expect_congr fun x _ => wrap_spec (t x) z
    rw [p.expect_add,p.expect_const,p.expect_add,p.expect_const_mul,ht] at he
    exact (eq_div_iff hb.ne').mpr (by linarith)
  let c (j : ℤ) : ℝ := if j = 0 then 0 else √b
  let W x := wrap (t x) (d x)
  have hc : (p.map W).expect c ≤ (2*(B:ℝ)) / √b := calc
    _ = p.expect (fun x => c (W x)) := p.expect_map W c

    _ ≤ p.expect (fun x => √b * ((wrap (t x) B:ℝ) - wrap (t x) (-(B:ℤ)))) := by
        apply p.expect_mono
        intro x _
        have hm := wrap_mono (t x)
        obtain ⟨hl,hr⟩ := abs_le.mp (hd x)
        have hl' := hm hl
        have hr' := hm hr
        unfold c W
        split
        · exact mul_nonneg hb'.le (sub_nonneg.mpr (by exact_mod_cast hl'.trans hr'))
        · apply le_mul_of_one_le_right hb'.le
          have hu := hm (show (0:ℤ) ≤ B by omega)
          have hv := hm (show -(B:ℤ) ≤ 0 by omega)
          rw [wrap_zero] at hu hv
          exact_mod_cast (show 1 ≤ wrap (t x) B - wrap (t x) (-(B:ℤ)) by omega)
    _ = _ := by
        rw [p.expect_const_mul,p.expect_sub,mean,mean]
        push_cast
        field_simp
        rw [sq_sqrt hb.le]
        ring
  let s := Icc (-(B:ℤ)) B
  have hs : (p.map W).support ⊆ s := by
    intro j hj
    obtain ⟨x,-,rfl⟩ := (p.mem_support_map ..).mp hj
    exact wrap_box _ _ (hd x)
  apply (coding (p.map W) s hs c).trans
  have h : ∑ j ∈ s, exp (-c j) ≤
      ∑ j ∈ s, ((if j = 0 then (1:ℝ) else 0) + 1 / √b) := by
    apply sum_le_sum
    intro j _
    unfold c
    split
    · simp
    rw [zero_add, exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hb' (by linarith [add_one_le_exp (√b)])

  have h0 : (0:ℤ) ∈ s := mem_Icc.mpr (by omega)
  have cs : (#s:ℝ) = 2*(B:ℝ)+1 := by
    exact_mod_cast (show #s = 2*B+1 by unfold s; rw [Int.card_Icc]; omega)
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left h0,sum_const,nsmul_eq_mul,cs] at h
  simp only [div_eq_mul_inv] at hc h ⊢
  linarith only [hc,h]


variable {r n : ℕ} {p : Axis r → Prop}

def decode (u : Panel r n b) : Dir r := fun i => (stripe u i).wide

def Shear.wraps (s : Shear b p) (u : Panel r n b) (i : Axis r) (k : Fin n) :=
  wrap (u k i).2 (s.kick u k i)

lemma decode_move (s : Shear b p) (u : Panel r n b) (i) :
    decode u i + readout (fun k => (s.kick u k i : ℝ)) =
      decode (s.move u) i + readout (fun k => (b:ℝ) * s.wraps u i k) := by
  unfold decode Stripe.wide
  rw [← readout_add, ← readout_add]
  congr 1
  funext k
  unfold Stripe.digit stripe Shear.move Shear.wraps
  rw [Prod.fst_add,Prod.snd_add,add_zero]
  linarith [wrap_spec (u k i).2 (s.kick u k i)]

namespace Frame

variable [HAPI] (F : Frame r n b)

lemma wraps_entropy (s : Shear b p) (i) :
    (FinLaw.unif (Panel r n b)).entropy (fun u => s.wraps u i) ≤ F.R.cost 2 := by
  let B := (r+1)*5
  apply (HAPI.pi _ (fun k u => s.wraps u i k)).trans
  have one (k) : (FinLaw.unif (Panel r n b)).entropy (fun u => s.wraps u i k)
      ≤ (4*(B:ℝ)+1) / √b := by
    apply wrap_entropy

    · intro z
      let e := Equiv.addRight (fun _ _ => (0,z) : Panel r n b)
      simpa only [FinLaw.map_unif_equiv] using!
        ((FinLaw.unif _).expect_map e (fun v => ((v k i).2.val : ℝ))).symm
    · intro u
      simpa [B] using s.kick_bound u k i
  apply (sum_le_sum (fun k _ => one k)).trans
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  calc _ = (4*(B:ℝ)+1) * ((n:ℝ) / √b) := by ring
       _ ≤ ((r:ℝ)+16)^2 * F.R.J := by
          apply mul_le_mul _ F.length_le (by positivity) (by positivity)
          unfold B; push_cast
          nlinarith [Nat.cast_nonneg (α := ℝ) r]
       _ = _ := rfl


lemma close_move (s : Shear b p) (i) : Close F.R (FinLaw.unif (Panel r n b)) (Digit.N n) 3
    (fun u => decode (s.perm u) i)
    (fun u => decode u i + s.mat i ⬝ᵥ decode u) := by
  let mid (u : Panel r n b) := decode u i + readout (fun k => (s.kick u k i : ℝ))
  apply Close.trans (Y := mid) (i := 2) (j := 1)
  · apply Close.cheap (F.wraps_entropy s i)
    intro x y hxy
    change decode (s.move x) i - mid x = decode (s.move y) i - mid y
    unfold mid
    rw [decode_move,decode_move,hxy]
    ring
  · apply Close.bound
    intro x
    unfold mid
    rw [add_sub_add_left_eq_sub]
    apply (s.readout_kick x i).trans
    linarith [F.R.base,F.R.size_cost 1,F.R.cost_J 0,F.R.cost_step 0,
      Nat.cast_nonneg (α := ℝ) r]

def panel : Ext r n b ≃ Panel r n b :=
  (F.recode.prodCongr (Equiv.refl _)).trans fill

lemma close_decode (i) : Close F.R (FinLaw.unif (Ext r n b)) (Digit.N n) 11
    (fun x => decode (F.panel x) i) (fun x => F.coord x.1 i) := by
  apply Close.trans (i := 2) _ (F.close_recode (FinLaw.unif _) Prod.fst i)
  have hd (x) : |decode (F.panel x) i| ≤ F.R.size 0 := by
    rw [decode, abs_of_nonneg (Stripe.wide_nonneg _)]
    apply (Stripe.wide_le _).trans
    rw [Rate.size,F.R.cost_zero]

    have hb : (0:ℝ) < b := by exact_mod_cast Nat.pos_of_neZero b
    exact (exp_log hb).symm.le.trans (exp_le_exp.mpr F.log_le)
  apply (close_digit_floor F.R (FinLaw.unif _) n hd).symm.also
  intro x
  have : Digit.floor n (decode (F.panel x) i) = F.recode x.1 i :=
    fill_floor (F.recode x.1, x.2) i
  rw [this]
  rfl


def digits (s : Shear b p) (x : Ext r n b) :=
  project p (s.perm (F.panel x))

variable [DecidablePred p]

def predict (s : Shear b p) (x : Ext r n b) : Dir r :=
  fun i => if p i then decode (s.perm (F.panel x)) i else 0

omit [HAPI] in
lemma predict_congr (s : Shear b p) {x y}
    (h : F.digits s x = F.digits s y) : F.predict s x = F.predict s y := by
  funext i
  unfold predict
  split
  · rename_i hi
    exact congrArg Stripe.wide (funext (fun k => congrFun (congrFun h k) ⟨i,hi⟩))
  · rfl

lemma close_land (s : Shear b p) (i) :
    Close F.R (FinLaw.unif (Ext r n b)) (Digit.N n) 30
      (fun x => s.land (F.coord x.1) i) (fun x => F.predict s x i) := by
  by_cases hi : p i
  · simp only [Shear.land,predict,ite_eq_left hi]
    have hb : (1:ℝ) ≤ b := by exact_mod_cast Nat.pos_of_neZero b
    have hm j : |s.mat i j| ≤ F.R.size 0 :=
      (le_mul_of_one_le_right (abs_nonneg _) hb).trans ((s.bound i j).trans (F.R.size_one _))
    have hd := Close.dot (axis_card r) hm
      (X := fun x => decode (F.panel x)) (Y := fun x => F.coord x.1) F.close_decode
    exact (((F.close_move s i).pull (FinLaw.map_unif_equiv F.panel)).trans
      ((F.close_decode i).add hd)).symm.up (by decide)
  · simp only [Shear.land,predict,ite_eq_right hi]
    exact (Close.refl ..).up (by decide)
end Frame
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tile
