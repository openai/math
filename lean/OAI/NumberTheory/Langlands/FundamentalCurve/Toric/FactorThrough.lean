module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Screen
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Auxiliary
public import OAI.NumberTheory.Langlands.GField
import OAI.NumberTheory.Langlands.LFieldCountable
import OAI.NumberTheory.Langlands.AbelSbBasic
import Mathlib.Tactic.Linarith

/-!
# Selecting one point in an alignment

We isolate one packet of positive mass, for Lemmas
`fc:component:extract:{align,large}`. We will have two cuts in different
variables, aligned with each other. One is killed by a polynomial factorable
as a product of linear powers. This file treats the latter cut on its own.
We show that, if it is nonzero, it has a nonzero shortening already in a
packet for a single linear factor. Alignment passes across this shortening.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open OC Filter AddMonoidAlgebra
open scoped Ac

variable {s : Scale} {R : Type} [CommRing R]

lemma code_id (a : ℝ) : Codes (seg s a) (seg s a) (Mat.id _)
    (fun _ => (1 : R[PairN])) := by
  refine .of_forall fun i => ⟨Homog.one.fits (Nat.sub_zero _), ?_⟩
  rw [cutM_one, Mat.id_apply]

namespace Screen

variable {C : Ac} [Abel C] (P : Screen s R C) {a t : ℝ}
  {U : Sb (P.obj (bin s a))}

/-- A generic shortening, specified only as multiplier. -/
def Shift (b : ℝ) (f : Mor (P.obj (bin s a)) (P.obj (bin s b))) : Prop :=
  ∃ A g, P.ok A ∧ Codes (seg s a) (seg s b) A g ∧
    P.mp (bin s a) (bin s b) A = f


private lemma cut_point_aux (ht : 0 ≤ t) {l : List (Option R)} {b : ℝ}
    {A : Mat (line s a) (line s b) R} {g}
    (ho : P.ok A) (hA : Codes (seg s a) (seg s b) A g)
    (hn : (P.mp (bin s a) (bin s b) A).push U ≠ ⊥)
    (hs : (P.lab _).Sees U (seg s a) (fun i => assemble l 1 ^ wid s i t * g i)) :
    ∃ p ∈ l, ∃ d : ℝ, b - l.length * t ≤ d ∧ ∃ f, P.Shift d f ∧
      f.push U ≠ ⊥ ∧ f.push U ≤ P.jet d (coords p) t := by
  induction l generalizing b g with
  | nil =>
    have hk := ((P.test (bin s a) (bin s b) ho).test hA (U := U)).mpr
      (by simpa [assemble_nil] using hs)
    exact (hn (bot_unique ((Mor.push_mono _ hk).trans (by simp)))).elim
  | cons p l ih =>
    by_cases hz : (P.mp (bin s a) (bin s b) A).push U ≤ P.jet b (coords p) t
    · refine ⟨p, List.mem_cons_self, b, sub_le_self _ (by positivity),
        _, ⟨A, g, ho, hA, rfl⟩, hn, hz⟩
    have hk := P.okLin b (b - t) (coords p) t
    have hh := ih (P.admission.seq ho hk) (hA.seq (lin_code (coords p) ht rfl))
    obtain ⟨q, hq, d, hd, hf⟩ := hh (by
      rw [P.seq (bin s a) (bin s b) (bin s (b - t)) ho hk, Mor.seq_push]
      intro he
      apply hz
      rw [← P.ker_chop (coords p) ht rfl, ← Mor.pull_bot, ← Mor.push_le_iff]
      exact he.le) (hs.dvd (.of_forall fun i => by
        rw [assemble_cons, mul_pow, mul_comm (lin _ ^ _), mul_assoc]
        exact dvd_refl _))
    exact ⟨q, List.mem_cons_of_mem _ hq, d, by
      rw [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith, hf⟩

lemma cut_point (hn : U ≠ ⊥) (ht : 0 ≤ t) {l : List (Option R)} {c : R} (hc : IsUnit c)
    (hs : (P.lab _).Sees U (seg s a) (fun i => assemble l c ^ wid s i t)) :
    ∃ p ∈ l, ∃ d : ℝ, a - l.length * t ≤ d ∧ ∃ f, P.Shift d f ∧
      f.push U ≠ ⊥ ∧ f.push U ≤ P.jet d (coords p) t := by
  apply P.cut_point_aux ht (P.ok_id _) (code_id _)
  · simpa [P.id]
  · refine hs.dvd (.of_forall fun i => ?_)
    rw [mul_one, assemble, assemble, map_one]
    exact pow_dvd_pow_of_dvd (mul_dvd_mul dvd_rfl (hc.map _).dvd) _


lemma thin (hn : U ≠ ⊥) {p : Option R} {u : ℝ} (hu : 0 ≤ u)
    (hj : U ≤ P.jet a (coords p) u) (ht : 0 < t) :
    ∃ d : ℝ, a - u ≤ d ∧ ∃ f, P.Shift d f ∧
      f.push U ≠ ⊥ ∧ f.push U ≤ P.jet d (coords p) t := by
  obtain ⟨n, hm⟩ := exists_nat_gt (u / t)
  have hp : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hm
  let r := u / n
  have hr : 0 ≤ r := by unfold r; positivity
  have le : r ≤ t := (div_le_iff₀ hp).mpr ((div_lt_iff₀ ht).mp hm |>.le.trans
    (le_of_eq (mul_comm ..)))
  have e : (n:ℝ) * r = u := mul_div_cancel₀ _ hp.ne'
  obtain ⟨p', hp', d, hd, f, hf, he, hj'⟩ := P.cut_point (l := List.replicate n p)
    hn hr isUnit_one (by
      refine ((P.jet_test ..).mp hj).dvd ?_
      filter_upwards [wid_mul_nat s hr n] with i hi
      rw [bar, assemble, ← lin, ← e, hi, pow_mul]
      simp)
  obtain rfl := (List.mem_replicate.mp hp').2
  exact ⟨d, by simpa [e] using hd, f, hf, he, hj'.trans (P.mono_jet _ _ le)⟩


end Screen

/-!
## Application: the unit steps of Siegel shortening
-/

def integerForm (R : Type) [CommRing R] : ℤ[PairN] →+* R[PairN] :=
  mapRingHom _ (Int.castRingHom R)

lemma integerForm_map {S : Type} [CommRing S] (σ : R →+* S) (F : ℤ[PairN]) :
    mapRingHom _ σ (integerForm R F) = integerForm S F := by
  ext
  simp [integerForm]

lemma map_form_inj {S : Type} [CommRing S] {σ : R →+* S} (h : Function.Injective σ) :
    Function.Injective (mapRingHom PairN σ) := by
  intro _ _ e
  ext
  exact h (by rw [← coeff_mapRingHom, e, coeff_mapRingHom])

lemma integerForm_ne [CharZero R] {F : ℤ[PairN]} (h : F ≠ 0) :
    integerForm R F ≠ 0 :=
  fun he => h (map_form_inj (σ := Int.castRingHom R) (Int.cast_injective) (he.trans (map_zero _).symm))


private lemma represent (x : AlgClosure ℚ) :
    ∀ᶠ K : GField in atTop, ∃ y : K, K.emb y = x := by
  obtain ⟨F, t, rfl⟩ := GField.exists_emb x
  filter_upwards [eventually_ge_atTop F] with K h
  exact ⟨_, LField.emb_incl h t⟩

private lemma represent_list (l : List (Option (AlgClosure ℚ))) :
    ∀ᶠ K : GField in atTop, ∃ l', List.map (Option.map K.emb) l' = l := by
  induction l with
  | nil => exact .of_forall fun _ => ⟨[], rfl⟩
  | cons p l ih =>
    cases p with
    | none =>
      filter_upwards [ih] with K hk
      obtain ⟨l', rfl⟩ := hk
      exact ⟨none :: l', rfl⟩
    | some x =>
      filter_upwards [ih, represent x] with K hk hx
      obtain ⟨l', rfl⟩ := hk
      obtain ⟨y, rfl⟩ := hx
      exact ⟨some y :: l', rfl⟩

variable {F : ℤ[PairN]} {h : ℕ}

lemma Auxiliary.factor (hF : Auxiliary h F) :
    ∃ (K : GField) (l : List (Option K)) (c : K),
      integerForm K F = assemble l c ∧ l.length = h ∧ IsUnit c := by
  have hg : Homog wt h (integerForm (AlgClosure ℚ) F) := hF.homog.map _
  obtain ⟨l, c, hl, e⟩ := hg.factor
  obtain ⟨K, ⟨c, rfl⟩, l, rfl⟩ := ((represent c).and (represent_list l)).exists
  have ek : integerForm K F = assemble l c := by
    apply map_form_inj K.emb.injective
    rw [integerForm_map, e, assemble_map]
  refine ⟨K, l, c, ek, by simpa using hl, isUnit_iff_ne_zero.mpr ?_⟩
  intro hz
  exact integerForm_ne (R := K) hF.ne (by simp [ek, hz, assemble])

def hopForm (R : Type) [CommRing R] (s : Scale) (F : ℤ[PairN]) (h j : ℕ) (i : s.ι) :=
  integerForm R F ^ wid s i ((j : ℝ) / h)

def hopM (s : Scale) (F : ℤ[PairN]) (h j : ℕ) (a b : ℝ) : Mat (line s a) (line s b) R :=
  slideM s a b (hopForm R s F h j)

variable {a b c : ℝ} {j : ℕ}

lemma hop_map {S : Type} [CommRing S] (σ : R →+* S) :
    Mat.map (hopM s F h j a b) σ = hopM s F h j a b := by
  funext i
  change (cutM _ _ (_ ^ _)).map _ = cutM _ _ (_ ^ _)
  rw [← cutM_map, map_pow, integerForm_map]

namespace Auxiliary

variable (hF : Auxiliary h F)
include hF

lemma hop_homog (j : ℕ) :
    ∀ᶠ i in s.U, Homog wt (wid s i j) (hopForm R s F h j i) := by
  filter_upwards [wid_mul_nat s (show 0 ≤ (j : ℝ) / h by positivity) h] with i hi
  rw [mul_div_cancel₀ _ (by exact_mod_cast hF.pos.ne')] at hi
  rw [hi, Nat.mul_comm]
  exact (hF.homog.map _).pow _

lemma hop_code (hb : a - j = b) :
    Codes (seg s a) (seg s b) (hopM s F h j a b) (hopForm R s F h j) :=
  slide_code (Nat.cast_nonneg _) hb (hF.hop_homog _)


lemma hop_seq {k : ℕ} (hb : a - j = b) (hc : b - k = c) :
    ∀ᶠ i in s.U, Mat.seq (hopM (R := R) s F h j a b) (hopM s F h k b c) i =
      hopM s F h (j + k) a c i := by
  refine ((hF.hop_code hb).seq (hF.hop_code hc)).unique
    (hF.hop_code (by rw [Nat.cast_add, ← sub_sub, hb, hc])) ?_
  filter_upwards [wid_add s (show 0 ≤ (j : ℝ) / h by positivity)
    (show 0 ≤ (k : ℝ) / h by positivity)] with i hi
  rw [hopForm, hopForm, hopForm, Nat.cast_add, add_div, hi, pow_add, mul_comm]

omit hF in
lemma hop_zero : hopM (R := R) s F h 0 a a = Mat.id _ := by
  funext i
  simp only [hopM, slideM, hopForm, Nat.cast_zero, zero_div, wid_zero, pow_zero]
  rw [short, cutM_one, Mat.id_apply]

lemma hop_paid {K : Type} [Field K] [NumberField K] :
    Paid (hopM (R := K) s F h j a b) (archFee (4 * j)) := by
  have hh : (h : ℝ) ≠ 0 := by exact_mod_cast hF.pos.ne'
  have hp : 0 ≤ (j : ℝ) / h := by positivity
  refine paid_wid_arch (t := (j : ℝ) / h) (h := 4 * h) ?_ rfl ?_
  · rw [max_eq_left hp]
    field_simp
  · exact fun v i y x => ((hF.size v).pow _).cut _ _

end Auxiliary


lemma hop_ideal {q r : ℕ} (hr : F ∈ packetIdeal q ^ r) (i : s.ι) :
    hopForm R s F h j i ∈ irr (phi (R := R) q, q) ^ (r * wid s i ((j : ℝ) / h)) := by
  have hm : Ideal.map (integerForm R) (packetIdeal q) = irr (phi (R := R) q, q) := by
    rw [packetIdeal, map_irr]
    change irr (integerForm R (phi q), integerForm R (q : ℤ[PairN])) = _
    rw [map_natCast, integerForm, phi_map]
  have hf := Ideal.mem_map_of_mem (integerForm R) hr
  rw [Ideal.map_pow, hm] at hf
  rw [pow_mul]
  exact Ideal.pow_mem_pow hf _

namespace Screen

variable {C : Ac} [Abel C] (P : Screen s R C)

def hop (F : ℤ[PairN]) (h j : ℕ) (a b : ℝ) :
    Mor (P.obj (bin s a)) (P.obj (bin s b)) :=
  P.mp _ _ (hopM s F h j a b)

def phiChop (a : ℝ) (q : ℕ) (d : ℝ) :=
  let b := a - ((q + 1 : ℕ) : ℝ) * d
  P.mp (bin s a) (bin s b) (phiM s a b q d)


lemma phi_le_hop (hF : Auxiliary h F) {q r : ℕ} (hr : F ∈ packetIdeal q ^ r)
    {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (hle : d + e ≤ r * ((j : ℝ) / h))
    (hb : a - j = b) (hz : (P.lab (bin s a)).Silence (fun i => (q : R) ^ wid s i e))
    (ho : P.ok (hopM s F h j a b))
    (hophi : P.ok (phiM s a (a - ((q + 1 : ℕ) : ℝ) * d) q d)) :
    (P.phiChop a q d).ker ≤ (P.hop F h j a b).ker := by
  apply ((P.test (bin s a) (bin s b) ho).test (hF.hop_code hb)).mpr
  let lab := P.lab (bin s a)
  let U := (P.phiChop a q d).ker
  have hp : lab.Sees U (seg s a) (fun i => phi q ^ wid s i d) :=
    ((P.test (bin s a) (bin s _) hophi).test (phi_code hd rfl)).mp le_rfl
  filter_upwards [hp, hz.sees (U := U) (a := seg s a),
    (lab.fst U).eventually (wid_le s hle), (lab.fst U).eventually (wid_add s hd he),
    (lab.fst U).eventually (wid_mul_nat s (show 0 ≤ (j : ℝ) / h by positivity) r)]
    with p hp' hz' hi e₁ e₂
  rw [map_pow, map_natCast] at hz'
  rw [e₁, e₂] at hi
  exact irr_pow_le hp' hz' (hi.trans (Nat.le_succ _)) (hop_ideal hr _)


lemma cut_hop (hF : Auxiliary h F) {U : Sb (P.obj (bin s a))} (hn : U ≠ ⊥)
    (hb : a - 1 = b) (ho : P.ok (hopM s F h 1 a b)) (hU : U ≤ (P.hop F h 1 a b).ker)
    {l : List (Option R)} {z : R} (hf : integerForm R F = assemble l z)
    (hl : l.length = h) (hz : IsUnit z) :
    ∃ p ∈ l, ∃ d : ℝ, b ≤ d ∧ ∃ f, P.Shift d f ∧
      f.push U ≠ ⊥ ∧ f.push U ≤ P.jet d (coords p) 1 := by
  have hs := ((P.test (bin s a) (bin s b) ho).test (hF.hop_code (by simpa))).mp hU
  unfold hopForm at hs
  simp only [hf, Nat.cast_one] at hs
  obtain ⟨p, hp, d, hd, f, hsh, hn', hp'⟩ := P.cut_point hn (by positivity) hz hs
  have hm : (1 : ℝ) ≤ h := by exact_mod_cast hF.pos
  rw [hl, mul_div_cancel₀ _ (by linarith), hb] at hd
  exact ⟨p, hp, d, hd, f, hsh, hn', hp'.trans (P.mono_jet _ _ (one_div_le_one_div_of_le
    zero_lt_one hm |>.trans (one_div_one.le)))⟩

variable {q : ℕ} {d l : ℝ}

lemma phi_pair {e t : ℝ} (hq : q.Prime)
    (hl : 0 ≤ l) (hd : 0 ≤ d) (he : 0 ≤ e) (ht : e + (d + l) ≤ t)
    (hb : ((2 * q : ℕ) : ℝ) * t < b)
    (hz : (P.lab (pair s a b)).Silence (fun i => (q : R) ^ wid s i l))
    (ho : P.ok (phiM s a (a - ((q + 1 : ℕ) : ℝ) * t) q t)) :
    P.brace a b q e ⊓ P.brace a b 1 (q * d) ≤
      P.lft (bin s a) (bin s b) (P.phiChop a q t).ker := by
  have hd' := add_nonneg hd hl
  have ht0 := (add_nonneg he hd').trans ht
  unfold phiChop
  dsimp only
  rw [← P.ker_lft _ _ _ ho]
  have hx := (phi_code (R := R) (a := a) (q := q) ht0 rfl).bar_left (seg s b)
  rw [map_pow] at hx
  rw [((P.test (pair s a b) (pair s _ b)
    (P.admission.tensor ho (P.ok_id _))).test hx)]
  refine Lab.Sees.through ((P.brace_test he).mp inf_le_left) ?_ he hd' ht hx (Room.pow ?_ ht0)
  · exact (((P.diag_test (mul_nonneg (Nat.cast_nonneg q) hd)).mp inf_le_right).frob
      hq hz hl hd le_rfl).flip
  · exact (Room.seg hb (mul_nonneg (Nat.cast_nonneg _) ht0)).right _

end Screen

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
