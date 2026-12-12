module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Chop
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.CyclicLifts
public import OAI.NumberTheory.Transcendence.Torsion.QZ
import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.BandSplitting

/-!
# Carry estimate under change of coordinates

*Arithmetic estimates* H, e.g. bounded ambiguity of high-digit readings under
bounded integral relabeling. For an arbitrary rectangular matrix
on labels with bounded integer coefficients, we bound the number
of possible errors in commuting the matrix past reading, independently
of depths or the cut (and even of base).

Reuses the two-value error estimate under addition (`DigitBand.Parts.byte`)
applied to each coordinate; akin to a quasimorphism, so errors for
long signed sums are still just bounded multiples of one fixed label.

Cf. many relatives (e.g. the Schanuel digit estimates: entropy bounds under additions;
Mobile.Carry: bounds on the carry of a reduction; WTor on QZ).
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds

namespace HodgeBounds.CarryBounds

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

/-- Decoding cost of an additive step, with errors measured in units of d. -/
private def Coster (f : X → Y) (d : Y) (x : X) (y : Y) (m : ℤ) : Prop :=
  ∀ w : X, ∃ e : ℤ, |e| ≤ m ∧ f (w + x) = f w + y + e • d

variable {f : X → Y} {d : Y} {x x' : X} {y y' : Y} {m m' : ℤ}

private lemma Coster.zero : Coster f d 0 0 0 :=
  fun _ => ⟨0, by simp⟩

private lemma Coster.add (h : Coster f d x y m) (h' : Coster f d x' y' m') :
    Coster f d (x+x') (y+y') (m+m') := by
  intro w
  obtain ⟨e, em, he⟩ := h w
  obtain ⟨e', em', he'⟩ := h' (w+x)
  refine ⟨e+e', (abs_add_le ..).trans (add_le_add em em'), ?_⟩
  rw [← add_assoc, he', he, add_smul]
  abel

private lemma Coster.neg (h : Coster f d x y m) : Coster f d (-x) (-y) m := by
  intro w
  obtain ⟨e, em, he⟩ := h (w + -x)
  refine ⟨-e, (abs_neg ..).trans_le em, ?_⟩
  rw [neg_smul]
  rw [neg_add_cancel_right] at he
  rw [he]
  abel

private lemma Coster.nsmul (h : Coster f d x y 1) (n : ℕ) :
    Coster f d (n • x) (n • y) n := by
  induction n with
  | zero => simp only [zero_smul, Nat.cast_zero]; exact .zero
  | succ n ih =>
    simpa only [succ_nsmul, Nat.cast_succ] using ih.add h

private lemma Coster.zsmul (h : Coster f d x y 1) (n : ℤ) :
    Coster f d (n • x) (n • y) |n| := by
  cases n with
  | ofNat n => simpa using h.nsmul n
  | negSucc n =>
    rw [show Int.negSucc n = -(↑(n+1 : ℕ) : ℤ) from rfl, abs_neg, abs_of_nonneg (by positivity),
      neg_smul, neg_smul, natCast_zsmul, natCast_zsmul]
    exact (h.nsmul _).neg

variable {I J : Type}

private lemma Coster.sum (a : I → ℤ) (x : I → X) (s : Finset I)
    (h : ∀ x, Coster f d x (f x) 1) :
    Coster f d (∑ i ∈ s, a i • x i) (∑ i ∈ s, a i • f (x i)) (∑ i ∈ s, |a i|) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((h (x i)).zsmul _).add ih

variable [Finite Y] [Fintype I] [Finite J]

private lemma priced (h0 : f 0 = 0) (h : (carrySet f).ncard ≤ 2) :
    ∃ d, ∀ x, Coster f d x (f x) 1 := by
  have hz : 0 ∈ carrySet f := ⟨(0,0), by simp [h0]⟩
  let rest := carrySet f \ {0}
  have hs : rest.Subsingleton := Set.ncard_le_one_iff_subsingleton.mp (by
    unfold rest; rw [Set.ncard_sdiff_singleton_of_mem hz]; omega)
  obtain ⟨d,hd⟩ : ∃ d, ∀ e ∈ rest, e = d := by
    rcases Set.eq_empty_or_nonempty rest with he | ⟨d,hd⟩
    · exact ⟨0, by simp [he]⟩
    · exact ⟨d, fun _ he => hs he hd⟩
  refine ⟨d, fun x w => ?_⟩
  by_cases hw : f (w+x) = f w + f x
  · exact ⟨0, by simp [hw]⟩
  refine ⟨1, by simp, ?_⟩
  rw [one_smul, ← hd (f (w+x) - f w - f x)]
  · abel
  · exact ⟨⟨(w,x), rfl⟩, by simpa [sub_sub, sub_eq_zero]⟩

private lemma dust (h0 : f 0 = 0) (h : (carrySet f).ncard ≤ 2)
    (m : Matrix J I ℤ) {N : ℕ} (hm : ∀ j i, |m j i| ≤ N) :
    (Set.range (fun x => f ∘ mv m x - mv m (f ∘ x))).ncard ≤
      (2 * Fintype.card I * N + 1) ^ Nat.card J := by
  obtain ⟨d,hd⟩ := priced h0 h
  let p : ℤ := Fintype.card I * (N : ℤ)
  let B := Finset.Icc (-p) p
  let tip (e : J → B) := fun j => (e j).val • d
  calc
    _ ≤ (Set.range tip).ncard := by
        refine Set.ncard_le_ncard ?_
        rintro _ ⟨x,rfl⟩
        choose e he eq using fun j => Coster.sum (m j) x Finset.univ hd 0
        refine ⟨fun j => ⟨e j, Finset.mem_Icc.mpr (abs_le.mp ((he j).trans ?_))⟩, ?_⟩
        · exact (Finset.sum_le_sum (fun i _ => hm j i)).trans (by simp [p])
        · funext j
          dsimp only
          rw [Pi.sub_apply, Function.comp_apply, eq_sub_iff_add_eq]
          rw [add_comm]
          symm
          specialize eq j
          rw [h0, zero_add, zero_add] at eq
          exact eq
    _ ≤ Nat.card (J → B) := by rw [← Nat.card_coe_set_eq]; exact Finite.card_range_le _
    _ = _ := by
        rw [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Icc]
        congr 1
        rw [mul_assoc]; dsimp [p]
        rw [← Nat.cast_mul]
        omega

end HodgeBounds.CarryBounds

namespace Region

variable [Digit] [CyclicCoordinates.Claims] {I J : Type} [Fintype I] [Finite J]

/-- Range-size bound for the error vector after high-digit reading. -/
public lemma chop_dust (K : Region) (c : ℤ) (m : Matrix J I ℤ) {N : ℕ}
    (h : ∀ j i, |m j i| ≤ N) :
    (Set.range (fun x : I → Word K =>
      (K.chop J c (mv m x)).2 - mv m (K.chop I c x).2)).ncard ≤
      (2 * Fintype.card I * N + 1) ^ Nat.card J := by
  let S := K.chop Unit c
  let f (x : Word K) := (S (fun _ => x)).2 ()
  refine HodgeBounds.CarryBounds.dust (f := f) ?_ ?_ m h
  · change (K.chop Unit c 0).2 () = _
    rw [(K.good_chop _ c).zero]
    rfl
  calc
    _ ≤ ((fun p => p.2 ()) '' carrySet S).ncard := by
        refine Set.ncard_le_ncard ?_
        rintro _ ⟨⟨x,y⟩,rfl⟩
        exact ⟨_, ⟨(fun _ => x, fun _ => y), rfl⟩, rfl⟩
    _ ≤ (carrySet S).ncard := Set.ncard_image_le (Set.toFinite _)
    _ ≤ 2 := (DigitBand.Parts.byte _).trans (by simp)

end Region

end OAI.NumberTheory.Transcendence.PeriodBounds
