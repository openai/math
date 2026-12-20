module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Pt

/- Built on Mathlib’s chord law of ideals and norm degree computation
(`EllipticCurve.Affine.Point`). -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef
namespace Miller

open WeierstrassCurve
variable {F : Type*} [Field F] {E : WeierstrassCurve F}

variable {P Q : Pt E}
open Polynomial Affine
open Affine.CoordinateRing

abbrev RingOf (E : WeierstrassCurve F) := E.toAffine.CoordinateRing

/-- Pole degree via the polynomial norm. -/
def wt (f : RingOf E) : WithBot ℕ := (Algebra.norm F[X] f).degree

lemma wt_mul (f g : RingOf E) : wt (f*g) = wt f + wt g := by
  rw [wt,map_mul,degree_mul]; rfl

lemma wt_pow (f : RingOf E) (n : ℕ) : wt (f^n) = n • wt f := by
  rw [wt,map_pow,degree_pow]; rfl

private lemma wt_formula (p q : F[X]) :
    wt (p • (1 : RingOf E) + q • CoordinateRing.mk E.toAffine X) =
      max (2 • p.degree) (2 • q.degree + 3) :=
  degree_norm_smul_basis p q

lemma wt_sub (f g : RingOf E) : wt (f-g) ≤ max (wt f) (wt g) := by
  obtain ⟨p,q,rfl⟩ := exists_smul_basis_eq f
  obtain ⟨r,s,rfl⟩ := exists_smul_basis_eq g
  rw [wt_formula,wt_formula,add_sub_add_comm,← sub_smul,← sub_smul,wt_formula]
  rw [max_max_max_comm]
  apply max_le_max
  · rcases le_max_iff.mp (degree_sub_le p r) with h | h
    · exact le_max_of_le_left (nsmul_le_nsmul_right h _)
    · exact le_max_of_le_right (nsmul_le_nsmul_right h _)
  · rcases le_max_iff.mp (degree_sub_le q s) with h | h
    · exact le_max_of_le_left (add_le_add_left (nsmul_le_nsmul_right h _) _)
    · exact le_max_of_le_right (add_le_add_left (nsmul_le_nsmul_right h _) _)

lemma wt_sub_right {f g : RingOf E} (h : wt f < wt g) : wt (f-g) = wt g := by
  apply le_antisymm ((wt_sub f g).trans (max_eq_right h.le).le)
  exact (le_max_iff.mp (show wt g ≤ max (wt f) (wt (f-g)) by
    simpa using wt_sub f (f-g))).resolve_left h.not_ge

lemma wt_X (x : F) : wt (XClass E.toAffine x) = 2 := by
  have h := wt_formula (E := E) (X-C x) 0
  rw [zero_smul, add_zero, CoordinateRing.smul, mul_one,
    degree_X_sub_C,degree_zero] at h
  exact h

lemma wt_Y {p : F[X]} (hp : p.degree ≤ 1) : wt (YClass E.toAffine p) = 3 := by
  have h := wt_formula (E := E) (-p) 1
  rw [one_smul,CoordinateRing.smul,mul_one,map_neg,map_neg,neg_add_eq_sub,
    ← map_sub,degree_neg,degree_one,smul_zero,zero_add] at h
  exact h.trans (max_eq_right ((nsmul_le_nsmul_right hp 2).trans (by decide)))

private lemma degree_line (x y m : F) : (linePolynomial x y m).degree ≤ 1 := by
  unfold linePolynomial
  refine (degree_add_le ..).trans (max_le ?_ (degree_C_le.trans (by decide)))
  rw [degree_mul,degree_X_sub_C]
  exact (add_le_add_left degree_C_le 1).trans (zero_add _).le

def mark (P : Pt E) : Ideal (RingOf E) := XYIdeal E.toAffine P.x (C P.y)

private lemma mark_neg (hp : P ≠ 0) : mark (-P) * mark P = XIdeal E.toAffine P.x := by
  unfold mark
  rw [Pt.x_neg,Pt.y_neg hp]
  exact XYIdeal_neg_mul (Pt.ns hp)

private lemma mark_add (hp : P ≠ 0) (hq : Q ≠ 0) (ha : P+Q ≠ 0) :
    XIdeal E.toAffine (P+Q).x * (mark P * mark Q) =
      YIdeal E.toAffine (linePolynomial P.x P.y (P.slope Q)) * mark (P+Q) := by
  classical
  have c := Pt.chord hp hq ha
  unfold mark
  rw [c.y_add,c.x_add]
  exact XYIdeal_mul_XYIdeal (Pt.ns hp).1 (Pt.ns hq).1 ((Pt.add_eq_zero_iff hp hq).not.mp ha)

def row (S : Multiset (Pt E)) : Ideal (RingOf E) := (S.map mark).prod

lemma row_add (S T : Multiset (Pt E)) : row (S+T) = row S * row T := by simp [row]
lemma row_cons (P : Pt E) (S : Multiset (Pt E)) : row (P ::ₘ S) = mark P * row S := by simp [row]

/-- Exhaustion: a function of exact weight vanishes ≥ S. -/
def Packed (S : Multiset (Pt E)) := ∃ f ∈ row S, wt f = (S.card : WithBot ℕ)

namespace Packed
variable {S : Multiset (Pt E)}

private lemma drop (hp : P ≠ 0) (h : Packed (-P ::ₘ P ::ₘ S)) : Packed S := by
  obtain ⟨f,hf,hw⟩ := h
  rw [row_cons,row_cons,← mul_assoc,mark_neg hp] at hf
  obtain ⟨g,hg,rfl⟩ := Ideal.mem_span_singleton_mul.mp hf
  rw [wt_mul,wt_X,Multiset.card_cons,Multiset.card_cons,add_assoc,add_comm _ (1+1),
    Nat.cast_add] at hw
  exact ⟨g,hg,WithBot.add_left_cancel (show 2 ≠ (⊥ : WithBot ℕ) by decide) hw⟩

private lemma combine (hp : P ≠ 0) (hq : Q ≠ 0) (ha : P+Q ≠ 0)
    (h : Packed (P ::ₘ Q ::ₘ S)) : Packed ((P+Q) ::ₘ S) := by
  obtain ⟨f,hf,hw⟩ := h
  have hc : XClass E.toAffine (P+Q).x * f ∈ XIdeal E.toAffine (P+Q).x * row (P ::ₘ Q ::ₘ S) :=
    Ideal.mul_mem_mul (Ideal.subset_span rfl) hf
  rw [row_cons,row_cons,← mul_assoc (mark P),← mul_assoc,mark_add hp hq ha,
    mul_assoc,← row_cons] at hc
  obtain ⟨g,hg,he⟩ := Ideal.mem_span_singleton_mul.mp hc
  refine ⟨g,hg,WithBot.add_left_cancel (show 3 ≠ (⊥ : WithBot ℕ) by decide) ?_⟩
  have e := congrArg wt he
  rw [wt_mul,wt_mul,wt_X,wt_Y (degree_line ..),hw] at e
  rw [e,Multiset.card_cons,Multiset.card_cons,Multiset.card_cons,
    add_comm (_ + 1) 1,Nat.cast_add,← add_assoc]
  rfl

lemma sum (h : Packed S) (hz : 0 ∉ S) : S.sum = 0 := by
  induction S using (measure Multiset.card).wf.induction with
  | h S ih =>
    cases S using Multiset.induction_on with
    | empty => simp
    | cons P T =>
      cases T using Multiset.induction_on with
      | empty =>
        obtain ⟨f,_,hw⟩ := h
        exact (degree_norm_ne_one f hw).elim
      | cons Q S =>
        simp only [Multiset.mem_cons,not_or] at hz
        have hp : P ≠ 0 := Ne.symm hz.1
        have hq : Q ≠ 0 := Ne.symm hz.2.1
        rw [Multiset.sum_cons,Multiset.sum_cons,← add_assoc]
        by_cases ha : P + Q = 0
        · rw [ha, zero_add]
          obtain rfl := add_eq_zero_iff_eq_neg.mp ha
          exact ih S (show S.card < _ by simp) (drop hq h) hz.2.2
        · rw [← Multiset.sum_cons]
          exact ih _ (show Multiset.card _ < _ by simp) (combine hp hq ha h)
            (Multiset.mem_cons.not.mpr (not_or.mpr ⟨Ne.symm ha,hz.2.2⟩))

end Packed

def xc (P : Pt E) : RingOf E := XClass E.toAffine P.x
def yc (P : Pt E) : RingOf E := YClass E.toAffine (C P.y)

def konst (E : WeierstrassCurve F) : F →+* RingOf E :=
  (CoordinateRing.mk E.toAffine).comp (C.comp C)

lemma xc_sub (P Q : Pt E) : xc P - xc Q = konst E (Q.x - P.x) := by
  rw [xc,xc,XClass,XClass,← map_sub,← map_sub,sub_sub_sub_cancel_left,← map_sub]; rfl

lemma yc_sub (P Q : Pt E) : yc P - yc Q = konst E (Q.y - P.y) := by
  rw [yc,yc,YClass,YClass,← map_sub,sub_sub_sub_cancel_left,← map_sub,← map_sub]; rfl

lemma xc_mem (P : Pt E) : xc P ∈ mark P :=
  Ideal.subset_span (Set.mem_insert ..)

lemma yc_mem (P : Pt E) : yc P ∈ mark P :=
  Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

lemma mark_coprime (hp : P ≠ 0) (hq : Q ≠ 0) (hne : P ≠ Q) :
    IsCoprime (mark P) (mark Q) := by
  let I := mark P ⊔ mark Q
  have sub {x y} (hx : x ∈ mark P) (hy : y ∈ mark Q) : x - y ∈ I :=
    I.sub_mem ((show mark P ≤ I from le_sup_left) hx) ((show mark Q ≤ I from le_sup_right) hy)
  rw [Ideal.isCoprime_iff_sup_eq]
  by_cases h : Q.x = P.x
  · have hy : Q.y ≠ P.y := fun e => hne (Pt.eq_of_xy hq hp h e).symm
    have e := sub (yc_mem P) (yc_mem Q)
    rw [yc_sub] at e
    exact I.eq_top_of_isUnit_mem e ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hy)).map _)
  · have e := sub (xc_mem P) (xc_mem Q)
    rw [xc_sub] at e
    exact I.eq_top_of_isUnit_mem e ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)).map _)

private lemma mark_row (hp : P ≠ 0) {S : Multiset (Pt E)} (hz : 0 ∉ S) (h : P ∉ S) :
    IsCoprime (mark P) (row S) := by
  induction S using Multiset.induction_on with
  | empty => simp [row,Ideal.isCoprime_iff_sup_eq]
  | cons Q S ih =>
    simp only [Multiset.mem_cons,not_or] at hz h
    rw [row_cons]
    exact (mark_coprime hp (Ne.symm hz.1) h.1).mul_right (ih hz.2 h.2)

private lemma mem_row {f : RingOf E} {S : Multiset (Pt E)} (hz : 0 ∉ S) (hd : S.Nodup)
    (hf : ∀ P ∈ S, f ∈ mark P) : f ∈ row S := by
  induction S using Multiset.induction_on with
  | empty =>
    have : row (0 : Multiset (Pt E)) = ⊤ := by simp [row]
    rw [this]; trivial
  | cons P S ih =>
    simp only [Multiset.mem_cons,not_or] at hz
    obtain ⟨hne,hd⟩ := Multiset.nodup_cons.mp hd
    rw [row_cons, Ideal.mul_eq_inf_of_coprime
      (Ideal.isCoprime_iff_sup_eq.mp (mark_row (Ne.symm hz.1) hz.2 hne))]
    exact ⟨hf _ (by simp),ih hz.2 hd (fun Q h => hf _ (Multiset.mem_cons.mpr (.inr h)))⟩

theorem squeeze {S : Multiset (Pt E)} (hz : 0 ∉ S) (hd : S.Nodup)
    {W : Pt E} (hw : W ≠ 0) (hn : W ∉ S) {q : ℕ} {f : RingOf E}
    (hf : ∀ P ∈ S, f ∈ mark P) (hm : f ∈ (mark W)^q)
    (hdg : wt f = ((S.card + q : ℕ) : WithBot ℕ)) :
    S.sum + q • W = 0 := by
  have he : row (Multiset.replicate q W) = mark W ^ q := by simp [row]
  have hc : IsCoprime (row S) (mark W ^ q) := (mark_row hw hz hn).symm.pow_right
  have hp : Packed (S + Multiset.replicate q W) := by
    refine ⟨f,?_,by simpa⟩
    rw [row_add,he, Ideal.mul_eq_inf_of_coprime (Ideal.isCoprime_iff_sup_eq.mp hc)]
    exact ⟨mem_row hz hd hf,hm⟩
  simpa using hp.sum (by simp [hz,Multiset.mem_replicate,hw.symm])

end Miller
end OAI.NumberTheory.RankCircuits.XL.Reef
