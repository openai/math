module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Fill.MarkerSat
public import OAI.NumberTheory.Langlands.ED.Code.Fay
public import OAI.NumberTheory.Langlands.ED.Code.Unary

/-!
# Completing unary books

A book consists of word spaces indexed by degree and twist.
Above a positive starting degree, suppose they have interpolation,
theta multiplication, deck and translation. We complete down to
all positive degrees.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Fill

open ED ED.Torsion ED.Code Filter

variable [Division] [TorsionData] [Phases]
variable {R : Type} [Ring R] [Algebra K0 R]

abbrev Book (R : Type) [Ring R] [Algebra K0 R] := ℤ → P → Words R

omit [Division] [TorsionData] [Phases] in
lemma words_eq {S : Words R} {f g} (hf : f ∈ S) (he : ∀ s, g s = f s) : g ∈ S := by
  rw [funext he]
  exact hf

structure Chapter (B : Book R) (d : ℤ) : Prop where
  fits (u) : Fits d (B d u)
  put_mem {u f} (hf : f ∈ B d u) (a : P) : put a f ∈ B (d+1) (u-a)
  shift {u f} (hf : f ∈ B d u) (a : P) : (fun s => f (s+a)) ∈ B d (u + d*a)
  deck {u f} (hf : f ∈ B d u) (s) {l} (hl : Period l) :
    f (s+l) = multiplier d u l s • f s
  right {u f} (hf : f ∈ B d u) (c) : (fun s => f s * c) ∈ B d u

def Inversion (B B' : Book R) (d : ℤ) : Prop :=
  ∀ {u f}, f ∈ B d u → (fun s => f (-s)) ∈ B' d (-u)

/-- Book filled in all positive degrees. -/
def Complete (B : Book R) : Prop := ∀ ⦃d⦄, 0 < d → Chapter B d

/-- Membership detection by multiplication. -/
def Detect (B : Book R) : Prop :=
  ∀ {d}, 0 < d → ∀ {u f}, (∀ a, put a f ∈ B (d+1) (u-a)) → f ∈ B d u

/-- Saturation extension of a high-degree book. -/
def fill (B : Book R) (m : ℤ) : Book R :=
  fun d => sat^[(m-d).toNat] (B (max d m))

variable {B B' : Book R} {d m : ℤ}

omit [Phases] in
lemma fill_high (B : Book R) (hd : m ≤ d) : fill B m d = B d := by
  simp [fill, max_eq_left hd, show (m-d).toNat = 0 by omega]

omit [Phases] in
lemma fill_low (B : Book R) (hd : d < m) : fill B m d = sat (fill B m (d+1)) := by
  simp only [fill, max_eq_right hd.le, max_eq_right (show d+1 ≤ m by omega)]
  rw [show (m-d).toNat = (m-(d+1)).toNat + 1 by omega, Function.iterate_succ_apply']

lemma Chapter.le_sat (h : Chapter B d) (u) :
    B d u ≤ sat (B (d+1)) u :=
  fun _ hf => mem_sat.mpr (h.put_mem hf)

variable [TorsionLaws]

lemma Complete.detect (h : Complete B) : Detect B := by
  intro d hd u f hf
  rw [saturated hd ((h hd).fits u) (h (by omega)).fits ((h hd).le_sat u)]
  exact mem_sat.mpr hf

lemma chapter_step [PhaseLaws] [Compatible] (hd : 0 < d) (he : B d = sat (B (d+1)))
    (h : Chapter B (d+1)) (h' : Chapter B (d+1+1)) :
    Chapter B d where
  fits u := by rw [he]; exact fits_sat h.fits h'.fits h.le_sat hd u
  put_mem hf := mem_sat.mp (he ▸ hf)
  shift {u f} hf a := by
    rw [he, mem_sat] at hf ⊢
    intro b
    have := h.shift (hf (a+b)) a
    have e (s : P) : s+a-(a+b) = s-b := by ring
    rw [show u-(a+b)+((d+1 : ℤ) : P)*a = u+d*a-b by push_cast; ring] at this
    refine words_eq this fun s => ?_
    simp [e]
  deck {u f} hf s {l} hl := by
    rw [he, mem_sat] at hf
    obtain ⟨a, ht⟩ := (theta_gen (s+l)).exists
    apply (smul_right_inj ht).mp
    rw [← put_apply, h.deck (hf _) _ hl, put_apply, add_sub_right_comm,
      Compatible.theta_deck _ hl, sub_eq_add_neg u, multiplier_mul]
    rw [show multiplier 1 (-a) l s = delta l * phase l (s-a) by
      simp [multiplier, sub_eq_add_neg]]
    simp only [mul_smul]
    rw [smul_comm (multiplier ..), smul_comm (multiplier ..), smul_comm (multiplier ..)]
  right hf c := by
    rw [he, mem_sat] at hf ⊢
    intro a
    exact words_eq (h.right (hf a) c) (fun _ => (smul_mul_assoc ..).symm)

omit [Division] [TorsionData] [Phases] [TorsionLaws] in
lemma descend (q : ℤ → Prop) (hm : q m)
    (step : ∀ d, 0 < d → d < m → q (d+1) → q d)
    (hd : 0 < d) (hle : d ≤ m) : q d := by
  induction d, hle using Int.leInductionDown with
  | base => exact hm
  | pred e he ih =>
    apply step _ hd (by omega)
    simpa using ih (by omega)

omit [Division] [TorsionData] [Phases] [TorsionLaws] in
lemma descend_all (q : ℤ → Prop) (hm : ∀ d, m ≤ d → q d)
    (step : ∀ d, 0 < d → d < m → q (d+1) → q d)
    (hd : 0 < d) : q d := by
  rcases le_total d m with h|h
  · exact descend q (hm _ le_rfl) step hd h
  · exact hm _ h

lemma fill_complete [PhaseLaws] [Compatible] (h : ∀ d, m ≤ d → Chapter B d) :
    Complete (fill B m) := by
  have high (d) (hd : m ≤ d) : Chapter (fill B m) d := by
    have e := fill_high B hd
    have e' := fill_high B (show m ≤ d+1 by omega)
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h _ hd
    constructor <;> simp only [e, e'] <;> assumption
  intro d hd
  refine (descend_all (fun d => Chapter (fill B m) d ∧ Chapter (fill B m) (d+1))
    (m := m) (fun _ h => ⟨high _ h, high _ (by omega)⟩) ?_ hd).1
  exact fun _ hp h ih => ⟨chapter_step hp (fill_low _ h) ih.1 ih.2, ih.1⟩

lemma inversion_low (h : Complete B) (h' : Complete B')
    (hm : Inversion B B' m) (hd : 0 < d) (hle : d ≤ m) :
    Inversion B B' d := by
  refine descend (Inversion B B') hm ?_ hd hle
  intro d hd _ ih u f hf
  apply h'.detect hd
  intro a
  have := ih ((h hd).put_mem hf (-a))
  rw [show -(u - -a) = -u - a by ring] at this
  refine words_eq ((B' _ _).neg_mem this) fun s => ?_
  rw [put_apply, Pi.neg_apply, put_apply, show -s - -a = -(s-a) by ring,
    theta_neg, neg_smul, neg_neg]

variable {u v : P}

omit [TorsionLaws] in
lemma Complete.prod_mem (h : Complete B) (hd : 0 < d) {f} (hf : f ∈ B d u)
    {ι : Type} (t : ι → P) (r : Finset ι) :
    (fun s => (∏ i ∈ r, thetaFn (s + t i)) • f s) ∈
      B (d+r.card) (u + ∑ i ∈ r, t i) := by
  classical
  induction r using Finset.induction_on with
  | empty => simpa
  | @insert i r hi ih =>
    simp only [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      Finset.sum_insert hi, Finset.prod_insert hi]
    rw [← add_assoc d]
    rw [add_comm (t i), ← add_assoc u, ← sub_neg_eq_add _ (t i)]
    refine words_eq ((h (by omega)).put_mem ih (-(t i))) fun s => ?_
    rw [put_apply, sub_neg_eq_add, mul_smul]

variable [UnaryLaws]

omit [TorsionLaws] in
lemma Complete.mul_pos (h : Complete B) (hd : 0 < d) {f} (hf : f ∈ B d u)
    {e : ℤ} (he : 0 < e) {g} (hg : g ∈ code e v) :
    (fun s => g s • f s) ∈ B (d+e) (u+v) := by
  let ι := Fin e.toNat
  have : NeZero e.toNat := ⟨by omega⟩
  have hc : (Fintype.card ι : ℤ) = e := by simp [ι]; omega
  rw [← hc, code_span] at hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨t,ht,hg⟩ := hg
    simpa only [hg, Finset.card_univ, hc, ht] using h.prod_mem hd hf t Finset.univ
  | zero =>
    exact words_eq ((B _ _).zero_mem) (fun s => zero_smul ..)
  | add _ _ _ _ ih ih' =>
    exact words_eq ((B _ _).add_mem ih ih') (fun s => add_smul ..)
  | smul a _ _ ih =>
    exact words_eq ((B _ _).smul_mem a ih) (fun s => mul_smul ..)

lemma Complete.mul_mem (h : Complete B) (hd : 0 < d) {f} (hf : f ∈ B d u)
    {e : ℤ} (he : 0 ≤ e) {g} (hg : g ∈ code e v) :
    (fun s => g s • f s) ∈ B (d+e) (u+v) := by
  apply h.detect (by omega)
  intro a
  rw [add_assoc, add_sub_assoc, sub_eq_add_neg, add_comm e, add_comm v]
  exact words_eq (h.mul_pos hd hf (by omega) (code_add_mul (theta_shift _) hg))
    (fun s => by rw [put_apply, Pi.mul_apply, mul_smul, sub_eq_add_neg])

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Fill
