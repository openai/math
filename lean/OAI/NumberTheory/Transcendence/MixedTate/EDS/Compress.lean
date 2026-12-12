module

public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Normal
public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Flow

/-!
# Binary compression
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.EDS.T

open CharTwo

variable {k : Type*} [Field k]
local notation "ℬ" => T k Bool
local notation "a" => X k false
local notation "b" => X k true
variable {P Q : T k Bool} {r q : ℕ}

variable (s : k)

/-- Compress the harmonic alphabet to a binary one, using b
for the zeroth and a (times a power of s) for all the others. -/
def squeeze : T k ℕ →ₐ[k] ℬ :=
  subLetters fun
    | 0 => b
    | i+1 => s^i • a

@[simp] lemma squeeze_first : squeeze s (X k 0) = b := subLetters_X ..
@[simp] lemma squeeze_more (i) : squeeze s (X k (i+1)) = s^i • a := subLetters_X ..

/-- Projection from original alphabet and decoding. -/
def decoded : ℬ →ₗ[k] ℬ :=
  (decode s).comp ((squeeze s).toLinearMap.comp gaps)

lemma decoded_eq (P) : decoded s P = decode s (squeeze s (gaps P)) := rfl

lemma decoded_one : decoded s 1 = 1 := by simp [decoded_eq]

lemma decoded_b (P) : decoded s (b * P) = b * decoded s P := by
  simp [decoded_eq,gaps_B,decode_B]

section
variable [CharP k 2]

lemma decoded_a (P) : decoded s (a * P) = D s (decoded s P) := by
  rw [decoded_eq,decoded_eq,gaps_A]
  generalize gaps P = U
  induction U using induct_left with
  | letter i =>
    cases i <;> simp [pow_succ,decode_A,decode_B,D_sq,mul_smul,-D_leftB]
  | _ => simp [*]

omit [CharP k 2] in
lemma D_squeeze (i : ℕ) :
    D s (squeeze s (X k i)) = squeeze s (X k (i+1)) := by
  cases i <;> simp [pow_succ,mul_smul]

lemma decoded_ad (i P) :
    decoded s (adB i * P) = squeeze s (X k i) * decoded s P := by
  induction i generalizing P with
  | zero => rw [adB,decoded_b,squeeze_first]
  | succ i ih =>
    rw [adB,Ring.lie_def,sub_mul,mul_assoc,mul_assoc,map_sub,decoded_a,
      ih,ih,decoded_a,D_mul,D_squeeze,add_sub_cancel_right]

lemma decoded_elim (U) : decoded s (elim U) = squeeze s U := by
  induction U using induct_left <;> simp [*,decoded_one,decoded_ad]

lemma IsLie.decoded_map (h : IsLie P) : IsLie (decoded s P) := by
  have z : decoded s a = 0 := by simpa [decoded_one] using decoded_a s 1
  obtain ⟨U,g,e⟩ := elimination h
  rw [← e,map_add,map_smul,z,smul_zero,add_zero,decoded_elim]
  refine g.map _ ?_
  rintro (_|i)
  · rw [squeeze_first]; exact .letter _
  · rw [squeeze_more]; exact .smul _ (.letter _)

end

/-- Binary projection. -/
def binary : ℬ →ₗ[k] ℬ :=
  (squeeze 0).toLinearMap.comp gaps

def readIndex (w : List Bool) := w.map (fun i => bif i then (0 : ℕ) else 1)

lemma readIndex_onto {u} (h : Binary u) : ∃ w, readIndex w = u := by
  induction u with
  | nil => exact ⟨[],rfl⟩
  | cons i _ ih =>
    obtain ⟨hi,h⟩ := binary_cons.1 h
    obtain ⟨w,rfl⟩ := ih h
    rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · exact ⟨true::w,rfl⟩
    · exact ⟨false::w,rfl⟩

lemma coeff_squeeze_zero (U : T k ℕ) (w) : squeeze 0 U w = U (readIndex w) := by
  unfold readIndex
  induction U using induct_left generalizing w with
  | letter i =>
    rcases w with _ | ⟨(_|_),w⟩ <;> rcases i with _|_|i <;> simp [*]
  | _ => simp [*]

lemma coeff_binary (P : ℬ) (w) :
    binary P w = P (spell (readIndex w)) :=
  coeff_squeeze_zero (gaps P) w

lemma binary_test (z : binary P = 0) {u} (h : Binary u) :
    gaps P u = 0 := by
  obtain ⟨w,rfl⟩ := readIndex_onto h
  rw [coeff_gaps,← coeff_binary,z,coeff_zero]

lemma readIndex_length (w) :
    (spell (readIndex w)).length = 2*ca w + cb w := by
  induction w with
  | nil => simp [readIndex, ca, cb]
  | cons i w ih =>
    cases i <;> simp [readIndex, ca, cb] at ih ⊢ <;> omega

lemma squeeze_pure {U : T k ℕ} (h : On Pure U) : Count 0 (squeeze s U) := by
  refine h.image (squeeze s).toLinearMap (fun w hw => ?_)
  change Count 0 (squeeze s _)
  induction w with
  | nil => rw [W_nil,map_one]; exact On.one rfl
  | cons i w ih =>
    obtain ⟨rfl,g⟩ := pure_cons.1 hw
    rw [W_cons,map_mul,squeeze_first]
    exact (ih g).leftB

variable [CharP k 2]

lemma squeeze_flow (U : T k ℕ) :
    squeeze 1 (flow 1 U) = assign (a+b) (b+1) (squeeze 0 U) := by
  have e : (squeeze 1).comp (flow 1) = (assign (a+b) (b+1)).comp (squeeze 0) := by
    apply alg_ext
    rintro (_|_|i) <;> simp
  exact DFunLike.congr_fun e U

lemma squeeze_shift (hs : Harmonic (gaps P)) :
    Count 0 (assign (a+b) (b+1) (binary P) - squeeze 1 (gaps P)) := by
  have g := squeeze_pure 1 (harmonic_mod_pure 1 hs)
  rw [map_sub,squeeze_flow] at g
  exact g

lemma both_lie (h : IsLie P) (hs : Harmonic (gaps P))
    (t : Tracks r (binary P) Q) (hr : 0 < r) :
    IsLie (decode 0 Q) ∧ IsLie (decode 0 (sigma Q)) := by
  have hh x := h.decoded_map x
  simp only [decoded_eq] at hh
  have e : binary P = squeeze 0 (gaps P) := rfl
  refine ⟨(t.decoder 0).lie (by rw [e]; exact hh 0),?_⟩
  have u : Tracks r (squeeze 1 (gaps P)) (sigma Q) := by
    simpa only [add_zero, ← sub_eq_add_neg, sub_sub_cancel] using t.shear.add ((Tracks.refl (squeeze_shift hs).neg).up hr)
  exact (u.decoder 1).lie (hh 1)

omit [CharP k 2] in
lemma spell_all_b (n) :
    spell (readIndex (List.replicate n true)) = List.replicate n true := by
  induction n <;> simp_all [readIndex,List.replicate_succ]

/-- If binary observation is nonzero, its top piece comes
from an ordinary Lie polynomial, in compressed spelling. -/
theorem binary_form [Infinite k] {n : ℕ} (hn : 2 ≤ n) (hp : Homog n P)
    (h : IsLie P) (hs : Harmonic (gaps P))
    (nz : binary P ≠ 0) :
    ∃ (r : ℕ) (V : ℬ), IsLie V ∧ V ≠ 0 ∧
      assign (k := k) (a*b) a V = top r (binary P) := by
  have wt : On (fun w => 2*ca w + cb w = n) (binary P) := by
    intro w hw
    rw [coeff_binary] at hw
    rw [← readIndex_length]
    exact hp _ hw
  obtain ⟨w,hw,lead⟩ := has_max ca nz
  have hr : 0 < ca w := by
    by_contra! hc
    have hlen := wt w hw
    apply hw
    rw [cb_pure (show ca w = 0 by omega),coeff_binary,spell_all_b]
    exact h.replicate _ (by omega)
  have t := Tracks.of_bound lead
  obtain ⟨g,d⟩ := both_lie h hs t hr
  have cq : Counts (ca w) (n - 2*ca w) (top (ca w) (binary P)) :=
    (t.count.and (wt.part_on _)).mono (by intros; omega)
  obtain ⟨V,hV,e⟩ := normal_form hr cq g d
  refine ⟨_,_,hV,?_,e⟩
  rintro rfl
  exact hw (by simpa using congrArg (coeff w) e.symm)

end OAI.NumberTheory.Transcendence.MixedTate.EDS.T
