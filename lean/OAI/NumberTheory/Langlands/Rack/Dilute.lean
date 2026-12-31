module

public import OAI.NumberTheory.Langlands.Rack.Defs
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Removing a centered spectator: compiler

See Paper 7 dilution. Here we cover expressions directly by the high
and low envelopes on an auxiliary tape. Old positive expressions are
finite joins of old words. Fix a spectator family `y` that need not be
an old word.

Say `x` is *covered* at length `n` if for each longer length `m ≥ n`
there is an old positive expression
between `x ⊗ low m` and `x ⊗ high m`. Here `low m` is
the meet of all consecutive-prefix tensor powers of `y` up through
the `m`th in one common tape (zeros on the right), and
`high m` is the join.

Say `x` *costs* `n` if, given any `z` covered at length `k`,
`x ⊗ z` is covered at length `n+k`. This continuation style gives a
simple way to thread a reservoir of tape through arbitrary expressions,
using one more copy at each call to `cost_one`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Rack.Dilute

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*}
  (J : JensenTest Ω) {S : LMS C} (g : Gens S Ω) {A B D : Row C}

inductive Old : (Ω → S A) → Prop
  | word {x} : In J S g x → Old x
  | sup {x x'} : Old x → Old x' → Old (fun s ↦ x s ⊔ x' s)

namespace Old

variable {J g} {x : Ω → S A}

theorem act (hx : Old J g x) (e : A.Iso D) :
    Old J g (fun s ↦ S.act e (x s)) := by
  induction hx with
  | word w => exact .word (.act e w)
  | sup _ _ i j => simpa only [S.act_sup] using i.sup j

theorem shift (hx : Old J g x) {h} (hh : h ∈ J.h) :
    Old J g (fun s ↦ shift (x s) (h s)) := by
  induction hx with
  | word w => exact .word (.shift hh w)
  | sup _ _ i j => simpa only [shift_sup] using i.sup j

theorem sum (hx : Old J g x) {z : Ω → S D} (hz : Old J g z) (h : A.Same D) :
    Old J g (fun s ↦ S.sum h (x s) (z s)) := by
  induction hx with
  | word wx =>
    induction hz with
    | word wz => exact .word (.sum h wx wz)
    | sup _ _ i j => simpa only [← S.sum_sup, sup_idem] using i.sup j
  | sup _ _ i j => simpa only [← S.sum_sup, sup_idem] using i.sup j

theorem prod {z : Ω → S D} (hz : Old J g z) (hx : In J S g x) :
    Old J g (fun s ↦ S.mul (x s) (z s)) := by
  induction hz with
  | word w => exact .word (.mul hx w)
  | sup _ _ i j => simpa only [S.mul_sup_right] using i.sup j

end Old


def tape (B : Row C) : ℕ → Row C
  | 0 => 1
  | n+1 => B * tape B n

def low (y : S B) : (n : ℕ) → S (tape B n)
  | 0 => 0
  | n+1 => S.mul y (low y n) ⊓ 0

def high (y : S B) : (n : ℕ) → S (tape B n)
  | 0 => 0
  | n+1 => S.mul y (high y n) ⊔ 0

variable (y : Ω → S B)

def Covered (n : ℕ) (x : Ω → S A) : Prop :=
  ∀ m ≥ n, ∃ z, Old J g z ∧
    (∀ s, S.mul (x s) (low (y s) m) ≤ z s) ∧ (∀ s, z s ≤ S.mul (x s) (high (y s) m))

def Cost (n : ℕ) (x : Ω → S A) : Prop :=
  ∀ ⦃D k⦄ ⦃z : Ω → S D⦄, Covered J g y k z → Covered J g y (n+k) (fun s ↦ S.mul (x s) (z s))

variable {J g y} {n k : ℕ} {x : Ω → S A}

namespace Covered

theorem mono (hx : Covered J g y n x) (h : n ≤ k) : Covered J g y k x :=
  fun m hm ↦ hx m (h.trans hm)

theorem act (hx : Covered J g y n x) (e : A.Iso D) :
    Covered J g y n (fun s ↦ S.act e (x s)) := by
  intro m hm
  obtain ⟨z, w, l, h⟩ := hx m hm
  refine ⟨_, w.act (e.mul (.refl _)), fun s ↦ ?_, fun s ↦ ?_⟩
  · simpa only [S.act_mul,S.act_refl] using S.act_mono (e.mul (.refl _)) (l s)
  · simpa only [S.act_mul,S.act_refl] using S.act_mono (e.mul (.refl _)) (h s)

theorem of_act (e : A.Iso D) (hx : Covered J g y n (fun s ↦ S.act e (x s))) :
    Covered J g y n x := by
  simpa only [S.act_symm_act] using hx.act e.symm

theorem sum (hx : Covered J g y n x) {x' : Ω → S D} (hx' : Covered J g y n x')
    (a : A.Same D) : Covered J g y n (fun s ↦ S.sum a (x s) (x' s)) := by
  intro m hm
  obtain ⟨z, w, l, h⟩ := hx m hm
  obtain ⟨z', w', l', h'⟩ := hx' m hm
  refine ⟨_, (w.sum w' (a.mul .rfl)).act (Row.Iso.sumMul a _).symm, fun s ↦ ?_, fun s ↦ ?_⟩ <;>
    rw [← S.act_le_act (.sumMul ..), S.act_sumMul, S.act_act_symm]
  · exact S.sum_mono _ (l s) (l' s)
  · exact S.sum_mono _ (h s) (h' s)

theorem sup (hx : Covered J g y n x) {x'} (hx' : Covered J g y n x') :
    Covered J g y n (fun s ↦ x s ⊔ x' s) := by
  intro m hm
  obtain ⟨z, w, l, h⟩ := hx m hm
  obtain ⟨z', w', l', h'⟩ := hx' m hm
  refine ⟨_, w.sup w', fun s ↦ ?_, fun s ↦ ?_⟩ <;> rw [S.mul_sup_left]
  · exact sup_le_sup (l s) (l' s)
  · exact sup_le_sup (h s) (h' s)

theorem shift (hx : Covered J g y n x) {f} (hf : f ∈ J.h) :
    Covered J g y n (fun s ↦ shift (x s) (f s)) := by
  intro m hm
  obtain ⟨z, w, l, h⟩ := hx m hm
  refine ⟨_, w.shift hf, fun s ↦ ?_, fun s ↦ ?_⟩ <;> rw [S.shift_mul,shift_le_shift_iff]
  · exact l s
  · exact h s

end Covered

theorem covered_zero : Covered J g y n (fun _ ↦ (0 : S A)) := by
  intro m hm
  refine ⟨_, .word (.const (S.mul 0 0)), fun s ↦ ?_, fun s ↦ ?_⟩ <;> apply S.mul_mono le_rfl
  · cases m with
    | zero => exact le_rfl
    | succ _ => exact inf_le_right
  · cases m with
    | zero => exact le_rfl
    | succ _ => exact le_sup_right

namespace Cost

theorem covered (hx : Cost J g y n x) : Covered J g y n x := by
  simpa only [S.act_mulOne, add_zero] using (hx (covered_zero (A := 1) (n := 0))).act (.mulOne A)

theorem word (w : In J S g x) : Cost J g y 0 x := by
  intro D k z hz m h
  obtain ⟨z', u, l, h⟩ := hz m (by simpa using h)
  refine ⟨_, (u.prod w).act (Row.Iso.mulAssoc ..).symm, fun s ↦ ?_, fun s ↦ ?_⟩ <;>
    rw [← S.act_le_act (.mulAssoc ..),S.act_mulAssoc,S.act_act_symm]
  · exact S.mul_mono le_rfl (l s)
  · exact S.mul_mono le_rfl (h s)

theorem mul (hx : Cost J g y n x) {x' : Ω → S D} (hx' : Cost J g y k x') :
    Cost J g y (n+k) (fun s ↦ S.mul (x s) (x' s)) := by
  intro E i z hz
  apply Covered.of_act (.mulAssoc ..)
  simp only [S.act_mulAssoc, add_assoc]
  exact hx (hx' hz)

theorem act (hx : Cost J g y n x) (e : A.Iso D) :
    Cost J g y n (fun s ↦ S.act e (x s)) := by
  intro E i z hz
  simpa only [S.act_mul,S.act_refl] using (hx hz).act (e.mul (.refl _))

theorem sum (hx : Cost J g y n x) {x' : Ω → S D} (hx' : Cost J g y k x')
    (a : A.Same D) : Cost J g y (max n k) (fun s ↦ S.sum a (x s) (x' s)) := by
  intro E i z hz
  apply Covered.of_act (.sumMul ..)
  simp only [S.act_sumMul]
  exact ((hx hz).mono (by omega : n+i ≤ max n k+i)).sum ((hx' hz).mono (by omega)) _

theorem sup (hx : Cost J g y n x) {x'} (hx' : Cost J g y k x') :
    Cost J g y (max n k) (fun s ↦ x s ⊔ x' s) := by
  intro E i z hz
  simp only [S.mul_sup_left]
  exact ((hx hz).mono (by omega : n+i ≤ max n k+i)).sup ((hx' hz).mono (by omega))

theorem shift (hx : Cost J g y n x) {f} (hf : f ∈ J.h) :
    Cost J g y n (fun s ↦ shift (x s) (f s)) := by
  intro E i z hz
  simp only [S.shift_mul]
  exact (hx hz).shift hf

end Cost

theorem Covered.succ (h : Covered J g y k (fun s ↦ S.mul (x s) (y s))) :
    Covered J g y (1+k) x := by
  intro m hm
  cases m with
  | zero => omega
  | succ m =>
    obtain ⟨z,w,l,h⟩ := h m (by omega)
    refine ⟨_, w.act (.mulAssoc ..), fun s ↦ ?_, fun s ↦ ?_⟩
    · refine le_trans ?_ (S.act_mono _ (l s))
      erw [S.act_mulAssoc]
      exact S.mul_mono le_rfl inf_le_left
    · refine (S.act_mono _ (h s)).trans ?_
      erw [S.act_mulAssoc]
      exact S.mul_mono le_rfl le_sup_left

/-- Use the known word with spectator; commute spectator past continuation;
consume one more tape slot. -/
theorem cost_one (w : In J S g (fun s ↦ S.mul (x s) (y s))) :
    Cost J g y 1 x := by
  intro D k z hz
  have h := Cost.word (y := y) w hz
  apply Covered.succ
  apply Covered.of_act (.mulAssoc A D B)
  simpa only [S.act_mulAssoc,S.act_mul,S.act_refl,S.act_mulComm,zero_add] using
    (h.act (.mulAssoc ..)).act ((Row.Iso.refl _).mul (.mulComm ..))

end OAI.NumberTheory.Langlands.Rack.Dilute
