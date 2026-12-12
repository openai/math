module

public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Divide
public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Flow

/-!
# Reduction to binary indices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.EDS.T

open Curves

namespace Shores

variable {k : Type*} [Field k]

def stepSlot (s x : k) : ℕ → k
  | 0 => 1
  | i+1 => (x+s)*x^i

lemma test_stepSlot {P : T k ℕ} {v}
    (h : On (fun w => w.length ≤ v.length) P)
    (hf : ∀ t, flow t P = P) (s : k) :
    test (stepSlot s) v P = test power v P := by
  rw [← test_flow s power _ _ _ v P h,hf]
  · simp [stepSlot,power]
  · simp [stepSlot,power,add_mul,pow_succ']

open CharTwo
variable [CharP k 2]

lemma eval_power (t : k) (u) {P : T k ℕ}
    (h : On (fun w => w.length ≤ u.length) P)
    (hf : ∀ t, flow t P = P) :
    eval t u P = test power (path u) P := by
  rw [← length_path] at h
  rw [eval, ← test_flow (1+t) (stepSlot 1) _ _ _ _ _ h, hf, test_stepSlot h hf]
  · exact fun _ => rfl
  · rintro x (_|i)
    · simp [slot, stepSlot, add_assoc]
    · rw [slot,stepSlot,stepSlot,pow_succ',add_assoc x 1 t, mul_add,add_mul]
      ring

lemma small_pair {t : k} {u : List k} {w}
    (hu : Small t u) (hw : ¬Binary w) :
    pair (stepSlot t) (path u) w = 0 := by
  induction u generalizing w with
  | nil => cases w <;> simp_all [Binary,path,pair]
  | cons x u ih =>
    cases w with
    | nil => simp [Binary] at hw
    | cons i w =>
      rw [path,pair]
      by_cases hi : i ≤ 1
      · rw [ih (small_cons.1 hu).2, mul_zero]
        simpa [hi] using hw
      · obtain ⟨i,rfl⟩ : ∃ j, i = j+2 := ⟨i-2, by omega⟩
        have ht := hu.sum
        rw [List.sum_cons] at ht
        rcases ht with e|e <;> simp [e,stepSlot]

lemma eval_zero {t : k} {u : List k} (hu : Small t u) {P : T k ℕ}
    (h : On (fun w => w.length ≤ u.length) P)
    (hf : ∀ t, flow t P = P)
    (hb : ∀ w, Binary w → P w = 0) :
    eval t u P = 0 := by
  rw [eval_power _ _ h hf, ← test_stepSlot (by simpa using h) hf t]
  have hon : On (fun w => ¬Binary w) P := fun _ hn he => hn (hb _ he)
  clear h hf hb
  induction hon using On.induct with
  | word w hw => rw [test_W]; exact small_pair hu hw
  | _ => simp [*]

omit [CharP k 2] in
lemma eval_part (n) (t : k) (u) (P) :
    eval t u (part (fun w => w.length = n) P) =
      if u.length = n then eval t u P else 0 := by
  split
  · subst n
    symm
    rw [← sub_eq_zero, ← map_sub]
    exact test_on _ _ ((on_sub_part _ _).mono (by simpa using fun _ => Ne.symm))
  · exact test_on _ _ ((on_part _ _).mono (by intro _ h; rwa [length_path, h]))

lemma detect [Infinite k] (P : T k ℕ)
    (hw : ∀ u v : List k, u ≠ [] → v ≠ [] →
      shuffleSum (fun w => test power (path w) P) u v = 0)
    (hf : ∀ t, flow t P = P)
    (hb : ∀ w, Binary w → P w = 0) :
    P = 0 := by
  by_contra hn
  obtain ⟨w,hnw,top⟩ := has_max List.length hn
  suffices p : Dry 0 (part (fun v => v.length = w.length) P) by
    exact hnw (by simpa using congrArg (coeff w) p.zero)
  rw [dry_zero_iff]
  constructor
  · simp [hb [] (by simp [Binary])]
  intro t _ u v hu hnu
  by_cases len : u.length + v.length = w.length
  · by_cases e : v = []
    · subst v
      simp only [List.length_nil, Nat.add_zero] at len
      rw [S_right,eval_part,ite_eq_left len]
      exact eval_zero hu (by rw [len]; exact top) hf hb
    rw [← hw _ _ hnu e]
    refine shuffleSum_congr (fun r hr => ?_)
    have lr := (length_of_mem_shuffles hr).trans len
    rw [eval_part,ite_eq_left lr]
    apply eval_power _ _ _ hf
    rw [lr]; exact top
  · refine Eq.trans (shuffleSum_congr (fun r hr => ?_)) (shuffleSum_zero ..)
    rw [eval_part,length_of_mem_shuffles hr,ite_eq_right len]

end Shores

theorem detect_binary {k : Type*} [Field k] [CharP k 2] [Infinite k]
    {P : T k Bool} (hp : IsLie P) (ha : P [false] = 0)
    (hs : Harmonic (gaps P))
    (hb : ∀ w, Binary w → gaps P w = 0) :
    P = 0 := by
  obtain ⟨Q,hQ,rfl⟩ := hp.eliminate ha
  have hz := Shores.detect (gaps (elim Q)) (fun _ _ => path_shuffle hQ)
    (fun t => harmonic_fix t hs hb) hb
  rw [gap_zero hz,map_zero]

end OAI.NumberTheory.Transcendence.MixedTate.EDS.T
