module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Leap

/-!
# Turning one batch at fixed scale
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig

open Tori LatticeModifications.Escape Bands _root_.OAI.NumberTheory.Langlands.Witt Tags.String
open Gauge (Congr)
open MGL Wall Gale TurnPlan
open Classical

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : l.Rig} (c : a.Chroma)

def keyWave (i : a.Key) (j : Fin (a.width i)) := a.octave.batch ⟨i,j⟩

def keyStart (i : a.Key) (j : Fin (a.width i)) := a.octave.start ⟨i,j⟩

def runup (t : ℝ) (i : a.Key) (b n : ℕ) : a.Tuple :=
  a.octave.mid t (interval p) i b n

abbrev deadline (t : ℝ) (i : a.Key) (j : Fin (a.width i)) :=
  runup t i (keyWave i j) (j.val+1)

include c in
lemma Chroma.strong : S.rounds ≤ p.val := by
  have := rounds_cube S c.big
  exact_mod_cast show (S.rounds : ℝ) ≤ p.val from
    (le_self_pow₀ (by exact_mod_cast S.rounds_ge) (by decide : 3 ≠ 0)).trans (by linarith)

lemma keyWave_if (i : a.Key) (j) : keyWave i j = if a.brightKey i then j.val else 0 := rfl

lemma keyStart_if (i : a.Key) (j) : keyStart i j =
    if a.brightKey i then (a.width i - (j.val : ℝ)) / (2*a.width i) else 1/2 := rfl

lemma runup_eq (t) (i : a.Key) (b n j) :
    atPitch (runup t i b n) i j =
      (if b ≤ keyWave i j then keyStart i j * t else t) +
      (if keyWave i j = b ∧ j.val < n then interval p else 0) := by
  simp [runup,keyWave,keyStart,atPitch,mid,pre,octave]

lemma runup_none (t) (i : a.Key) (b n) : runup t i b n none = t := rfl

lemma runup_away (t) (i : a.Key) (b n) :
    ∀ k ≠ i, ∀ j, atPitch (runup t i b n) k j = t := by
  intro k ne j
  simp [runup,atPitch,mid,pre,octave,ne]

lemma runup_here (t) (i : a.Key) (j) :
    atPitch (runup t i (keyWave i j) j.val) i j = keyStart i j * t := by simp [runup_eq]

lemma deadline_here (t) (i : a.Key) (j) :
    atPitch (deadline t i j) i j = keyStart i j * t + interval p := by
  simp [deadline,runup_eq]

variable {i : a.Key} {j : Fin (a.width i)}

lemma deadline_later (t) {k} (h : j < k) :
    atPitch (deadline t i j) i k = keyStart i k * t := by
  have le : keyWave i j ≤ keyWave i k := by
    rw [keyWave_if,keyWave_if]; split; exact h.le; exact le_rfl
  rw [deadline,runup_eq,ite_eq_left le,ite_eq_right (fun e => Nat.not_lt_of_ge h e.2),add_zero]

lemma deadline_low (lo : a.brightKey i = false) (t j k) :
    atPitch (deadline t i j) i k ≤ t/2 + interval p := by
  have := interval_pos p
  simp [deadline,runup_eq,keyWave_if,keyStart_if,lo]
  split <;> linarith

def loud (p : Nat.Primes) (t : ℝ) : Prop := p.val * interval p < t

variable {t : ℝ}

lemma loud.twice (h : loud p t) : interval p ≤ t/2 := by
  rw [le_div_iff₀' (by norm_num)]
  exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast p.prop.two_le)
    (interval_pos p).le) h.le

lemma loud.pos (h : loud p t) : 0 < t :=
  (mul_pos (by exact_mod_cast p.prop.pos) (interval_pos p)).trans h

lemma keyStart_max (i : a.Key) (j) : keyStart i j ≤ 1/2 := a.octave.high _

lemma keyStart_min (i : a.Key) (j) : 1 ≤ S.rounds * keyStart i j := a.octave.low _

lemma keyStart_pos (i : a.Key) (j) : 0 < keyStart i j :=
  pos_of_mul_pos_right (zero_lt_one.trans_le (keyStart_min i j)) S.rounds_pos.le

include c in
lemma onset_lower (ht : 0 ≤ t) (i : a.Key) (j) :
    t / p.val ≤ keyStart i j * t := by
  rw [div_le_iff₀' (by exact_mod_cast p.prop.pos),← mul_assoc]
  exact le_mul_of_one_le_left ht ((keyStart_min i j).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast c.strong) (keyStart_pos i j).le))

include c in
lemma mono_runup (ht : loud p t) (i : a.Key) (b n) : Mono t i (runup t i b n) := by
  have le : t/p.val ≤ t := div_le_self ht.pos.le (by exact_mod_cast p.prop.one_lt.le)
  have both (j) :
      t/p.val ≤ atPitch (runup t i b n) i j ∧ atPitch (runup t i b n) i j ≤ t := by
    have := mul_le_mul_of_nonneg_right (keyStart_max i j) ht.pos.le
    have := onset_lower c ht.pos.le i j
    rw [runup_eq]
    split
    · split <;> constructor <;> linarith [ht.twice,interval_pos p]
    · next no =>
        rw [ite_eq_right (fun e => no e.1.ge),add_zero]
        exact ⟨le,le_rfl⟩
  have all (m) : t/p.val ≤ runup t i b n m ∧ runup t i b n m ≤ t := by
    match m with
    | none => exact ⟨le,le_rfl⟩
    | some ⟨k,j⟩ =>
      by_cases e : k = i
      · subst k; exact both j
      · change t/p.val ≤ atPitch (runup t i b n) k j ∧ atPitch (runup t i b n) k j ≤ t
        rw [runup_away _ _ _ _ _ e]; exact ⟨le,le_rfl⟩
  exact ⟨ht.pos,fun _ => (all _).1,fun _ => (all _).2,runup_away _ _ _ _⟩

lemma Mono.back {d : a.Tuple} (h : Mono t i d) (ht : loud p t) : Pos (backbeat d) :=
  fun n => sub_pos.mpr (((lt_div_iff₀' (by exact_mod_cast p.prop.pos)).mpr ht).trans_le (h.lower n))

lemma runup_mono (t) (i : a.Key) (b n) : runup t i b n ≤ runup t i b (n+1) := by
  rintro (_ | x)
  · exact le_rfl
  simp only [runup,mid,add_le_add_iff_left]
  split
  · next h =>
      rw [ite_eq_left ⟨h.1,h.2.1,h.2.2.trans (Nat.lt_succ_self _)⟩]
  · split; exact (interval_pos p).le; exact le_rfl

lemma runup_flat (t) {b n}
    (h : ¬ ∃ j, keyWave i j = b ∧ j.val = n) :
    runup t i b (n+1) = runup t i b n := by
  funext m
  match m with
  | none => rfl
  | some ⟨k,j⟩ =>
    change atPitch (runup t i b (n+1)) k j = atPitch (runup t i b n) k j
    by_cases e : k = i
    · subst k
      have : ¬(keyWave i j = b ∧ j.val = n) := fun g => h ⟨_,g⟩
      rw [runup_eq,runup_eq]
      congr 1
      split_ifs <;> first | rfl | omega
    · rw [runup_away _ _ _ _ _ e,runup_away _ _ _ _ _ e]

include c in
lemma leap_runup (ht : loud p t) (i : a.Key) (j) :
    Leap t i j (runup t i (keyWave i j) j.val) (deadline t i j) where
  pre := mono_runup c ht _ _ _
  after := mono_runup c ht _ _ _
  low := (mono_runup c ht _ _ _).back ht
  rise := runup_mono _ _ _ _
  jump := by rw [deadline_here,runup_here]
  other k ne := by
    rw [deadline,runup_eq,runup_eq]
    simp only [add_le_add_iff_left]
    split_ifs <;> first | exact le_rfl | omega
  tail k h := by
    rw [deadline_later _ h,runup_here]
    apply mul_le_mul_of_nonneg_right _ ht.pos.le
    rw [keyStart_if,keyStart_if]
    split
    · gcongr; exact h.le
    · exact le_rfl

namespace Chroma

def Hit (t : ℝ) (i : a.Key) (j : Fin (a.width i)) : Prop :=
  ∃ n : ℕ, keyStart i j * t = n * interval p ∧
    c.Sings t i (deadline t i j) (c.base i ^ j.val * c.tone ^ n)

def Bar (t : ℝ) (i : a.Key) (b : ℕ) : Prop :=
  loud p t ∧ c.Pure t i ∧ ∀ j, keyWave i j = b → c.Hit t i j

def PlaysBars : Prop :=
  ∀ i b (s : ℝ), ∃ t ≥ s, c.Bar t i b

variable {c}

lemma Hit.rings (h : c.Hit t i j) :
    c.Rings t i j (runup t i (keyWave i j) j.val) (deadline t i j) := by
  rw [Rings,runup_here]; exact h

lemma Bar.turn {b} (h : c.Bar t i b) (g : a.Stage) (hz : TagSynch t g.z c.z) :
    a.octave.Turn (p.val - 1) (g.score c) t i b := by
  obtain ⟨ht,pure,hits⟩ := h
  refine ⟨interval p, interval_pos p,lt_of_le_of_lt ?_ ht,ht.twice,fun n _ => ?_⟩
  · rw [octave_K]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast c.strong) (interval_pos p).le
  change (p.val - 1) * (g.score c (runup t i b (n+1)) - g.score c (runup t i b n)) ≤
      g.score c (runup t i b n) - g.score c (backbeat (runup t i b n))
  by_cases step : ∃ j, keyWave i j = b ∧ j.val = n
  · obtain ⟨j,rfl,rfl⟩ := step
    exact g.ring_le hz (leap_runup c ht i j) pure (hits _ rfl).rings
  · rw [runup_flat _ step,sub_self,mul_zero,sub_nonneg]
    exact g.mono c ((mono_runup c ht ..).back ht)
      (fun _ => sub_le_self _ (interval_pos p).le)

end Chroma
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig
