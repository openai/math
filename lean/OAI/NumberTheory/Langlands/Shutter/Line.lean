module

public import OAI.NumberTheory.Langlands.Shutter.Strip
public import OAI.NumberTheory.Langlands.Shutter.Basic

/-! Increasing shutter family on a strip. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Shutter

variable {C : Ac} [Abel C] {X : C}

structure Line (X : C) (span : Strip) where
  pre : ℝ → Shutter X
  mono : Monotone pre
  bot : pre span.lo = ⊥
  top : pre span.hi = ⊤

namespace Line

variable {s : Strip} (f : Line X s) {u v : Strip}

attribute [simp] bot top

lemma compat (x y) : (f.pre x).Compat (f.pre y) :=
  (le_total x y).elim (fun h => compat_of_le (f.mono h))
    (fun h => (compat_of_le (f.mono h)).symm)

def bin (u : Strip) := (f.compat u.hi u.lo).compl_right.both

lemma bin_lit (u) : (f.bin u).lit = (f.pre u.hi).lit ⊓ (f.pre u.lo).dim := rfl

lemma bin_dim (u) : (f.bin u).dim = (f.pre u.hi).dim ⊔ (f.pre u.lo).lit := rfl

@[simp] lemma bin_full : f.bin s = ⊤ := Shutter.ext (by simp [bin_lit]) (by simp [bin_dim])

lemma keeps {U} (h : ∀ x, (f.pre x).Keeps U) (u) : (f.bin u).Keeps U :=
  Compat.both_keeps _ (h _) (h _).compl

lemma bin_compat {a} (h : ∀ x, (f.pre x).Compat a) (u) : (f.bin u).Compat a :=
  Compat.both_compat _ (h _) (h _).compl_left

lemma bin_compat_pre (u x) : (f.bin u).Compat (f.pre x) :=
  f.bin_compat (fun y => f.compat y x) u

lemma bin_compat_bin (u v) : (f.bin u).Compat (f.bin v) :=
  f.bin_compat (fun x => (f.bin_compat_pre v x).symm) _

lemma bin_mono : Monotone f.bin :=
 fun _ _ h => ⟨inf_le_inf (f.mono h.2).1 (f.mono h.1).2,
   sup_le_sup (f.mono h.2).2 (f.mono h.1).1⟩

lemma bin_hi (u) : (f.bin u).lit ≤ (f.pre u.hi).lit := inf_le_left
lemma bin_lo (u) : (f.bin u).lit ≤ (f.pre u.lo).dim := inf_le_right

lemma bin_left (u : Strip) :
    (f.bin u.left).lit = (f.pre u.mid).lit ⊓ (f.bin u).lit := by
  rw [bin_lit,bin_lit,← inf_assoc,inf_eq_left.mpr (f.mono u.mid_hi).1]
  rfl

lemma bin_right (u : Strip) :
    (f.bin u.right).lit = (f.pre u.mid).dim ⊓ (f.bin u).lit := by
  rw [bin_lit,bin_lit,inf_left_comm,inf_eq_left.mpr (f.mono u.lo_mid).2]
  rfl

lemma narrow_inf {ε} (he : 0 < ε) {U V : Sb X} (hU : ∀ x, (f.pre x).Keeps U) {u : Strip}
    (h : ∀ t, t ≤ u → t.width < ε → (f.bin t).lit ⊓ U ≤ V) :
    (f.bin u).lit ⊓ U ≤ V := by
  refine u.bisect he (fun t _ => (f.bin t).lit ⊓ U ≤ V) h ?_
  intro t _ hl hr
  rw [bin_left,inf_assoc] at hl
  rw [bin_right,inf_assoc] at hr
  rw [← ((f.bin_compat_pre t t.mid).symm.1.inf (hU _)).split]
  exact sup_le hl hr

lemma narrow {ε} (he : 0 < ε) {U V : Sb X} (hU : ∀ x, (f.pre x).Keeps U)
    (h : ∀ t, t ≤ s → t.width < ε → (f.bin t).lit ⊓ U ≤ V) : U ≤ V := by
  simpa using f.narrow_inf he hU h

lemma bot_of {x} (hx : x ≤ s.lo) : f.pre x = ⊥ := le_bot_iff.mp ((f.mono hx).trans f.bot.le)

lemma top_of {x} (hx : s.hi ≤ x) : f.pre x = ⊤ := top_le_iff.mp (f.top.ge.trans (f.mono hx))

end OAI.NumberTheory.Langlands.Shutter.Line
