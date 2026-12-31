module

public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Arrows injective on an interval
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Mor

open scoped Ac

variable {C : Ac} [Abel C] {X Y : C}

def MonicOn (f : Mor X Y) (A : Sb X) : Prop := Disjoint A f.ker

namespace MonicOn

variable {f : Mor X Y} {A B D : Sb X}

theorem disjoint (h : f.MonicOn A) : Disjoint A f.ker := h

theorem mono (h : f.MonicOn A) (hle : B ≤ A) : f.MonicOn B :=
  h.disjoint.mono_left hle

theorem pull_push (h : f.MonicOn A) (hle : B ≤ A) : f.pull (f.push B) ⊓ A = B := by
  rw [Mor.pull_push, sup_inf_assoc_of_le _ hle, h.disjoint.symm.eq_bot, sup_bot_eq]

theorem push_le_push (h : f.MonicOn A) (hb : B ≤ A) (hd : D ≤ A) :
    f.push B ≤ f.push D ↔ B ≤ D :=
  ⟨fun H => (le_inf (Mor.push_le_iff.mp H) hb).trans (h.pull_push hd).le, fun H => f.push_mono H⟩

theorem injective (h : f.MonicOn A) (hb : B ≤ A) (hd : D ≤ A)
    (he : f.push B = f.push D) : B = D :=
  le_antisymm ((h.push_le_push hb hd).mp he.le) ((h.push_le_push hd hb).mp he.ge)

theorem push_inf (h : f.MonicOn A) (hb : B ≤ A) (hd : D ≤ A) :
    f.push (B ⊓ D) = f.push B ⊓ f.push D := by
  rw [← push_inf_pull, ← inf_eq_left.mpr hb, inf_assoc _ _ (f.pull _), inf_comm A (f.pull _),
    h.pull_push hd]
  rw [inf_eq_left.mpr hb]

theorem push_disjoint (h : f.MonicOn A) (hb : B ≤ A) (hd : D ≤ A) (hbd : Disjoint B D) :
    Disjoint (f.push B) (f.push D) := by
  rw [disjoint_iff, ← h.push_inf hb hd, hbd.eq_bot, push_bot]

end MonicOn

theorem lift_sub (f : Mor X Y) {A : Sb X} {S : Sb Y} (h : S ≤ f.push A) :
    ∃ B ≤ A, f.push B = S :=
  ⟨A ⊓ f.pull S, inf_le_left, (push_inf_pull ..).trans (inf_eq_right.mpr h)⟩

variable [Measured C] {f : Mor X Y} {A B D : Sb X}

theorem monicOn_iff_rk : f.MonicOn A ↔ rk (f.push A) = rk A := by
  have h : rk (f.push A) + rk (A ⊓ f.ker) = rk A := (len C).sb_push_add f A
  constructor
  · intro ha
    rwa [ha.disjoint.eq_bot, Sb.rk_bot, add_zero] at h
  · intro he
    rw [he, add_eq_left] at h
    exact disjoint_iff.mpr (eq_of_le_of_rk_ge bot_le (by rw [h, Sb.rk_bot])).symm

theorem MonicOn.rk_push (h : f.MonicOn A) : rk (f.push A) = rk A :=
  monicOn_iff_rk.mp h

theorem MonicOn.gap_push (h : f.MonicOn A) (hb : B ≤ A) (hd : D ≤ A) :
    gap (f.push B) (f.push D) = gap B D := by
  rw [gap_eq, gap_eq, ← push_sup, (h.mono (sup_le hb hd)).rk_push, (h.mono hd).rk_push]

theorem MonicOn.dist_push (h : f.MonicOn A) (hb : B ≤ A) (hd : D ≤ A) :
    dist (f.push B) (f.push D) = dist B D :=
  congrArg₂ (· + ·) (h.gap_push hb hd) (h.gap_push hd hb)

theorem MonicOn.seq {Z : C} {g : Mor Y Z} (h : f.MonicOn A) (hg : g.MonicOn (f.push A)) :
    (f ≫ₐ g).MonicOn A := by
  rw [monicOn_iff_rk, seq_push, hg.rk_push, h.rk_push]

end OAI.NumberTheory.Langlands.Mor
