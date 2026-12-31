module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Tape.Weave

/-! Taping widths through a split. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open scoped Ac
set_option autoImplicit false

variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
variable {X Y : C} {u : Mor Y X} {v : Mor X Y}


namespace Tape
variable {ι : Type}

structure Splice (A : Tape ι X) (L H : Tape ι Y) (u : Mor Y X) (v : Mor X Y) : Prop where
  lo : L.routes A id (fun _ => u)
  hi : ∃ f : ι → Mor H.src X, A.has f ∧ ∀ i, f i ≫ₐ v = H.val i

private def mark (A : Tape ι X) (U : Sb X) := ⨅ i, (A.val i).pull U

def score (A : Tape ι X) (U : Sb X) := (A.tests id (fun _ => U)).mass

private lemma mark_mono (A : Tape ι X) : Monotone (mark A) :=
  fun _ _ h => iInf_mono (fun _ => Mor.pull_mono _ h)

@[simp] lemma score_top (A : Tape ι X) : A.score ⊤ = A.mass := by
  change rk (mark A ⊤) = _
  simp [mark,mass]


@[simp] lemma score_bot (A : Tape ι X) : A.score ⊥ = 0 := by
  have m : mark A ⊥ = ⊥ :=
    bot_unique (fun y hy => Sb.mem_bot.mpr (A.read_injective (by
      rw [read_zero]
      exact funext fun i => Sb.mem_bot.mp ((iInf_le (fun i => (A.val i).pull ⊥) i) hy))))
  change rk (mark A ⊥) = _
  rw [m,Sb.rk_bot]

variable {A : Tape ι X} {L H : Tape ι Y}

private lemma score_gap (m : Sb Y → Sb X) (hm : Monotone m)
    (f : Mor L.src A.src)
    (hf : ∀ S, f.pull (mark A (m S)) = mark L S) {S T} (h : S ≤ T) :
    L.score T - L.score S ≤ A.score (m T) - A.score (m S) := by
  have := f.gap_pull (mark A (m T)) (mark A (m S))
  rw [hf,hf,gap,gap,inf_eq_right.mpr (mark_mono _ h),
    inf_eq_right.mpr (mark_mono _ (hm h))] at this
  exact this

namespace Splice

variable (h : A.Splice L H u v)
include h

lemma lo_gap (hu : u.Monic) {S T} (hle : S ≤ T) :
    L.score T - L.score S ≤ A.score (u.push T) - A.score (u.push S) := by
  refine score_gap _ u.push_mono h.lo.enc (fun S => ?_) hle
  simp [mark,h.lo.enc.gc.u_iInf,← Mor.seq_pull]
  simp [Mor.seq_pull,hu.pull_push]


lemma hi_gap {S T} (hle : S ≤ T) :
    H.score T - H.score S ≤ A.score (v.pull T) - A.score (v.pull S) := by
  obtain ⟨_,hf,hv⟩ := h.hi
  obtain ⟨f,rfl⟩ := hf.lift
  refine score_gap _ v.pull_mono f (fun S => ?_) hle
  simp [mark,f.gc.u_iInf,← Mor.seq_pull,← Mor.seq_assoc,hv]

lemma score (seq : ShortExactA u v) (hm : L.mass + H.mass = A.mass) (U V) :
    A.score (u.push U) = L.score U ∧ A.score (v.pull V) = L.mass + H.score V := by
  have h₁ := h.lo_gap seq.1 (bot_le (a:=U))
  have h₂ := h.lo_gap seq.1 (le_top (a:=U))
  have h₃ := h.hi_gap (bot_le (a:=V))
  have h₄ := h.hi_gap (le_top (a:=V))
  simp [seq.2.range] at h₁ h₂ h₃ h₄
  constructor <;> linarith

omit h [Measured C] [LengthComplete C] in
lemma weave {β γ : Type} {lo : β → ι → Mor Y Y} {hi : γ → ι → Mor Y Y}
    (hw : L.Weave lo) (hw' : H.Weave hi)
    (hl : ∀ b, A.has (fun i => lo b i ≫ₐ u))
    (hh : ∀ c, ∃ f, A.has f ∧ ∀ i, f i ≫ₐ v = hi c i) : A.Splice L H u v := by
  refine ⟨hw.routes hl,?_⟩
  choose f hf hv using hh
  obtain ⟨_,_,b,a,ha⟩ := hw'.all
  exact ⟨_,has_sum (s:=Finset.univ) (fun j _ => (hf (b j)).comp (a j)), by simp [Mor.sum_seq,hv,ha]⟩

end Splice

end Tape

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
