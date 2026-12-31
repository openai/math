module

public import OAI.NumberTheory.Langlands.Recording.Layers.LayersPoset
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Intertwiners and comparison isomorphisms
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Recording.Layers

open scoped Ac

variable {C : Ac} {X Y Z : C} {L : Type}

def Compatible (P : Layers X L) (Q : Layers Y L) (f : Mor X Y)
    (g : ∀ l, Mor (P.obj l) (Q.obj l)) : Prop :=
  ∀ l, ∃ h : Mor (P.source l) (Q.source l),
    P.inc l ≫ₐ f = h ≫ₐ Q.inc l ∧ P.read l ≫ₐ g l = h ≫ₐ Q.read l

/-- A levelwise isomorphism. -/
def Link (P : Layers X L) (Q : Layers Y L) (f : IsoA X Y)
    (g : ∀ l, IsoA (P.obj l) (Q.obj l)) : Prop :=
  ∀ l, ∃ h : IsoA (P.source l) (Q.source l),
    P.inc l ≫ₐ f.hom = h.hom ≫ₐ Q.inc l ∧
    P.read l ≫ₐ (g l).hom = h.hom ≫ₐ Q.read l

variable {P : Layers X L} {Q : Layers Y L}

namespace Link

variable {f : IsoA X Y} {g : ∀ l, IsoA (P.obj l) (Q.obj l)}

lemma symm (h : P.Link Q f g) : Q.Link P f.symm (fun l => (g l).symm) := by
  intro l
  obtain ⟨u, hi, hr⟩ := h l
  refine ⟨u.symm, ?_, ?_⟩
  · apply u.hom_isIso.cancel_left.mp
    rw [← Mor.seq_assoc, ← hi, Mor.seq_assoc, ← Mor.seq_assoc u.hom]
    simp
  · apply u.hom_isIso.cancel_left.mp
    rw [← Mor.seq_assoc, ← hr, Mor.seq_assoc, ← Mor.seq_assoc u.hom]
    simp

lemma trans {R : Layers Z L} {f' : IsoA Y Z} {g' : ∀ l, IsoA (Q.obj l) (R.obj l)}
    (h : P.Link Q f g) (h' : Q.Link R f' g') :
    P.Link R (f.trans f') (fun l => (g l).trans (g' l)) := by
  intro l
  obtain ⟨u, hi, hr⟩ := h l
  obtain ⟨v, hi', hr'⟩ := h' l
  refine ⟨u.trans v, ?_, ?_⟩
  · rw [IsoA.trans_hom, IsoA.trans_hom, ← Mor.seq_assoc, hi,
      Mor.seq_assoc, Mor.seq_assoc, hi']
  · rw [IsoA.trans_hom, IsoA.trans_hom, ← Mor.seq_assoc, hr,
      Mor.seq_assoc, Mor.seq_assoc, hr']

lemma compatible (h : P.Link Q f g) :
    P.Compatible Q f.hom (fun l => (g l).hom) :=
  fun l => (h l).imp' IsoA.hom (fun _ => id)

end Link

variable [Abel C] [Finite L]

namespace Compatible

variable {f : Mor X Y} {g : ∀ l, Mor (P.obj l) (Q.obj l)}

lemma span (h : P.Compatible Q f g) (s : Set L) :
    f.push (P.span s) ≤ Q.span s := by
  rw [Mor.push_le_iff, span_le]
  intro l hl
  obtain ⟨u, hi, -⟩ := h l
  rw [← Mor.push_le_iff, ← Mor.range_seq, hi, Mor.range_seq]
  exact (Mor.push_le_range ..).trans ((Q.span_le ..).mp le_rfl l hl)

lemma cut [LinearOrder L] (h : P.Compatible Q f g) (l : L)
    {S : Sb X} {T : Sb Y} (hle : f.push S ≤ T) :
    (g l).push (P.cut l S) ≤ Q.cut l T := by
  obtain ⟨u, hi, hr⟩ := h l
  rw [Layers.cut, ← Mor.seq_push, hr, Mor.seq_push]
  apply Mor.push_mono
  rw [Mor.push_le_iff, ← Mor.seq_pull, ← hi, Mor.seq_pull]
  apply Mor.pull_mono
  rw [← Mor.push_le_iff, Mor.push_sup]
  exact sup_le_sup hle (h.span _)

end Compatible

namespace Link

variable {f : IsoA X Y} {g : ∀ l, IsoA (P.obj l) (Q.obj l)}

lemma span (h : P.Link Q f g) (s : Set L) :
    f.hom.push (P.span s) = Q.span s := by
  refine le_antisymm (h.compatible.span _) ?_
  rw [f.push_eq_pull, ← Mor.push_le_iff]
  exact h.symm.compatible.span _

lemma cut [LinearOrder L] (h : P.Link Q f g) (l : L) (S : Sb X) :
    (g l).hom.push (P.cut l S) = Q.cut l (f.hom.push S) := by
  refine le_antisymm (h.compatible.cut _ le_rfl) ?_
  rw [(g l).push_eq_pull, ← Mor.push_le_iff]
  exact h.symm.compatible.cut _ (by simp [← Mor.seq_push])

lemma adapted [PartialOrder L] (h : P.Link Q f g) (hp : P.Adapted) : Q.Adapted where
  top := by rw [← h.span, hp.top, Mor.push_top, f.hom_epic.range]
  epic l := by
    obtain ⟨u,-,hr⟩ := h l
    have := (hp.epic l).seq (g l).hom_epic
    rw [hr] at this
    exact Mor.Epic.of_seq this
  early l := by
    obtain ⟨u,hi,hr⟩ := h l
    rw [← u.hom_epic.pull_le_pull, ← Mor.ker_seq, ← hr, (g l).hom_monic.ker_seq,
      ← Mor.seq_pull, ← hi, Mor.seq_pull, ← h.span, f.hom_monic.pull_push]
    exact hp.early _
  late l := by
    obtain ⟨u,hi,hr⟩ := h l
    rw [← u.hom_epic.pull_le_pull, ← Mor.ker_seq, ← hr, (g l).hom_monic.ker_seq,
      ← Mor.seq_pull, ← hi, Mor.seq_pull, ← h.span, f.hom_monic.pull_push]
    exact hp.late _

lemma valid [LinearOrder L] (h : P.Link Q f g) (hp : P.Valid) : Q.Valid :=
  (h.adapted hp.adapted).valid

end Link

end OAI.NumberTheory.Langlands.Recording.Layers
