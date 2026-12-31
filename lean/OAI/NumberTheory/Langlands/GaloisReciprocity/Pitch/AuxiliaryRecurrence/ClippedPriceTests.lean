module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Hub
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Frame.Cost
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Frame.CloseOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene.Sound.SceneOps

/-!
# Clipping price tests
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open Filter _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Frame

namespace AuxiliaryRecurrence

open Analysis.Langlands

variable {I : Type} {U : UFrame I} (s : Frame U)
variable {g : I → Geo} {A : I → Alphabet} {κ : I → Type} [∀ i, Fintype (κ i)]

def eval (_s : Frame U) (X : ∀ i, Stage (g i).S (κ i) (A i))
    (a : ∀ i, κ i → (g i).Addr)
    (t : ∀ i, Probe (g i) (A i)) : U.H ℝ :=
  U.cls fun i => (X i).cost (t i).D ((t i).F ∘ a i)

/-- Tests give essentially the same price. -/
def Similar (t t' : ∀ i, Probe (g i) (A i)) : Prop :=
  ∀ {κ : I → Type} [∀ i, Fintype (κ i)] (X : ∀ i, Stage (g i).S (κ i) (A i))
    (a : ∀ i, κ i → (g i).Addr),
    (∀ᶠ i in U.f, (X i).Sound) → s.Sized (fun i => (X i).point) →
    s.CostLE (eval s X a t) (eval s X a t') ∧ s.CostLE (eval s X a t') (eval s X a t)

variable {s}

theorem cap {t : ∀ i, Probe (g i) (A i)} (h : s.Test t) :
    ∃ (r : I → ℝ) (t' : ∀ i, Probe (g i) (A i)),
      Moderate s.M (U.cls r) ∧ (∀ i, 0 ≤ r i) ∧
      (∀ i, (t' i).Ranged (r i)) ∧ Similar s t t' := by
  obtain ⟨r,pr,mr,d⟩ := h.1.obtain_pos
  obtain ⟨q,pq,mq,f⟩ := h.2.obtain_pos
  let t' (i) : Probe (g i) (A i) :=
    ⟨_,clip (r i) (t i).D, fun a => clip (q i) ((t i).F a)⟩
  refine ⟨fun i => r i + q i, t',mr.add mq,fun i => add_nonneg (pr i).le (pq i).le,
    fun i => ⟨widen_sym (clip_range (pr i).le _) (by linarith [pq i]),
      fun _ => widen_sym (clip_range (pq i).le _) (by linarith [pr i])⟩,?_⟩

  intro κ _ X a sound point
  have bc : s.Close (fun i => (X i).base (t i).D) (fun i => (X i).base (t' i).D) :=
    Close.adjoin .rfl d.close_clip
  have bs : s.Sized (fun i => (X i).base (t i).D) := point.adjoin h.1.sized

  have : ∀ i, Nonempty (g i).Addr := fun i => ⟨(g i).C.tag 1⟩
  choose addr mx using fun i => Finite.exists_max (fun a => dist ((t i).F a) ((t' i).F a))
  have dc : s.Close (fun i => (X i).draw ((t i).F ∘ a i))
      (fun i => (X i).draw ((t' i).F ∘ a i)) := by
    apply (f addr).close_clip.of_dist_le
    filter_upwards [sound] with i hi
    exact hi.dist_draw_le _ _ dist_nonneg (fun _ _ => mx i _)
  have ds : s.Sized (fun i => (X i).draw ((t' i).F ∘ a i)) := by
    apply Tame.sized
    refine ⟨q,mq, Soft.of_inRange ?_⟩
    filter_upwards [sound] with i hi
    exact hi.draw_inRange (fun _ => clip_range (pq i).le _)
  exact ⟨(bc.symm.hp dc.symm (bs.close bc) ds).neg,
    (bc.hp dc bs (ds.close dc.symm)).neg⟩

lemma motion_moderate {S : I → Static} {X : ∀ i, Stage (S i) (κ i) (A i)}
    (sound : ∀ᶠ i in U.f, (X i).Sound) (point : s.Sized (fun i => (X i).point))
    {B : I → Alphabet} {D : ∀ i, (S i).Flag (B i)} (hd : s.Tame D)
    (k : ∀ i, κ i → ((A i).prod (B i)).Gate ((A i).prod (B i))) :
    Moderate s.M (U.cls fun i => (X i).motion (D i) (k i)) := by
  have bs : s.Sized (fun i => (X i).base (D i)) := point.adjoin hd.sized
  have asz : s.Sized (fun i => (X i).act (k i) ((X i).base (D i))) := by
    apply Sized.of_le bs.moderate
    ultra [sound] with i hi
    have e := hi.dist_act (k i) ((X i).base (D i)) 0
    rw [hi.act_zero] at e
    exact e.le
  exact bs.hd asz

end AuxiliaryRecurrence
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
