module

public import OAI.NumberTheory.Langlands.WireSys.Amplifier.LiftAmp
import OAI.NumberTheory.Langlands.PackOn.Install

/-!
# Moving the dials of a full amplifier

Movement action by embeddings, with support control. The family
of charts need not have unique representatives.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.Amplifier

open scoped Ac

variable {N : Ac} [Tensor N] {P Q : WireSys N} {S : Store} {B : ChartBook S}
    {K : PackOn B N} {A : P.Amplifier K Q} (a : A.Full) {X : N}

include a in
private theorem exists_slide (m : S.Move) :
    ∃ e : Q.Emb Q, ∀ {i j}, ∀ (h : B.Sends m i j) {X} (p : P.pred (K.bat i ⊗ₒ X)),
      e (A.close i p) = A.close j (K.relocate P h p) := by
  choose t ht using fun i => B.exists_sends m i
  let D : P.Amplifier K Q := {
    small := A.small
    base := A.base
    hide i := (A.hide (t i)).comp (K.relocateEmb P A.small (ht i))
    hide_install := by
      intro i j k s X p
      change A.close _ (K.relocate P (ht k) (K.install _ _ _)) = _
      rw [K.relocate_install P s (ht i) (ht j) (ht k) p, close_install]
      rfl
    hide_lcyl := by
      intro i X p
      change A.close _ (K.relocate P (ht i) (P.ten.lcyl _ p)) = _
      rw [K.relocate_lcyl, close_lcyl]
  }
  refine ⟨a.lift D, ?_⟩
  intro i j h X p
  rw [← A.close_install (B.split_left i) p, a.lift_close]
  change A.close _ (K.relocate P (ht i) (K.install _ _ _)) = _
  rw [K.relocate_install P (B.split_left i) (B.sends_empty m) h (ht i) p,
    A.close_install]

public section

def Full.slide (m : S.Move) : Q.Emb Q :=
  (exists_slide a m).choose

namespace Full

include a

theorem slide_close {m i j} (h : B.Sends m i j) (p : P.pred (K.bat i ⊗ₒ X)) :
    a.slide m (A.close i p) = A.close j (K.relocate P h p) :=
  (exists_slide a m).choose_spec h p

theorem slide_base (m) (p : P.pred X) :
    a.slide m (A.base p) = A.base p := by
  rw [← A.close_lcyl B.empty, a.slide_close (B.sends_empty _), K.relocate_lcyl]

theorem slide_one (p : Q.pred X) : a.slide 1 p = p := by
  obtain ⟨i, p, rfl⟩ := a p
  rw [a.slide_close (B.sends_one i), K.relocate_one]

theorem slide_mul (m n) (p : Q.pred X) :
    a.slide (m*n) p = a.slide m (a.slide n p) := by
  obtain ⟨i, p, rfl⟩ := a p
  obtain ⟨j, hj⟩ := B.exists_sends n i
  obtain ⟨k, hk⟩ := B.exists_sends m j
  rw [a.slide_close hj, a.slide_close hk, K.relocate_relocate,
    a.slide_close (B.sends_mul hj hk)]

theorem slide_agree (i) (p : P.pred (K.bat i ⊗ₒ X))
    {m n} (e : S.Agree (B.loc i) m n) :
    a.slide m (A.close i p) = a.slide n (A.close i p) := by
  obtain ⟨j, hj⟩ := B.exists_sends n i
  have h : B.Sends m i j := (e _ le_rfl).trans hj
  rw [a.slide_close h, a.slide_close hj, K.relocate_agree P h hj e]

@[expose] def storage (X) : Storage S (Q.pred X) where
  move m p := a.slide m p
  move_one := a.slide_one
  move_mul := a.slide_mul
  exists_tiny' q := by
    obtain ⟨i, p, rfl⟩ := a q
    exact ⟨_, B.tiny i, fun e => a.slide_agree i p e⟩

theorem dances : A.Dances (.id S) a.storage where
  support i p := by intro m n e; exact a.slide_agree i p e
  equiv := fun h _ p => a.slide_close h p

end Full
end
end OAI.NumberTheory.Langlands.WireSys.Amplifier
