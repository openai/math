module

public import OAI.NumberTheory.Langlands.RankSpan
public import OAI.NumberTheory.Langlands.RankHomScore
public import OAI.NumberTheory.Langlands.Prism.Prism
import OAI.NumberTheory.Langlands.Prism.PrismLayer
import OAI.NumberTheory.Langlands.PrismScore

/-!
# Prism shared along a trimming span
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.RankSpan

variable {M N X : Type}
    [CompleteLattice M] [Ranked M] [CompleteLattice N] [Ranked N]
    [Lattice X] [Ranked X] [BT X] {o : X}
    (s : RankSpan M N) (P : Prism M o) (Q : Prism N o)

def Focused : Prop :=
  ∀ w x, P.rect w (s.src x) = Q.rect w (s.dst x)

variable {s P Q}

theorem Focused.strip (h : s.Focused P Q) (a b x) :
    P.strip a b (s.src x) = Q.strip a b (s.dst x) := by
  simp only [Prism.strip, h _ _]

variable [CutOK M] [CutOK N] [RankCC X]

theorem Focused.send (h : s.Focused P Q)
    {z : Score s.Mid} (hb : (s.src.mapScore z).Bounded) :
    Q.send (s.dst.mapScore z) = P.send (s.src.mapScore z) := by
  apply Prism.Sends.send_eq
  intro a
  simp only [RankHom.ge_mapScore, ← h.strip]
  exact P.sends_bounded hb a

theorem Focused.bill (h : s.Focused P Q)
    {z : Score s.Mid} (hb : (s.src.mapScore z).Bounded) (x) :
    Q.J (.ind (s.dst x)) (Q.send (s.dst.mapScore z)) =
      P.J (.ind (s.src x)) (P.send (s.src.mapScore z)) := by
  rw [h.send hb]
  have hs := P.sends_bounded hb
  obtain ⟨a,b,ha,hb⟩ := hb
  have hb' := hb.trans (Score.constant_mono (le_max_right a b))
  have lo := (P.sends_constant _).mono hs ha
  have hi := hs.mono (P.sends_constant _) hb'
  rw [Q.J_ind (le_max_left ..) lo hi, P.J_ind (le_max_left ..) lo hi,
    Q.fee_evaluate, P.fee_evaluate, h.strip]
  simp

end OAI.NumberTheory.Langlands.RankSpan
