module

public import OAI.NumberTheory.Langlands.FlagOps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Screen.Adjoin
public import OAI.NumberTheory.Langlands.IndepPair
public import Mathlib.MeasureTheory.Measure.Prod
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.ScoreTensorSpace

/-!
# Tensor extension on screens

`X.adjoin` tensors a flag on X with fresh static data. To tensor two
static flags use `S.screen.adjoin`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

variable {S : Static} {A B C A' B' : Alphabet}

namespace Static

@[simp] theorem play_screen (D : S.Flag A) : S.screen.play D = D := rfl

end Static

namespace Screen

variable (X : Screen S) (F G : X.Flag A) (D E : S.Flag B)

/-- Apart ports give independent registers. -/
def registers {f : Port A C} {g : Port B C} (h : f.Apart g) :
    IndepPair (X.Cut A) (S.Cut B) (X.Cut C) where
  left := (X.pushHom f).toBoundedLatticeHom
  right := ((X.pushHom g).comp (X.stHom B)).toBoundedLatticeHom
  rk_inf := X.indep h

theorem adjoin_add :
    X.adjoin (F + G) (D + E) = X.adjoin F D + X.adjoin G E :=
  (X.registers (Port.apart A B)).tensor2_add F D G E

theorem adjoin_scale (c : ℝ) :
    X.adjoin (F.scale c) (D.scale c) = (X.adjoin F D).scale c :=
  (X.registers (Port.apart A B)).tensor2_scale F D c

@[simp] theorem adjoin_zero : X.adjoin F (0 : S.Flag B) = X.run (.left A B) F :=
  (X.registers (Port.apart A B)).tensor2_zero F

@[simp] theorem zero_adjoin : X.adjoin (0 : X.Flag A) D = X.run (.right A B) (X.play D) :=
  (X.registers (Port.apart A B)).zero_tensor2 D

theorem adjoin_mono {F G : X.Flag A} {D E : S.Flag B} (h : F ≤ G) (k : D ≤ E) :
    X.adjoin F D ≤ X.adjoin G E :=
  (X.registers (Port.apart A B)).tensor2_mono h k

theorem adjoin_inRange {F : X.Flag A} {D : S.Flag B} {a b c d : ℝ}
    (hf : F.InRange a b) (hd : D.InRange c d) :
    (X.adjoin F D).InRange (a+c) (b+d) :=
  hf.tensor (X.registers (Port.apart A B)) hd

theorem adjoin_bounded {F : X.Flag A} {D : S.Flag B} (hf : F.Bounded) (hd : D.Bounded) :
    (X.adjoin F D).Bounded :=
  hf.tensor (X.registers (Port.apart A B)) hd

@[simp] theorem adjoin_le_adjoin : X.adjoin F D ≤ X.adjoin G D ↔ F ≤ G :=
  (X.registers (Port.apart A B)).tensor_le_tensor_left_iff F D G (by simp)

theorem law_adjoin :
    (X.adjoin F D).law = (F.law.prod D.law).map (fun p => p.1 + p.2) :=
  (X.registers (Port.apart A B)).law_tensor F D

theorem pairLaw_adjoin :
    (X.adjoin F D).pairLaw (X.adjoin G E) =
      ((F.pairLaw G).prod (D.pairLaw E)).map (fun p => p.1 + p.2) :=
  (X.registers (Port.apart A B)).pairLaw_tensor F D G E

theorem sqrt_rank : Real.sqrt X.rank = X.rank := by
  rcases X.rank_spec with h|h <;> simp [h]

@[simp] theorem d1_adjoin_left : (X.adjoin F D).d1 (X.adjoin G D) = F.d1 G := by
  simpa only [Rack.rk_top, Static.rank_eq, one_mul] using!
    (X.registers (Port.apart A B)).d1_tensor_left F D G

@[simp] theorem d1_adjoin_right :
    (X.adjoin F D).d1 (X.adjoin F E) = X.rank * D.d1 E := by
  simpa only [Rack.rk_top] using! (X.registers (Port.apart A B)).d1_tensor_right F D E

@[simp] theorem dist_adjoin_left : dist (X.adjoin F D) (X.adjoin G D) = dist F G := by
  simpa only [Rack.rk_top, Static.rank_eq, Real.sqrt_one, one_mul] using!
    (X.registers (Port.apart A B)).dist_tensor2_left F D G

@[simp] theorem dist_adjoin_right :
    dist (X.adjoin F D) (X.adjoin F E) = X.rank * dist D E := by
  simpa only [Rack.rk_top, X.sqrt_rank] using!
    (X.registers (Port.apart A B)).dist_tensor2_right F D E

theorem run_adjoin {f : Port A C} {g : Port B C} (h : f.Apart g) :
    X.run h.pair (X.adjoin F D) = X.run f F + X.run g (X.play D) := by
  rw [adjoin, Rack.run_add, ← Rack.run_trans, ← Rack.run_trans,
    h.left_pair, h.right_pair]

theorem run_prod_adjoin (p : Port A A') (q : Port B B') :
    X.run (p.prod q) (X.adjoin F D) = X.adjoin (X.run p F) (S.run q D) := by
  unfold adjoin
  simp only [Rack.run_add, ← Rack.run_trans, Port.left_prod, Port.right_prod,
    play_run]

@[simp] theorem play_adjoin (D : S.Flag A) (E : S.Flag B) :
    X.play (S.screen.adjoin D E) = X.adjoin (X.play D) E := by
  change X.play (S.run _ _ + S.run _ E) = _
  rw [play_add, play_run, play_run]
  rfl

private theorem zero_add_flag {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    (F : Score2 L) : 0 + F = F ∧ F + 0 = F :=
  ⟨Score2.toScore_injective (zero_add F.toScore), Score2.toScore_injective (add_zero F.toScore)⟩

theorem adjoin_add_left :
    X.adjoin (F + G) D = X.adjoin F D + X.run (.left A B) G := by
  simpa only [(zero_add_flag D).2, adjoin_zero] using X.adjoin_add F G D 0

theorem adjoin_add_right :
    X.adjoin F (D + E) = X.adjoin F D + X.run (.right A B) (X.play E) := by
  simpa only [(zero_add_flag F).2, zero_adjoin] using X.adjoin_add F 0 D E

theorem assoc_adjoin (E : S.Flag C) :
    X.run (Lab.Gate.assoc A B C).port (X.adjoin (X.adjoin F D) E) =
      X.adjoin F (S.screen.adjoin D E) := by
  change _ = X.adjoin F (S.run (.left B C) D + S.run (.right B C) E)
  rw [adjoin_add_right]
  unfold adjoin
  simp only [Rack.run_add, play_run, ← Rack.run_trans]
  rfl

end Screen

theorem Static.swap_adjoin (S : Static) (F : S.Flag A) (D : S.Flag B) :
    S.run (Lab.Gate.swap A B).port (S.screen.adjoin F D) = S.screen.adjoin D F := by
  change S.run _ (S.run _ F + S.run _ D) =
    S.run _ D + S.run _ F
  simp only [Rack.run_add, ← Rack.run_trans]
  exact Score2.toScore_injective (add_comm ..)

@[simp] theorem Beam.flag_adjoin {X Y : Screen S} (b : Beam X Y) (F : X.Flag A)
    (D : S.Flag B) :
    b.flag (X.adjoin F D) = Y.adjoin (b.flag F) D :=
  b.flag_add_play (Port.apart A B) F D

end OAI.NumberTheory.Langlands.GaloisReciprocity
