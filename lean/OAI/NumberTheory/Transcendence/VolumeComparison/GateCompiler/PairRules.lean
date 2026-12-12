module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Pairs
import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Act
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace

/-!
# Rules for PairedExpression

Credits as in `Pairs`. Adapting the corresponding
rules from earlier (pre-sorting) `Anchor`, `WaferProof`.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit CAT PeriodBounds

variable {ι : Type} {X Y A B : Reg ι}
variable [OperatorBounds] {C : PriceSystem ι}

namespace PairedExpression

variable {p : PairedExpression X A} {x : Hall C (X.safe C.mood)}

lemma Holds.tensor {q : PairedExpression Y B} {y : Hall C (Y.safe C.mood)}
    (h : p.Holds x) (k : q.Holds y) :
    (p.tensor q).Holds (x ⊠ y) := by
  simp only [Holds, PairedExpression.tensor, Cable.eval]
  rw [← (isometry_run _).map_chord, chord_pack', h, k]
  state_circuit; hatch!; intros; rfl

lemma Holds.rename (e : ∀ i, X i ≃ Y i) (h : p.Holds x) :
    (p.rename e).Holds (run (AdmissibleGate.perm e) x) := by
  simp only [Holds, PairedExpression.rename, Cable.eval]
  rw [← (isometry_run _).map_chord, h]
  state_circuit; hatch!; intros; rfl

lemma Holds.addOrigin (Y : Reg ι) (h : p.Holds x) :
    (p.addOrigin Y).Holds (hallO C _ ⊠ x) := by
  simp only [Holds, PairedExpression.addOrigin, Cable.eval]
  rw [← (isometry_run _).map_chord, chord_pack', chord_same, h]
  state_circuit; hatch!; intros; rfl

lemma Holds.append {f : SideExpression B} (h : p.Holds x) (k : f.Holds C) :
    (p.append f).Holds x := by
  simp only [Holds, PairedExpression.append, Cable.eval]
  rw [← (isometry_run _).map_chord, chord_pack', h, k]
  state_circuit; hatch!; intros; rfl

lemma Holds.prepend {f : SideExpression B} (h : p.Holds x) (k : f.Holds C) :
    (prepend f p).Holds x := by
  simp only [Holds, PairedExpression.prepend, Cable.eval]
  rw [← (isometry_run _).map_chord, chord_pack', k, h]
  state_circuit; hatch!; intros; rfl

lemma Holds.act (g : Mov (X.safe C.mood) (X.safe C.mood)) (h : p.Holds x) :
    let a := (g.par (.ident (A.safe C.mood))).act C
    chord (a ((p.cable false).eval C)) (a ((p.cable true).eval C)) halfTime =
      g.act C x ⊠ p.spectator C := by
  dsimp only
  rw [← Mov.act_chord, h, Mov.act_par, Mov.act_ident]

end PairedExpression

namespace SideExpression

lemma Holds.tensor {f : SideExpression A} {g : SideExpression B}
    (h : f.Holds C) (k : g.Holds C) :
    (f.tensor g).Holds C := by
  simp only [Holds, SideExpression.tensor, Cable.eval]
  rw [chord_pack', h, k]

lemma Holds.origin (C : PriceSystem ι) (A : Reg ι) : (SideExpression.origin A).Holds C := by
  simp only [Holds, SideExpression.origin, Cable.eval, chord_same]

end SideExpression

end OAI.NumberTheory.Transcendence.VolumeComparison
