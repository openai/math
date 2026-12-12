module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Base
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Act

/-!
# Playing gate scripts and songs

Credits as in `Syntax`, `EvaluationDiagram`; for the elementary composition of
permutation gates, adapts `PeriodBounds.D.HatchTrace` (same calculations
for hatch gates); all notices and credits there apply here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence

open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ShiftedLattice CAT PeriodBounds Filter

variable {ι : Type}

namespace PeriodBounds.Mov

variable {m : ValuedScale ι} {X Y Z W : Safe m}

lemma perm_refl (X : Safe m) : perm (fun _ => Equiv.refl _) = ident X :=
  ext (funext fun _ => Equiv.pmat_refl)

lemma perm_seq (e : ∀ i, X i ≃ Y i) (f : ∀ i, Y i ≃ Z i) :
    (perm e).seq (perm f) = perm (fun i => (e i).trans (f i)) :=
  ext (funext fun _ => (Equiv.pmat_trans ..).symm)

lemma perm_par (e : ∀ i, X i ≃ Y i) (f : ∀ i, Z i ≃ W i) :
    (perm e).par (perm f) = perm (fun i => (e i).prodCongr (f i)) :=
  ext (funext fun _ => (Equiv.pmat_prodCongr ..).symm)

lemma perm_inv (e : ∀ i, X i ≃ Y i) : (perm e).inv = perm (fun i => (e i).symm) := rfl

end PeriodBounds.Mov

namespace VolumeComparison

variable {X Y : Reg ι} {G : Reg ι → Type*}

namespace Script

/-- Permutation implemented, reading gate primitives as identities. -/
def wheel : {X : Reg ι} → Script G X → ∀ i, X i ≃ X i
  | _, .leaf _, _ => .refl _
  | _, .perm e, i => e i
  | _, .seq a b, i => (a.wheel i).trans (b.wheel i)
  | _, .tensor a b, i => (a.wheel i).prodCongr (b.wheel i)
  | _, .reindex e a, i => ((e i).symm.trans (a.wheel i)).trans (e i)

lemma eval_ident {m : ValuedScale ι} (σ : Program m G) (X : Reg ι) :
    (ident X).eval σ = .ident (X.safe m) := Mov.perm_refl _

lemma eval_wheel {m : ValuedScale ι} {s : Script G X} (h : s.gates = [])
    (σ : Program m G) :
    s.eval σ = .perm s.wheel := by
  induction s with
  | leaf => cases h
  | perm => rfl
  | seq _ _ i j =>
    rw [gates, List.append_eq_nil_iff] at h
    rw [eval, i h.1, j h.2, Mov.perm_seq]
    rfl
  | tensor _ _ i j =>
    rw [gates, List.append_eq_nil_iff] at h
    rw [eval, i h.1, j h.2, Mov.perm_par]
    rfl
  | reindex _ _ i =>
    rw [eval, i h, Mov.perm_inv, Mov.perm_seq, Mov.perm_seq]
    rfl

end Script

variable [OperatorBounds] {C : PriceSystem ι}

namespace Script

variable (σ : Program C.mood G) (x : Hall C (X.safe C.mood))

lemma play_ident : (ident X).play C σ x = x := by
  rw [play, eval_ident, Mov.act_ident]

lemma play_perm (e : ∀ i, X i ≃ X i) :
    (perm e).play C σ x = run (AdmissibleGate.perm e) x :=
  Mov.act_perm e x

lemma play_wheel {s : Script G X} (h : s.gates = []) :
    s.play C σ x = run (AdmissibleGate.perm s.wheel) x := by
  rw [play, eval_wheel h, Mov.act_perm]

lemma play_seq (s t : Script G X) :
    (s.seq t).play C σ x = t.play C σ (s.play C σ x) :=
  Mov.act_seq ..

lemma play_tensor (y : Hall C (Y.safe C.mood)) (s : Script G X) (t : Script G Y) :
    (s.tensor t).play C σ (x ⊠ y) = s.play C σ x ⊠ t.play C σ y :=
  Mov.act_par ..

lemma play_reindex (s : Script G X) (e : ∀ i, X i ≃ Y i) :
    (s.reindex e).play C σ (run (AdmissibleGate.perm e) x) =
      run (AdmissibleGate.perm e) (s.play C σ x) := by
  rw [play, play, eval, Mov.act_seq, Mov.act_seq, ← Mov.act_perm,
    Mov.act_inv_act, Mov.act_perm]

lemma play_chord (x' : Hall C (X.safe C.mood)) (s : Script G X) (u) :
    s.play C σ (chord x x' u) = chord (s.play C σ x) (s.play C σ x') u :=
  Mov.act_chord ..

lemma cost {s : Script G X} {B : ℝ} (h : s.All (Earnings C σ B)) :
    Strip (hallO C _) (s.play C σ (hallO C _)) (s.gates.length * B) := by
  induction s with
  | leaf =>
    rw [gates, List.length_singleton, Nat.cast_one, one_mul]
    exact h
  | perm =>
    rw [play_perm, AdmissibleGate.run_perm_hallO]
    exact Strip.refl _ (by simp)
  | seq _ _ i j =>
    rw [play_seq, gates, List.length_append, Nat.cast_add, add_mul, add_comm]
    exact (j h.2).trans ((Mov.strip_act ..).mpr (i h.1))
  | tensor _ _ i j =>
    rw [Hall.hallO_pair, play_tensor, gates, List.length_append, Nat.cast_add, add_mul]
    exact LatticeAction.strip_pack (i h.1) (j h.2)
  | reindex e _ i =>
    rw [← AdmissibleGate.run_perm_hallO C e, play_reindex, LatticeAction.strip_run]
    exact i h

end Script

namespace Operand

variable {F : Reg ι → Type*} (σ : Program C.mood G) (τ : Program C.mood F)

lemma eval_tensor (x : Operand G F X) (y : Operand G F Y) :
    (x.tensor y).eval C σ τ = x.eval C σ τ ⊠ y.eval C σ τ := by
  simp only [eval, tensor, Seed.eval]
  exact Script.play_tensor ..

lemma eval_perm (e : ∀ i, X i ≃ Y i) (x : Operand G F X) :
    (x.perm e).eval C σ τ = run (AdmissibleGate.perm e) (x.eval C σ τ) := by
  simp only [eval, perm, Seed.eval]
  exact Script.play_reindex ..

end Operand

namespace EvaluationDiagram

variable (C : PriceSystem ι) (σ : Program C.mood G)

def terminal (b : Cable X) (a : Bool → Script G X) :=
  chord (endpoint C σ b (a false)) (endpoint C σ b (a true)) halfTime

def play (b : Cable X) (x : EvaluationDiagram G X) :=
  x.read C.U (terminal C σ b)

lemma read_expand (b : Cable X) (x : EvaluationDiagram G X) :
    x.expand.read C.U (endpoint C σ b) = x.play C σ b := by
  have e : limUnder C.U (fun _ : ι => halfTime) = halfTime :=
    tendsto_const_nhds.limUnder_eq
  simp only [expand, Rope.read_bind, Rope.read, e]
  rfl

variable (b : Cable X) (x : EvaluationDiagram G X)

lemma play_leaf (a : Bool → Script G X) :
    play C σ b (.leaf a) =
      chord (endpoint C σ b (a false)) (endpoint C σ b (a true)) halfTime := rfl

lemma play_seg (y : EvaluationDiagram G X) (u) :
    play C σ b (x.seg u y) = chord (x.play C σ b) (y.play C σ b) (limUnder C.U u) := rfl

lemma play_stay : play C σ b (stay X) = b.eval C := by
  simp [stay, play_leaf, endpoint, Script.play_ident]

lemma play_act (s : Script G X) :
    (x.act s).play C σ b = s.play C σ (x.play C σ b) := by
  rw [play, act, Rope.read_map, play]
  apply Rope.read_eq _ _ (fun y => s.play C σ y)
  · exact fun _ _ _ => Script.play_chord ..
  · apply Rope.All.of_true
    simp [terminal, endpoint, Script.play_seq, Script.play_chord]

lemma play_pair (c : Cable Y) (y : EvaluationDiagram G Y) :
    (x.pair y).play C σ (b.tensor c) = x.play C σ b ⊠ y.play C σ c := by
  unfold pair play
  apply Rope.read_bi
  · exact fun _ _ _ _ => pack_chord_right ..
  · exact pack_chord_left
  · apply Rope.All.of_true
    intro a
    apply Rope.All.of_true
    intro a'
    simp only [terminal, endpoint, Cable.eval, Script.play_tensor, chord_pack']

lemma play_transport (e : ∀ i, X i ≃ Y i) :
    (x.transport e).play C σ (b.perm e) = run (AdmissibleGate.perm e) (x.play C σ b) := by
  rw [play, transport, Rope.read_map, play]
  apply Rope.read_eq
  · exact (isometry_run _).map_chord
  · apply Rope.All.of_true
    intro a
    simp only [terminal, endpoint, Cable.eval, Script.play_reindex]
    exact ((isometry_run _).map_chord ..).symm

end EvaluationDiagram
end VolumeComparison
end OAI.NumberTheory.Transcendence
