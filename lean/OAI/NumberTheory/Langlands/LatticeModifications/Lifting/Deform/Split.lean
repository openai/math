module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Chart
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Reading a section

At the free source-wire D=(v→0), there is no kernel constraint.
Naturality with respect to erase maps determines all constrained values.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

namespace Deform

open ActionA Wk Kronecker

variable {A H : Ac.{0}} [Tensor A] {T : ActionA H A} {ι : Type}

@[instance_reducible]
def free (X : A) : cat A ι := ⟨X, 0, fun _ => 0⟩

@[instance_reducible]
def erase {D : cat A ι} {X : A} (u : Mor (src D) X) : Mor D (free X) :=
  Kronecker.mk u 0 fun _ => (Mor.seq_zero _ _).trans (Mor.seq_zero _ _).symm

variable [Fintype ι] [Abel H]

namespace Frame

theorem free_iso (c : Frame ι T) (X : A) : (app c.i (free X)).IsIso := by
  apply (c.mono _).isIso
  apply (c.ker _).epic_iff.mpr
  exact ((af c.F).map_isZero (IsZeroA.zero A)).eq_to _

theorem extract (c : Frame ι T) (y : Mor c.P (tail c.G)) :
    ∃ b : Mor c.F c.G, c.i ≫ₐ tail.map b = y := by
  let l (X : A) := (c.free_iso X).iso
  let b (X : A) : Mor (af c.F X) (af c.G X) := (l X).inv ≫ₐ app y (free X)
  have top (X : A) : app c.i (free X) ≫ₐ b X = app y (free X) :=
    (l X).hom_inv_seq _
  have lift {D : cat A ι} {X} (u : Mor (src D) X) :
      app c.i D ≫ₐ (af c.F).map u ≫ₐ b X =
        app y D ≫ₐ (af c.G).map u := by
    rw [← Mor.seq_assoc]
    have h := nat c.i (erase u)
    change _ = _ ≫ₐ (af c.F).map u at h
    rw [← h, Mor.seq_assoc, top]
    exact nat y _
  have ext (D : cat A ι) : app c.i D ≫ₐ b (src D) = app y D := by
    have h := lift (D := D) (aid _)
    erw [AF.map_aid, AF.map_aid, Mor.aid_seq, Mor.seq_aid] at h
    exact h
  refine ⟨Wk.mk b ?_ ?_, Wk.ext ext⟩
  · intro X Y f
    apply (c.free_iso X).cancel_left.mp
    erw [← Mor.seq_assoc _ (b _), top]
    exact lift (D := free X) f
  · intro X a
    have iso : (T.map (app c.i (free X)) (aid a)).IsIso :=
      (T.right a).map_isIso (c.free_iso X)
    apply iso.cancel_left.mp
    rw [← Mor.seq_assoc, ← T.map_seq, top, Mor.seq_aid]
    have h := over c.i (free X) a
    change _ ≫ₐ (move c.F X a).hom = _ at h
    rw [← Mor.seq_assoc _ (move c.F X a).hom, h, Mor.seq_assoc]
    have e := ext (J A ι (free X) a)
    change _ ≫ₐ b ((regular A) X a) = _ at e
    rw [e]
    exact over y _ _

end Frame

theorem Chart.solve (c : Chart ι T) (s : Mor c.P c.R) (h : s ≫ₐ c.p = aid _) :
    ∃ B : ι → Mor c.F c.G, c.d = c.i ≫ₐ pencil B ≫ₐ c.q := by
  choose B e using fun i => c.toFrame.extract (s ≫ₐ c.y i)
  refine ⟨B, ?_⟩
  have k : s ≫ₐ combine c.y = c.i ≫ₐ pencil B := by
    unfold pencil combine
    rw [Mor.seq_sum, Mor.seq_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Mor.seq_assoc, ← e, Mor.seq_assoc]
  rw [← Mor.aid_seq c.d, ← h, Mor.seq_assoc, c.comm, ← Mor.seq_assoc, k, Mor.seq_assoc]

end Deform
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
