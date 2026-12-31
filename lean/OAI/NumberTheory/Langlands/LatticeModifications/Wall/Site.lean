module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MatchAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Voltage
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Pitch

/-!
# Voltages and rendering along a path
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.OAI.NumberTheory.Langlands.Witt Scene

/-! ## Evaluated Dock -/

namespace Dock

variable {n : ℕ} {E : Type} {G : Ground} {F : FieldOver G}

lemma onshore [MatchAPI] (d : Dock n E F.osc) :
    ∃ z : Fin (d.len + 1) → Coset n E F.W F.Frame,
      (∀ i, Coset.mk F.osc.WB (d.tail i) = Coset.toMer (z i)) ∧
      ∀ i, (d.step i).Modifies (d.tag i).z (z i.castSucc) (z i.succ) ∧
        (d.step i).Renders (d.tag i) (d.tail i.castSucc) (z i.castSucc) (z i.succ) := by
  choose z hz using MatchAPI.dock d
  refine ⟨z,fun i => (hz i).symm, fun i => ?_⟩
  have h : (d.step i).Renders (d.tag i) (d.tail i.castSucc) (z i.castSucc) (z i.succ) :=
    ⟨(hz _).symm, (d.lat i).symm.trans (hz _).symm⟩
  obtain ⟨z',hz',hm⟩ := MatchAPI.step (d.step i) (d.tag i) _ ⟨_,h.src,h.dst⟩
  exact ⟨Coset.toMer_injective hz' ▸ hm,h⟩

end Dock

namespace Scene

open Shape

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F} {Q : Osc F}

lemma MerTune.Harbor.clean {u : C.MerTune Q} {b N} (h : u.Harbor b N) (i) :
    (u.tail i).Clean b := ⟨h.balanced i, h.pole i⟩

lemma MerTune.renders {u : C.MerTune F.osc} {z : C.Strings}
    (hm : ∀ i, (z i).map (C.toMer F.osc i) = (u i).string) (i : S.Panel) :
    ((S.profile i.1).step i.2).Renders (C.tag i) (u.tail i)
      ((z i.1).prev i.2) ((z i.1).post i.2) := by
  rcases i with ⟨i,j⟩
  constructor
  · have h : Coset.toMer ((z i).prev j) = (u i).string.prev j := by
      rw [← hm]
      cases j
      · rfl
      · rw [Tags.String.prev,Coset.toMer_mk,map_one]
        rfl
    exact (Coset.mk_mul_map ..).trans (((u i).string_prev j).symm.trans h.symm)
  · have h : Coset.toMer ((z i).post j) = (u i).string.post j := by
      rw [← hm]; cases j <;> rfl
    rw [(u i).string_post,(u i).post_eq] at h
    exact h.symm

namespace Path

open AlgebraicGeometry.Langlands

variable {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
  (x : C.Path A) (z : A →ₐ[F.K] F.K)

lemma renders (i : S.Panel) :
    ((S.profile i.1).step i.2).Renders (C.tag i) ((x.evalTune z).tail i)
      ((x.strings z i.1).prev i.2) ((x.strings z i.1).post i.2) :=
  MerTune.renders (x.match_strings z) _

lemma end_mer (i : R.I) :
    Coset.toMer ((x.strings z i).lat (Fin.last _)) =
      Coset.mk F.osc.WB ((x.evalTune z).close i) :=
  (show _ = ((x.evalTune z) i).string.lat (Fin.last _) from
    congrArg (fun s => s.lat (Fin.last _)) (x.match_strings z i)).trans
    ((x.evalTune z) i).mk_close.symm

variable {x}

lemma voltage_le {b N} (hx : x.Harbor b N) (i : S.Panel) :
    |x.voltage i z| ≤ (S.profile i.1).size i.2 * b :=
  Step.voltage_le _ _ ((hx.map (F.eval z)).pole i) hx.nonneg

lemma voltage_zero {N} (hx : x.Harbor 0 N) (i : S.Panel) :
    x.voltage i z = 0 := by simpa using voltage_le z hx i

end Path
end Scene
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
