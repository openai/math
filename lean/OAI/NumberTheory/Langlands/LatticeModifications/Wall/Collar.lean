module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Backdrop.GenActor
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReadsTransfer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BackdropAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FollowsMap
public import OAI.NumberTheory.Langlands.LatticeModifications.SizeStable

/-!
# Transition to an approximate satellite frame
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AlgebraicGeometry.Langlands

open _root_.OAI.NumberTheory.Langlands.Witt Scene Shape

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {D : CFF.FunctionField R.k} {T U : Finset D.Places}
  {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

namespace Backdrop

variable {b : Backdrop S D T} {Γ : CFF.Frame F.K U A} {h : T ⊆ U}

lemma localTune_reads (b : Backdrop S D T) (β : CFF.Branch F.K R.k D.F) :
    (b.localTune β).mer.Reads (b.evalSat β) := by
  unfold localTune evalSat
  have key := Score.reads_tune (Q := F.osc)
    ((b.sat β.w).map
      ((D.evalLocal β).toRingHom.codRestrict (unitBall F.K) (D.norm_evalLocal_le_one β)))
  rw [← Score.map_comp] at key
  exact key

omit [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A] in
lemma validBranch (h : T ⊆ U) (Γ : CFF.Frame F.K U A) (z) :
    (Γ.branch z).Valid T := fun e => Γ.valid z (h e)

namespace Reading

variable {u : (residual S F).MerTune (F.perf A)}

lemma reads_eval (hx : b.Reading Γ h u) (z) :
    (u.map (F.eval z)).Reads (b.evalMain (Γ.branch z) (validBranch h Γ z)) := by
  have k := MerTune.Reads.map hx (F.eval z)
  rw [← Score.map_comp] at k
  unfold evalMain
  have e : ((F.eval z).app.toRingHom.comp (F.evalReg D Γ h).toRingHom) =
      (D.evalReg (Γ.branch z) (validBranch h Γ z)).toRingHom :=
    RingHom.ext fun a => (F.eval_evalReg D Γ h z a).trans (D.evalReg_apply ..).symm
  rwa [← e]

lemma transfer (hx : b.Reading Γ h u) (z) :
    ∃ a, (u.map (F.eval z)).Transfer (b.localTune (Γ.branch z)).mer a ∧
      Changes.map WB.witt a = b.evalActor (Γ.branch z) (validBranch h Γ z) :=
  (hx.reads_eval z).transfer (b.localTune_reads _) (b.evalActor_spec ..)

end Reading
end Backdrop

namespace Scene.Path

variable {b : Backdrop S D T} {Γ : CFF.Frame F.K U A} {h : T ⊆ U}
  {C : Scene S F} {x : C.Path A} {δ r : ℝ}

/-- The actor taking a meromorphic path frame to an actual frame
through a satellite has pole bound `r` and agrees to depth `δ-r`
with the satellite actor. `r` can be a fixed multiple of the longest
`T`-leg length (`ReadingAPI.bound`).

For existence of the hypothesis on the actual frame when following
through twice `δ`, see also `Ready.collar`. -/
lemma collar_actor (hx : x.Follows b Γ h δ) (hδ : 0 ≤ δ)
    (hr : ∀ {u}, b.Reading Γ h u → u.Size r)
    {z} {v : C.Tune F.osc} (hv : v.toFramed.strings = x.strings z)
    (ha : v.mer.Agrees (b.localTune (Γ.branch z)).mer δ) :
    ∃ a, (x.evalTune z).Transfer v.mer a ∧ a.Pole r ∧
      ∃ c : S.Changes F.osc.WB, c.Pole r ∧ a.Agrees c (δ-r) ∧
        Changes.map WB.witt c = b.evalActor (Γ.branch z) (Backdrop.validBranch h Γ z) := by
  obtain ⟨_,hu,he⟩ := hx
  obtain ⟨a,ht⟩ := x.transfer z hv
  obtain ⟨c,k,eq⟩ := hu.transfer z
  have pu := (hr hu).map (F.eval z)
  have q := he.map (F.eval z)
  have pv := v.size_mer
  refine ⟨a,ht,?_,c,?_,?_,eq⟩
  · rw [← zero_add r]
    exact ht.pole (q.symm.size pu hδ) pv
  · rw [← zero_add r]
    exact k.pole pu (Tune.size_mer _)
  · simpa using ht.agrees k q ha pu pv

end Scene.Path
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
