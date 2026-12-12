module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Access
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.FramePolar
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Period
public import OAI.NumberTheory.Transcendence.Groups.RSys.ChevalleyDefs
import OAI.NumberTheory.Transcendence.MixedTate.Andre.Semisimple
import OAI.NumberTheory.Transcendence.Groups.RSys.Polarization
import OAI.NumberTheory.Transcendence.MumfordTate.G.Relations
import OAI.NumberTheory.Transcendence.Groups.RSys.ProjTorsor
import OAI.NumberTheory.Transcendence.Groups.Group.Equations

/-!
# André motives: decomposition and genericity

The Semisimple lemma applies since pieces have polarizations and
their tensor products embed into pieces (Künneth). Consequently
the groups are tensor stabilizers and we get the description of
the torsor.

For abelian motives genericity follows by projection.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function Matrix Module

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Betti Groups


open RSys

variable {n : Type} [DecidableEq n] [Fintype n]

private lemma piece_sum {X : SP} {i : ℤ} (r : Frame X i n) (t : ℤ) :
    Pred.SumSQ Atom (r.piece t) :=
  .of ⟨X,i,r,t,rfl⟩

private lemma split (B : Blocks) (fp : FramePolar) : Pred.SplitAtoms Atom := by
  let := B.toFrameFacts
  constructor
  · obtain ⟨_,⟨r⟩⟩ := FrameFacts.exists_frame SP.base 0
    exact (piece_sum r 0).subquotient (.of_mono (B.one r).1 (B.one r).2.injective)
  · rintro _ _ _ _ _ _ _ _ ⟨X,i,r,t,rfl⟩ ⟨Y,j,s,u,rfl⟩
    obtain ⟨_,⟨b⟩⟩ := FrameFacts.exists_frame (X.prod Y) (i+j)
    obtain ⟨hc,hi⟩ := B.cross r s b rfl t u
    exact (piece_sum b _).subquotient (.of_mono hc hi)
  · rintro _ _ _ _ ⟨X,i,r,t,rfl⟩
    obtain ⟨tr⟩ := B.trace X
    have h : tr.symm 1 ≠ 0 := (map_ne_zero_iff _ tr.symm.injective).mpr one_ne_zero
    obtain ⟨b,d⟩ := B.pd (j := 2 * X.dim - i) r (by omega) h
    exact (piece_sum b _).subquotient (.of_mono (B.dual d t) (fun _ _ h => by simpa using h))
  · rintro _ _ _ _ ⟨_,_,r,t,rfl⟩ _ _ _ _ _ hf hs
    obtain ⟨g,hg,p⟩ := fp
    exact ((p r).tateTwist (by simp [aTate,hg]) t).split_epi hf hs

theorem Decomposition.assemblyStep (B : Blocks) (fp : FramePolar) : Decomposition :=
  fun _ h => ⟨(split B fp).epiSplit h, (split B fp).retract h⟩

private lemma torsor [Chevalley] (d : Decomposition) (M : ASys n) (h : Motive M) :
    solutionSet M = M.torsor :=
  M.tensorSolutions_eq_torsor <| vector_chevalley_of_split fun e =>
    (d _ ((Pred.tensorClosed_generate _).eval h e)).1

theorem AbelianComparison.assemblyStep [Chevalley] (d : Decomposition)
    (a : Abelians) (g : SingleGeneric) : AbelianComparison := by
  refine ⟨torsor d, ?_⟩
  intro _ _ _ M h
  rw [torsor d M (a.1 _ _ _ _ h)]
  obtain ⟨_,av,_,r,hr⟩ := (a.2 M).mp h
  have gen := (r.plain.dual.generatedBy_sum_left aTate)
  exact (hr.trans (dual_generatedBy_iff.mp gen)).generic (g av r)

theorem ComparisonIdeal.assemblyStep [TensorEquationTheorem]
    (c : AbelianComparison) : ComparisonIdeal := by
  intro _ _ _ M h
  rw [← c.1 M h]
  constructor
  · exact TensorEquationTheorem.span _ _ _
      (isInvariant_iff_gen.mpr ⟨isRationalPoint_zero, fun _ => mulVec_zero _⟩)
      (fun _ _ hv => ⟨hv.rat.of_rat _, hv.rat_dR⟩)
  · intro a
    rw [← c.2 M a, GLRelations_zClosureOver]

theorem MotivatedPeriod.assemblyStep :
    Blocks → Correspondences → Decomposition → Abelians →
      AbelianComparison → ComparisonIdeal → MotivatedPeriod :=
  MotivatedPeriod.mk

end OAI.NumberTheory.Transcendence.MixedTate.Andre
