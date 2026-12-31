module

public import OAI.NumberTheory.Langlands.RankMono.RankMonoScore
public import OAI.NumberTheory.Langlands.Score.PiScore
public import OAI.NumberTheory.Langlands.Recording.Record

import OAI.NumberTheory.Langlands.Recording.Layers.LayersTotal
import OAI.NumberTheory.Langlands.Recording.Record.RecordValid
import OAI.NumberTheory.Langlands.RankMonoHom

/-! # Families of scores obtained by grading -/

public section

namespace OAI.NumberTheory.Langlands.Recording

variable {I : Type*} [Finite I] {L M : Type*}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  {N : I → Type*} [∀ i, CompleteLattice (N i)] [∀ i, Ranked (N i)] [∀ i, CutOK (N i)]

/-- Scores obtained by a grading. -/
@[expose] def Grading (r : ℝ) (f : Score L → ∀ i, Score (N i)) : Prop :=
  ∃ g : RankMono L (∀ i, N i), g.scale = r ∧ ∀ F, Score.pi (f F) = g.mapScore F

namespace Grading

variable {r : ℝ} {f : Score L → ∀ i, Score (N i)}

lemma comp (h : Grading r f) (g : RankMono M L) :
    Grading (r * g.scale) (fun F => f (g.mapScore F)) := by
  obtain ⟨p,rfl,hp⟩ := h
  exact ⟨p.comp g, rfl, fun F => hp _⟩

lemma range (h : Grading r f) {F : Score L} {a b : ℝ} (hf : F.InRange a b) (i) :
    (f F i).InRange a b := by
  obtain ⟨p,rfl,hp⟩ := h
  have : (p.mapScore F).InRange a b :=
    ⟨by simpa using p.monotone_mapScore hf.1,
      by simpa using p.monotone_mapScore hf.2⟩
  rw [← hp, Score.inRange_pi] at this
  exact this i

lemma finiteStep (h : Grading r f) {F : Score L} (hf : F.FiniteStep) (i) :
    (f F i).FiniteStep := by
  obtain ⟨p,rfl,hp⟩ := h
  refine (Set.Finite.image (fun x => p x i) hf).subset ?_
  rintro _ ⟨t,rfl⟩
  exact ⟨_, ⟨t,rfl⟩, congrArg (fun G => G.ge t i) (hp F).symm⟩

end Grading
end OAI.NumberTheory.Langlands.Recording

namespace OAI.NumberTheory.Langlands.Recording.Layers.Valid

open Combinatorics.Langlands
open scoped Ac

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C]
  {L : Type} [Finite L] [LinearOrder L] {X : C} {P : Layers X L}

/-- The score tuple arises from a rank-preserving monotone map. -/
lemma grading (h : P.Valid) :
    Grading 1 (fun F l => P.score l F) := by
  refine ⟨{
    toFun := fun U l => P.cut l U
    monotone := fun _ _ h l => P.cut_mono l h
    map_top := funext h.cut_top
    map_bot := funext h.cut_bot
    scale := 1
    scale_nonneg := zero_le_one
    rk_apply := fun U => ?_
  }, rfl, fun F => Score.ext (funext fun t => funext fun l => h.ge_score l F t)⟩
  let := Fintype.ofFinite L
  rw [rk_pi, one_mul]
  exact h.sum_sb_cut U (len C)

end OAI.NumberTheory.Langlands.Recording.Layers.Valid

namespace OAI.NumberTheory.Langlands.Recording.Record

open CategoryTheory.Langlands
open scoped Ac

variable {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [LengthComplete C] [TensorMeasured C]
  {S I L R : Type} [Finite S] [Finite I] [Finite L] [Finite R] [LinearOrder L] [LinearOrder R]

lemma grading (X : S → C) (p : S → Equiv.Perm I)
    {A : Room I C} {P : A.PairLayers L} {r : Label S I L R}
    (hr : Ordered r) (h : ∀ i j, (P i j).Valid) :
    Grading (len C A.slot) (grade (X := X) p P r) := by
  have hg := (valid_layers X p P r hr h).grading.comp
    ((tRight_scales A.slot).rankHom (bipro X)).toRankMono
  rw [one_mul] at hg
  exact hg

end OAI.NumberTheory.Langlands.Recording.Record
