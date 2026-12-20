module

public import OAI.NumberTheory.ShaFiniteness.Direct.Step
public import OAI.NumberTheory.ShaFiniteness.Flags.SimpleDensity

/-!
# Stability of simplicity under mixing and descent
-/

public section
namespace OAI.NumberTheory.ShaFiniteness.Blocks
open OAI.NumberTheory.HeckeWeil.AR
universe u
variable {L : Type u} [RankLat L] {ι : Type} [Fintype ι] (b : Blocks L ι)

section
variable {D : Set L} (hD : IsBasisLattice D) (hb : ∀ i, b.block i ∈ D)
include hD hb

lemma glue_mem {A : ι → L} (h : ∀ i, A i ∈ D) : b.glue A ∈ D :=
  hD.supClosed.iSup_mem hD.bot_mem fun i => hD.infClosed (hb i) (h i)

lemma mask_mem (s : Set ι) : b.mask s ∈ D :=
  hD.supClosed.iSup_mem hD.bot_mem fun i => hD.supClosed.iSup_mem hD.bot_mem fun _ => hb i

lemma grade_mem [LinearOrder ι] {X} (h : X ∈ D) : b.grade X ∈ D :=
  b.glue_mem hD hb fun _ => hD.supClosed (b.mask_mem hD hb _) h
end

variable [FlagTheory.{u}]

lemma simple_mix {x : ι → F L} (hx : ∀ i, Simple (x i)) : Simple (b.mix x) := by
  refine ((Set.Finite.pi' fun i => (hx i).finite).image b.glue).subset ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨_, fun i => ⟨t, rfl⟩, (cut_mix ..).symm⟩

lemma simple_flag (s : ι → ℝ) : Simple (b.flag s) :=
  b.simple_mix fun _ => simple_anchor _

lemma simple_add {x} (hx : Simple x) (s) : Simple (b.add x s) :=
  b.simple_mix fun _ => hx.shift _

lemma simple_grF [LinearOrder ι] {x} (hx : Simple x) : Simple (b.grF x) :=
  hx.push b.grade_grade.toPush

variable {D : Set L} (hD : IsBasisLattice D) (hb : ∀ i, b.block i ∈ D)
include hD hb

lemma simpleOn_mix {x : ι → F L} (hx : ∀ i, SimpleOn D (x i)) : SimpleOn D (b.mix x) := by
  refine ⟨b.simple_mix fun i => (hx i).simple, fun t => ?_⟩
  rw [cut_mix]
  exact b.glue_mem hD hb fun i => (hx i).mem t

lemma simpleOn_flag (s : ι → ℝ) : SimpleOn D (b.flag s) :=
  b.simpleOn_mix hD hb fun _ => hD.simpleOn_anchor _

lemma simpleOn_add {x} (hx : SimpleOn D x) (s) : SimpleOn D (b.add x s) :=
  b.simpleOn_mix hD hb fun _ => hx.shift _

variable [LinearOrder ι]

lemma simpleOn_grF {x} (hx : SimpleOn D x) : SimpleOn D (b.grF x) :=
  hx.push b.grade_grade.toPush fun _ => b.grade_mem hD hb

lemma simpleOn_step (s) {T : F L → F L} (hT : ∀ x, SimpleOn D x → SimpleOn D (T x))
    {x} (hx : SimpleOn D x) : SimpleOn D (b.step s T x) := by
  have hx' := b.simpleOn_add hD hb hx s
  exact b.simpleOn_add hD hb (b.simpleOn_grF hD hb (hx'.chord (hT _ hx') hD.toIsSublattice _)) _

end OAI.NumberTheory.ShaFiniteness.Blocks
