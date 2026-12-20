module

public import OAI.NumberTheory.ShaFiniteness.Flags.Basis
public import OAI.NumberTheory.ShaFiniteness.Flags.Convex
public import OAI.NumberTheory.ShaFiniteness.Flags.Lives
public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsApprox
public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsTopology

/-!
# Density of simple flags on a sublattice

For a bounded sublattice D, the closure of the simple flags on D comprises
all flags living on the closure of D. In particular when D is dense these
simple flags are dense in the full flag space.
-/

public section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Set Filter

variable {X Y : Type*} [Flags X] [Flags Y]
variable {D : Set (Obj X)} {x : X}

theorem SimpleOn.mono {E : Set (Obj X)} (hx : SimpleOn D x) (h : D ⊆ E) :
    SimpleOn E x :=
  ⟨hx.simple, fun t => h (hx.mem t)⟩

theorem SimpleOn.push {f : Obj X → Obj Y} {c : ℝ} {E : Set (Obj Y)}
    (hx : SimpleOn D x) (hf : Push c f) (h : MapsTo f D E) :
    SimpleOn E (push f x : Y) :=
  ⟨hx.simple.push hf, fun t => by rw [hf.cut_push]; exact h (hx.mem t)⟩

namespace IsBasisLattice

variable (b : IsBasisLattice D)
include b

theorem simpleOn_ind {a : Obj X} (ha : a ∈ D) : SimpleOn D (ind a : X) := by
  refine ⟨simple_ind _, fun t => ?_⟩
  rw [cut_ind]
  split_ifs
  · exact b.top_mem
  · exact ha
  · exact b.bot_mem

theorem simpleOn_zero : SimpleOn D (0 : X) := by
  simpa using b.simpleOn_ind b.bot_mem

theorem simpleOn_anchor (s) : SimpleOn D (anchor s : X) :=
  b.simpleOn_zero.shift s

theorem simpleOn_flag (g : Levels) {a : Fin g.n → Obj X} (ha : ∀ i, a i ∈ D) :
    SimpleOn D (g.flag a : X) := by
  refine ⟨(g.supports_flag _).simple, fun t => ?_⟩
  rw [g.cut_flag_eq]
  refine b.supClosed.iSup_mem b.bot_mem fun i => b.supClosed.iSup_mem b.bot_mem fun _ => ?_
  cases i using Fin.cases
  · simpa using b.top_mem
  · simpa using ha _

theorem simpleOn_round (hx : ∀ t, cut x t ∈ D) (g : Levels) :
    SimpleOn D (g.round x) :=
  b.simpleOn_flag g fun _ => hx _

theorem mem_closure_simpleOn_iff :
    x ∈ closure {y | SimpleOn D y} ↔ Lives b.complete x := by
  constructor
  · exact fun hx => closure_minimal
      (fun _ h t => b.subset_complete (SimpleOn.mem h t)) (lives_closed _) hx
  · intro hx
    apply isClosed_closure.mem_of_tendsto (Levels.tendsto_round_approx x)
    apply Eventually.of_forall
    intro n
    apply map_mem_closure (Levels.continuous_flag _) (s := univ.pi fun _ => D)
    · rw [closure_pi_set]
      exact fun _ _ => hx _
    · exact fun _ h => b.simpleOn_flag _ (fun i => h i trivial)

theorem dense_simpleOn (h : Dense D) : Dense {x : X | SimpleOn D x} :=
  fun _ => b.mem_closure_simpleOn_iff.mpr (fun _ => h _)

end IsBasisLattice

theorem dense_simple : Dense {x : X | Simple x} :=
  (isBasisLattice_univ.dense_simpleOn dense_univ).mono (fun _ h => SimpleOn.simple h)

theorem Lives.round {S : CompleteSublattice (Obj X)} (hx : Lives S x) (g : Levels) :
    Lives S (g.round x) :=
  (S.isBasisLattice.simpleOn_round hx g).mem

theorem SimpleOn.lives {S : CompleteSublattice (Obj X)} (hx : SimpleOn S x) :
    Lives S x :=
  hx.mem

end OAI.NumberTheory.ShaFiniteness
