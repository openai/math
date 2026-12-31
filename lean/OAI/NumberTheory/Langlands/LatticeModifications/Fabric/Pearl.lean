module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Writable.Write
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Painting base slices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac

open Supply Dust

variable {K N : Ac.{0}} [Tensor K] [Tensor N] {H : TFun K N} {T : WireSys N}
  {X Y Z : N}

open Transverse

variable {U V : K} (s : Saw U.op V.op)

/-- In-flag family also includes zero and full for convenience. -/
inductive In : {Z : K} → Mor Z (U ⊗ₒ V) → Prop
  | row (t : ℝ) : In (s.row t).unop
  | zero : In (0 : Mor 0 _)
  | full : In (aid _)

set_option backward.isDefEq.respectTransparency.types false in
theorem In.comparable {A B : K} {f : Mor A (U ⊗ₒ V)} {g : Mor B (U ⊗ₒ V)}
    (i : In s f) (j : In s g) :
    (∃ a, f = a ≫ₐ g) ∨ (∃ a, g = a ≫ₐ f) := by
  cases i with
  | zero => exact .inl ⟨0, by simp⟩
  | full => exact .inr ⟨_, (Mor.seq_aid _).symm⟩
  | row t =>
    cases j with
    | zero => exact .inr ⟨0, by simp⟩
    | full => exact .inl ⟨_, (Mor.seq_aid _).symm⟩
    | row u =>
      rcases le_total t u with h|h
      · obtain ⟨a,e⟩ := s.fac h
        exact .inl ⟨a.unop, congrArg Mor.unop e.symm⟩
      · obtain ⟨a,e⟩ := s.fac h
        exact .inr ⟨a.unop, congrArg Mor.unop e.symm⟩


variable (T H)

structure Pearl (p : (T.pull H).pred U) (a : Slice (H (U ⊗ₒ V))) : Prop where
  split : a.Split
  pre : T.pre a.down ⊥ = (T.pull H).ten.cyl V p
  paint : ∃ (A : K) (f : Mor A _), In s f ∧ ArrowEq a.up (H.map f)

/-- Selector only depends on the single page-cut and static data. -/
def pearl (p : (T.pull H).pred U) : Slice (H (U ⊗ₒ V)) :=
  haveI : Nonempty (Slice (H (U ⊗ₒ V))) := ⟨.full _⟩
  Classical.epsilon (Pearl H T s p)

theorem pearl_good (p : (T.pull H).pred U) (w : Writable H T)
    (g : s.Good (T.pull H).op.mass ∨ p = ⊥ ∨ p = ⊤) :
    Pearl H T s p (pearl H T s p) := by
  apply Classical.epsilon_spec
  rcases g with g|rfl|rfl
  · obtain ⟨d,hd,e⟩ := w.pos g p
    exact ⟨⟨_, d, _⟩, hd, e, _, _, .row _, .rfl⟩
  · refine ⟨⟨_, aid _, H.map (aid _)⟩, ?_, ?_, _, _, .full, .rfl⟩
    · simp [Slice.Split]
    · dsimp; rw [T.pre_aid, (T.pull H).ten.cyl_bot]
  · refine ⟨⟨H 0, 0, H.map 0⟩, ?_, ?_, _, _, .zero, .rfl⟩
    · change _ ≫ₐ (0 : Mor _ (H 0)) = aid _
      rw [Mor.seq_zero, ← H.map_aid, Mor.aid_zero, AF.map_zero]
    · dsimp; rw [T.pre_zero, (T.pull H).ten.cyl_top]

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric
