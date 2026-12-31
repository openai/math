module

public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Right wreath-product convention for motions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve


/-- Semidirect product of independent motions with permutations of the finite set of
axes. We use right action conventions, recording where a given axis goes and which motion
is applied during that step. -/
@[ext] structure Shuffle (G : Type*) (J : Type*) where
  move : J → G
  perm : J ≃ J

namespace Shuffle

variable {G J : Type*}

section
variable [Group G]

instance : Mul (Shuffle G J) := ⟨fun x y =>
  {move := fun j => x.move j * y.move (x.perm j), perm := x.perm.trans y.perm}⟩

instance : Inv (Shuffle G J) := ⟨fun x =>
  {move := fun j => (x.move (x.perm.symm j))⁻¹, perm := x.perm.symm}⟩

instance : One (Shuffle G J) := ⟨⟨1,.refl J⟩⟩

variable (x y : Shuffle G J)

@[simp] theorem move_mul (j) :
    (x * y).move j = x.move j * y.move (x.perm j) := rfl

@[simp] theorem move_inv (j) : x⁻¹.move j = (x.move (x.perm.symm j))⁻¹ := rfl

@[simp] theorem move_one : (1 : Shuffle G J).move = 1 := rfl

@[simp] theorem perm_mul : (x * y).perm = x.perm.trans y.perm := rfl

@[simp] theorem perm_inv : x⁻¹.perm = x.perm.symm := rfl

@[simp] theorem perm_one : (1 : Shuffle G J).perm = .refl J := rfl

instance : Group (Shuffle G J) where
  mul_assoc _ _ _ := by ext <;> simp [mul_assoc]
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  inv_mul_cancel _ := by ext <;> simp

end

structure Code (J : Type*) where val : J ≃ J

instance : TopologicalSpace (Code J) := ⊥
instance : DiscreteTopology (Code J) := ⟨rfl⟩

open Filter Topology

def pair (x : Shuffle G J) : (J → G) × Code J := (x.move, ⟨x.perm⟩)

variable [TopologicalSpace G]

instance : TopologicalSpace (Shuffle G J) := .induced pair inferInstance

theorem isInducing_pair : IsInducing (pair (G := G) (J := J)) := ⟨rfl⟩

instance [T2Space G] : T2Space (Shuffle G J) := by
  have e : IsEmbedding (pair (G := G) (J := J)) :=
    ⟨isInducing_pair, fun _ _ h => Shuffle.ext (congrArg Prod.fst h)
      (congrArg Code.val (congrArg Prod.snd h))⟩
  exact e.t2Space

theorem tendsto_iff {α : Type*} {l : Filter α} {f : α → Shuffle G J} {x : Shuffle G J} :
    Tendsto f l (𝓝 x) ↔ Tendsto (fun a => (f a).move) l (𝓝 x.move) ∧
      ∀ᶠ a in l, (f a).perm = x.perm := by
  rw [isInducing_pair.tendsto_nhds_iff]
  have aux : Tendsto (fun a => (f a).pair.2) l (𝓝 x.pair.2) ↔ ∀ᶠ a in l, (f a).perm = x.perm := by
    simp only [nhds_discrete, tendsto_pure, pair, Code.mk.injEq]
  exact ⟨fun h => ⟨(continuous_fst.tendsto _).comp h,aux.mp ((continuous_snd.tendsto _).comp h)⟩,
    fun h => h.1.prodMk_nhds (aux.mpr h.2)⟩

instance [Group G] [IsTopologicalGroup G] : IsTopologicalGroup (Shuffle G J) where
  continuous_mul := by
    refine continuous_iff_continuousAt.mpr fun p => tendsto_iff.mpr ?_
    obtain ⟨a,b⟩ := tendsto_iff.mp (continuous_fst.tendsto p)
    obtain ⟨c,d⟩ := tendsto_iff.mp (continuous_snd.tendsto p)
    simp only [perm_mul, tendsto_pi_nhds, move_mul] at *
    refine ⟨fun j => ((a j).mul (c _)).congr' ?_,
      (b.and d).mono (fun _ h => by rw [h.1,h.2])⟩
    exact b.mono fun _ h => by simp only [h]
  continuous_inv := by
    refine continuous_iff_continuousAt.mpr fun p => tendsto_iff.mpr ?_
    obtain ⟨a,b⟩ := tendsto_iff.mp (continuous_id'.tendsto p)
    simp only [perm_inv, tendsto_pi_nhds, move_inv] at *
    refine ⟨fun j => (a _).inv.congr' ?_, b.mono (fun _ h => by rw [h])⟩
    exact b.mono fun _ h => by simp only [h]

end Shuffle
end OAI.NumberTheory.Langlands.FundamentalCurve
