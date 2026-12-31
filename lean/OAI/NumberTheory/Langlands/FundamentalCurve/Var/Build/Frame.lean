module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Chip
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Board.Shelter


/-!
# Anchors, pins and lacing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}

structure Frame (T : System t) (α β : Type) [Fintype α] [Fintype β] where
  chip : β → Chip T α
  lace : β → β → LProfile G
  pure j k : T.pure (lace j k)
  rev j k : (lace j k).rev = lace k j
  diag j : lace j j = 0
  skip j k : (chip j).many = true → lace j k = 0

def root (i : Tick) : Layout := ⟨i.n,1,1,none⟩

variable {α β : Type} [Fintype α] [Fintype β]

namespace Frame

@[instance_reducible]
def bare (c : β → Chip T α) : Frame T α β where
  chip := c
  lace _ _ := 0
  pure _ _ := T.wave.zero
  rev _ _ := by simp
  diag _ := rfl
  skip _ _ _ := rfl

variable (F : Frame T α β)

def p (j : β) (k : α) := ((F.chip j).ray k).wave

def flags : α ⊕ β → Bool := Sum.elim (fun _ ↦ true) (fun j ↦ (F.chip j).many)

def plan (i : Tick) (j : α ⊕ β) : Layout :=
  { Sum.elim (fun _ ↦ root i) (fun j ↦ (F.chip j).layout i) j with
    count := spread (F.flags j) i }

def bonus := ∏ j, (F.chip j).bonus

def bonusAt (i : Tick) := ∏ j, (F.plan i j).bonus

lemma bonus_lim : Tendsto F.bonusAt later (𝓝 F.bonus) := by
  refine (tendsto_finsetProd _ (fun j _ ↦ (F.chip j).limit)).congr fun i ↦ ?_
  simp [bonusAt, plan, root, Chip.layout]

lemma protected_tick : ∀ᶠ i in later, Shield F.p (F.plan i) i (T.d i) := by
  filter_upwards [eventually_all.mpr (fun j ↦ (F.chip j).insured)] with i g
  exact ⟨fun _ ↦ rfl, g⟩

lemma shelter [Ready t] [Serre.Available.{0}]
    {X : World R clock} {b : Board T.d (α ⊕ β) X} (h : b.Good F.plan) :
    b.Shelter F.plan F.p := ⟨h, F.protected_tick⟩

def P : α ⊕ β → α ⊕ β → Tick → LProfile G
  | .inl _, .inl _ => fun _ ↦ 0
  | .inl k, .inr j => fun i ↦ (F.p j k i).rev
  | .inr j, .inl k => F.p j k
  | .inr j, .inr k => fun _ ↦ F.lace j k

abbrev Leaf (i : Tick) := fringe (F.plan i)
def waves (i : Tick) (j k : F.Leaf i) := F.P j.1 k.1 i

lemma pureP (i) (j k) : T.pure (F.P j k i) := by
  rcases j with j|j <;> rcases k with k|k
  · exact T.wave.zero
  · exact T.wave.rev (((F.chip k).ray j).pure i)
  · exact ((F.chip j).ray k).pure i
  · exact F.pure ..

lemma sym (i) (s) : SymEdges s (F.waves i) where
  rev := by rintro ⟨_|_,_⟩ _ ⟨_|_,_⟩ _ <;> simp [waves, P, F.rev]
  diag := by rintro ⟨_|_,_⟩ _ <;> simp [waves, P, F.diag]

variable [Ready t]

open Rule Finset

/-- Stationary lace constraints. -/
def ties : Rule T.d (α ⊕ β) :=
  univ.inf fun j ↦ univ.inf fun k ↦ cable (.inr j) (.inr k) (fun _ ↦ F.lace j k)

lemma split : graph (d := T.d) F.P = wall F.p ⊓ F.ties := by
  apply eq_of_forall_le_iff
  intro r
  simp only [le_graph, le_inf_iff, wall, fence_iff, Set.mem_univ, forall_true_left, ties,
    Finset.le_inf_iff, mem_univ]
  constructor
  · exact fun h ↦ ⟨fun j k ↦ h (.inr j) (.inl k), fun j k ↦ h (.inr j) (.inr k)⟩
  · rintro ⟨l,g⟩ (j|j) (k|k)
    · rw [P, cable_zero]; exact le_top
    · exact (l k j).trans (cable_rev ..).le
    · exact l j k
    · exact g j k

lemma bare_graph (c : β → Chip T α) :
    graph (d := T.d) (bare c).P = wall (bare c).p := by
  rw [split]
  simp [ties, bare, cable_zero]

end Frame
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
