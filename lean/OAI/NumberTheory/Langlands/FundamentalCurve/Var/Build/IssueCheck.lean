module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Stamp
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Meter

/-!
# Issuing checks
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
variable [Ready t] [Serre.Available.{0}]

def Covers (p q : Band) :=
  ∃ a b u v : ℝ, p = some (a,b) ∧ q = some (u,v) ∧ a ≤ u ∧ u ≤ v ∧ v ≤ b

def Refinement (a : Tick → Layout) (b c : Tick → Tickets) :=
  ∀ i j, j < (a i).count → Covers (b i j) (c i j)

abbrev Inside (a : Tick → Layout) (b : Tick → Tickets) :=
  Refinement a (fun i ↦ (a i).all) b

namespace Stock

variable {a : Tick → Layout} (s : Stock T a) {b c : Tick → Tickets}

lemma bill_mono (h : Refinement a b c) (i) :
    bill (s.board.row i) (fun _ ↦ b i) ≤ bill (s.board.row i) (fun _ ↦ c i) := by
  refine bill_le.mpr fun k j hj ↦ le_trans ?_ (bill_le.mp le_rfl k j hj)
  rw [(s.good.fit i).count] at hj
  obtain ⟨_,_,_,_,p,q,l,m,r⟩ := h i j hj
  rw [p,q]
  apply Ctx.Emb.insertA_mono
  exact (T.deal i).nest (Tile.pos _) l m r

def issue (b : Tick → Tickets) : Check s.pay :=
  letI : Nonempty (Check s.pay) := ⟨⟨_, aid _⟩⟩
  Classical.epsilon fun f ↦ s.board.Receipt f.map (fun i _ ↦ b i)

lemma receipt (h : Inside a b) :
    s.board.Receipt (s.issue b).map (fun i _ ↦ b i) := by
  obtain ⟨Y,f,r⟩ := s.board.exists_receipt (fun i _ ↦ b i)
    (fun i ↦ clear_bill (T.deal i).toClear _ (s.board.paper.tick i).clear _)
    (Eventually.of_forall fun i ↦ (s.good.ker i).le.trans (s.bill_mono h i))
  exact Classical.epsilon_spec
    (p := fun f : Check s.pay ↦ s.board.Receipt f.map (fun i _ ↦ b i)) ⟨⟨Y,f⟩,r⟩

end Stock

open MatrixVolume

def pass {M : ModeAlg} : Portion M → Tick → Tickets
  | .inl r,i,j => some (0,exitLength M.a (M.strip r) i.n j)
  | .inr u,_,_ => some u

@[instance_reducible]
def meter (T : System t) : Meter T.M (palette T) where
  V := T.V
  spread x := x.chip.many
  charge x := (x.chip.k - 1) / T.a
  bonus x := x.chip.bonus
  q x := Matrix.of fun j _ ↦ (x.chip.ray j).tip
  split x r := x.pin.slot.issue (pass (M := T.M) (.inl r))
  window x a b := x.pin.slot.issue (pass (M := T.M) (.inr (a,b)))
  Static x := x.chip.Static

lemma check_pass (x : Stamp T) (u) :
    (meter T).check x u = x.pin.slot.issue (pass u) := by
  cases u <;> rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
