module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Mint
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Gauge


/-!
# Queries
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

/-- Probe profile data: an individual-pin slot with no nominal width yet. -/
structure Pulse (T : System t) (A : Shape) : Type where
  ray : A.pos → Ray T false
  live : Bool
  off : live = false → ∀ j, (ray j).wave = 0 ∧ (ray j).tip = 0
  grows : live = true → Tendsto (charge ray) later atTop

variable {A B : Shape}
namespace Pulse
variable (p : Pulse T A) (q : Pulse T B)

def column : T.M.Rect A.pos Unit := Matrix.of fun j _ ↦ (p.ray j).tip
def cost := charge p.ray
def Static : Prop := ∀ j, (p.ray j).Static

lemma silent (h : p.live = false) : p.column = 0 ∧ p.cost = 0 := by
  constructor
  · ext j k : 1; exact (p.off h j).2
  · have z := fun j ↦ (p.off h j).1
    funext i; simp [cost,charge,Ray.cost,z]

@[instance_reducible]
def idle (T : System t) (A : Shape) : Pulse T A :=
  ⟨0,false, fun _ _ ↦ ⟨rfl,rfl⟩, by simp⟩

lemma single (v : T.M.Rect Unit Unit) (c d : ℝ) (hc : 0 < c) :
    ∃ p : Pulse T .leaf, p.live = true ∧ p.Static ∧ p.column = v ∧
      p.cost =ᶠ[later] (fun i ↦ c*i.H+d) := by
  obtain ⟨r,tip,s,h⟩ := gauge false (v () ()) hc d
  have e : charge (fun _ : Unit ↦ r) =ᶠ[later] (fun i ↦ c*i.H+d) :=
    h.mono fun i e ↦ by simpa [charge]
  refine ⟨⟨fun _ ↦ r,true,by simp, fun _ ↦ ((Build.grows hc d).comp H_large).congr' e.symm⟩,
    rfl,fun _ ↦ s,?_,e⟩
  ext _ _ : 1; exact tip

private lemma sum (i) :
    charge (Sum.elim p.ray q.ray) i = p.cost i + q.cost i := by
  rw [charge,Fintype.sum_sum_type]; rfl

@[instance_reducible]
def join : Pulse T (A.pair B) where
  ray := Sum.elim p.ray q.ray
  live := p.live || q.live
  off h := by
    simp at h
    rintro (j|j); exact p.off h.1 j; exact q.off h.2 j
  grows h := by
    rw [Bool.or_eq_true] at h
    rcases h with l | l
    · refine tendsto_atTop_mono (fun i ↦ ?_) (p.grows l)
      exact (sum p q i).ge.trans' (le_add_of_nonneg_right (charge_nn q.ray i))
    · refine tendsto_atTop_mono (fun i ↦ ?_) (q.grows l)
      exact (sum p q i).ge.trans' (le_add_of_nonneg_left (charge_nn p.ray i))

lemma join_cost : (p.join q).cost = p.cost + q.cost := funext (sum p q)

end Pulse
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
