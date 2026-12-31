module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Frame.Measure
import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Placement

/-!
# Reading the invoice matrix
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

open MatrixVolume Finset Classical

variable {ι : Type} [Fintype ι] {k : ℕ} (e : Fin k ↪ ι)

/-- Reducing a single width. -/
def shorten (w : ι → ℝ) (i : ι) (s : ℝ) (j : ι) :=
  if j = i then w j - s else w j

private lemma kept_bij (j : Fin k) :
    Set.BijOn (Subtype.val : KeptBy e j → ι) (↑(univ : Finset (KeptBy e j))) (↑(stage e (j.val+1))) := by
  have h i : i ∈ stage e (j.val+1) ↔ ∀ j', i = e j' → j' ≤ j := by
    simp [mem_stage, Fin.val_fin_le]
  exact ⟨fun x _ ↦ (h _).mpr x.2, Subtype.val_injective.injOn,
    fun i hi ↦ ⟨⟨i,(h _).mp hi⟩, mem_univ _, rfl⟩⟩

def subtotal (T : System t) (M : Sq T.M.n ι) (j : Fin k) (s : ℝ) :=
  T.V.v (ι := KeptBy e j) (bump T.a (M.submatrix Subtype.val Subtype.val)
    ⟨e j, fun _ h ↦ (e.injective h.symm).le⟩ (-s))

lemma Atlas.subtotal {w : ι → ℝ} {P : ι → ι → LProfile G} {M : Sq T.M.n ι}
    (h : Atlas T w P M) (sy : SymEdges univ P)
    (pure : ∀ a b, T.pure (P a b)) (j : Fin k) (s : ℝ) :
    subtotal e T M j s =
      t.vol (stage e (j.val+1)) (shorten w (e j) s) P := by
  let x : KeptBy e j := ⟨e j, fun _ h ↦ (e.injective h.symm).le⟩
  have a := (h.sub Subtype.val Subtype.val_injective).changeAt x (-s)
    (w' := fun y ↦ shorten w (e j) s y)
    (fun y n ↦ ite_eq_right (fun l ↦ n (Subtype.ext l))) (by simp [shorten, x, sub_eq_add_neg])
  refine (a.read ?_ (fun _ _ ↦ pure ..)).trans
    (vol_reindex (kept_bij e j) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl))
  exact ⟨fun _ _ _ _ ↦ sy.rev _ (mem_univ _) _ (mem_univ _),
    fun _ _ ↦ sy.diag _ (mem_univ _)⟩

def total (T : System t) (M : Sq T.M.n ι) (a : ι → ℝ) :=
  ∑ j, (∏ i with j < i, a (e i)) * subtotal e T M j (a (e j))

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
