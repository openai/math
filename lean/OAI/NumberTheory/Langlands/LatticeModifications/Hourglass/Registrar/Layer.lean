module

public import OAI.NumberTheory.Langlands.CubeGap
public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Registrar
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Gap transfer by ranks: cubes
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

namespace Registrar
open Cube
variable {C D : Ac} {n : ℕ}
  (X : Vtx n → C) (e : ∀ s t, Edge s t → Mor (X s) (X t))

def out (k) (t : Layer n (k+1)) (s : Layer n k) : Mor (X s) (X t) :=
  inc s.val t.val (e s t)

def into : (k : ℕ) → (t : Layer n k) → (s : Layer n k.pred) → Mor (X s) (X t)
  | 0 => fun _ _ => 0
  | k+1 => out X e k

private theorem as_matrix (k) :
    diff X e k = bipro.matrix (out X e k) :=
  bipro.ext fun t s => by rw [entry_diff, bipro.entry_matrix, out]

section Realize

variable [Abel C]

/-- The layer test as in `Reader.Clear`. -/
def filed (k : ℕ) : Prop :=
  demand X e (fun _ => ⊤) (fun _ => ⊥) k ≤ supply X e (fun _ => ⊤) (fun _ => ⊥) k

variable [Measured C]

/-- The deficit on this layer. -/
def debt (k : ℕ) :=
  gap (bipro.matrix (into X e k)) (bipro.matrix (out X e k))

theorem realize (k : ℕ) :
    filed X e k ↔ debt X e k = 0 := by
  rw [debt, ← criterion]
  simp only [filed, demand, layerCut, Sb.prodPi_top, Sb.prodPi_bot, Mor.pull_bot, top_inf_eq,
    as_matrix]
  cases k with
  | zero =>
    have h : bipro.matrix (into X e 0) = 0 :=
      bipro.ext fun t s => by rw [bipro.entry_matrix, into, bipro.entry_zero]
    rw [supply, layerCut, Sb.prodPi_bot, h, Mor.range_zero]
  | succ k =>
    simp only [supply, layerCut, Sb.prodPi_top, Sb.prodPi_bot, Mor.push_top, bot_sup_eq,
      as_matrix, into, Nat.pred_succ]

end Realize

variable [Abel D] [Measured D] (F : AF C D)

open scoped Ac
open bipro (matrix)

theorem mapped (k : ℕ) :
    debt (fun s => F (X s)) (fun s t g => F.map (e s t g)) k =
    (len D).rk (F.map (matrix (into X e k) ≫ₐ matrix (out X e k))) +
    (len D).rk (F.map (aid (bipro (fun s : Layer n k => X s)))) -
    ((len D).rk (F.map (matrix (into X e k))) + (len D).rk (F.map (matrix (out X e k)))) := by
  have fo (k) : out (fun s => F (X s)) (fun s t g => F.map (e s t g)) k =
      fun t s => F.map (out X e k t s) := by
    funext t s
    rw [out, out]
    by_cases h : Edge s.val t.val
    · rw [inc_edge h, inc_edge h]
      exact (map_zsmul (F.mapHom _ _) _ _).symm
    · rw [inc_zero h, inc_zero h, AF.map_zero]
  have fi : into (fun s => F (X s)) (fun s t g => F.map (e s t g)) k =
      fun t s => F.map (into X e k t s) := by
    cases k with
    | zero => funext t s; rw [into, into, AF.map_zero]
    | succ k => exact fo k
  rw [debt, fo, fi, formula]

/-- Transfer the layer criterion between functors whose ranks agree on all maps. -/
theorem layer (G : AF C D)
    (h : ∀ {U V : C} (p : Mor U V), (len D).rk (F.map p) = (len D).rk (G.map p))
    (k : ℕ) :
    filed (fun s => F (X s)) (fun s t g => F.map (e s t g)) k ↔
    filed (fun s => G (X s)) (fun s t g => G.map (e s t g)) k := by
  simp only [realize, mapped, h]
