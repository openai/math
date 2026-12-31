module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.PodiumExtract
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.PodiumFare
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.FareUtil
import OAI.NumberTheory.Langlands.Euler.Degree

/-! Extracting the podium score. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium

open Langlands
open Langlands.DG Lab _root_.Filter Topology

variable {V : Podium} {K : Key} {inp : ℂ → Fare} {vol η : ℝ}
  {I : Type} {l : Filter I} {w : I → V.C.Obj} {X : Diag seq V.C}

def overhead (K : Key) : (Bool → ℂ) →ₗ[ℂ] (Bool → ℂ) where
  toFun y := pos (y true - K.C * y false) (y false)
  map_add' y y' := by
    funext i; cases i <;> simp [pos]; ring
  map_smul' c y := by
    funext i; cases i <;> simp [pos]; ring

/-- Reading the Euler polynomial as polynomial in aperture and total ruling. -/
def slip (V : Podium) (K : Key) (X : V.C.Obj) : Bivar :=
  Euler.pull 0 (overhead K) (V.P.χ X)

lemma Valid.degree_slip (v : V.Valid K η) (X : V.C.Obj) :
    (V.slip K X).totalDegree ≤ K.D :=
  (Euler.totalDegree_pull_le ..).trans (v.bench.degree X)

lemma Valid.due_slip (v : V.Valid K η) (a b : ℚ) {z : ℂ} (hz : 0 < z.im)
    (X : V.C.Obj) :
    (V.due K a b z X).Z = ev (V.slip K X) a (b-z) := by
  have h : 0 < (K.source a b z).im := by simpa
  rw [due, fare, v.bench.fare_Z (edge h _), slip, ev, Euler.eval_pull, zero_add]
  refine congrArg (MvPolynomial.eval · (V.P.χ X)) ?_
  funext i; cases i <;> simp [overhead, pos, Key.source]
  ring

variable {q : V.Slot} {x : q.D.Obj}

lemma Reads.due (rx : Reads l K vol inp w q x) (sq : q.Sound K)
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun i => V.due K q.a q.b z (w i)) l (𝓝 ((q.price z).fare x)) := by
  simpa only [fun X => sq.fare X z hz] using rx.fare z hz

lemma Reads.slip (rx : Reads l K vol inp w q x) (sq : q.Sound K) (v : V.Valid K η)
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun i => ev (V.slip K (w i)) q.a (q.b-z)) l (𝓝 (((q.price z).fare x).Z)) := by
  simpa only [v.due_slip _ _ hz] using (rx.due sq hz).fare_Z

lemma Reads.panel (rx : Reads l K vol inp w q x) (sq : q.Sound K) :
    Tendsto (fun i => ev (V.panel q.side (w i)) q.a q.b) l (𝓝 (q.bill x)) := by
  simpa only [sq.receipt] using rx.bill

/-- Our score polynomials are normalized echoes. -/
structure Echoes (l : Filter I) (K : Key) (vol : ℝ) (w : I → V.C.Obj) (s : Score) :
    Prop where
  slip : Echo l K vol (fun i => V.slip K (w i)) s.Z
  panel (j) : Echo l K vol (fun i => V.panel j (w i)) (s.panel j)

theorem Readout.echoes [l.NeBot] (read : Readout l K vol inp w X)
    (v : V.Valid K η) (o : V.Open K) (hv : 0 < vol) (inter : Interpolation) :
    ∃ s, Echoes l K vol w s := by
  obtain ⟨Z,hZ⟩ : ∃ Q, Echo l K vol (fun i => V.slip K (w i)) Q := by
    refine read.extract v o hv inter (fun i => v.degree_slip _) .X Complex.I ?_
    intro c
    refine ⟨1, zero_le_one, fun q _ sq _ x rx =>
      ⟨_,rx.slip sq v (by simp),?_⟩⟩
    rw [one_mul, ← Price.fare_m]
    exact ((q.price _).fare_basic x).norm
  have panel (j : Side) : ∃ Q, Echo l K vol (fun i => V.panel j (w i)) Q := by
    refine read.extract v o hv inter (fun i => v.degree _ _) j 0 ?_
    intro c
    refine ⟨|c|, abs_nonneg _, ?_⟩
    rintro q rfl sq cap x rx
    simp only [sub_zero, abs_of_nonneg cap.nn]
    exact ⟨_,rx.panel sq,cap.bound x⟩
  obtain ⟨A,hA⟩ := panel .X
  obtain ⟨B,hB⟩ := panel .Y
  refine ⟨⟨Z,A,B⟩,hZ,?_⟩
  rintro (_|_)
  · exact hA
  · exact hB

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium
