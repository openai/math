module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Ticket
import OAI.NumberTheory.Langlands.Price.Rank
import OAI.NumberTheory.Langlands.Price.D

/-!
# Recovering missed rank limits just from object readings
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Filter Topology

variable {C : TriCat.{0}} (P : Price C)
variable {X Y Z : C}

/-- Two floors telescope to readings. -/
lemma rk_next (p : ℝ) {f : X ⟶ Y} {g : Y ⟶ Z} (t : C.tri f g) :
    P.rk p f = P.r p X + P.r (p+1) Y - P.r (p+1) Z - P.rk (p+1) f := by
  rw [P.rk_cone p t, P.rk_cone (p+1) t, P.r_eq, P.r_eq, P.r_eq]
  ring

variable {D : TriCat.{0}} {I : Type*} {u : Filter I} {p : I → Price C} {q : Price D}
variable {F : C ⥤ D} (e : TriCat.Exact F)
variable (h : ∀ b v, Tendsto (fun i => (p i).r b v) u (𝓝 (q.r b (F.obj v))))
include e h

theorem tendsto_rk (f : X ⟶ Y) (b : ℝ) :
    Tendsto (fun i => (p i).rk b f) u (𝓝 (q.rk b (F.map f))) := by
  obtain ⟨_,_,t⟩ := C.cone f
  obtain ⟨_,a,_,m⟩ := q.bounded (F.obj X)
  obtain ⟨n,l⟩ := exists_nat_gt (a-b)
  induction n generalizing b with
  | zero =>
    push_cast at l
    have r := q.r_low (q.low_mono m (by linarith : a ≤ b))
    rw [le_antisymm ((q.rk_le_source b _).trans r.le) (q.rk_nonneg b _)]
    exact squeeze_zero (fun i => (p i).rk_nonneg ..) (fun i => (p i).rk_le_source ..)
      (r ▸ h b X)
  | succ n ih =>
    push_cast at l
    rw [rk_next q b (e t)]
    refine ((((h b X).add (h ..)).sub (h ..)).sub (ih (b+1) (by linarith))).congr ?_
    intro i
    exact (rk_next (p i) b t).symm

theorem tendsto_miss (f : X ⟶ Y) (b : ℝ) :
    Tendsto (fun i => miss (p i) b f) u (𝓝 (miss q b (F.map f))) :=
  (h b Y).sub (tendsto_rk e h f b)

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
