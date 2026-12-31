module
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Beam
import OAI.NumberTheory.Langlands.LatticeModifications.Take.Headroom
import OAI.NumberTheory.Langlands.LatticeModifications.Frac

/-! Lease request fits: single kitchen command of rational blend cut. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff
open Filter _root_.Topology Wall FieldSetup Pie Garland Engine
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {I : Type} {s : Study l I}
    {t : Deck s} {R : Record t} {d : Dress} (hd : s.Wears d)

lemma capacity_eq (m) (k) :
    capacity S.clock (tag hd m) k.1 = d.W * x s k := by
  obtain ⟨b,hb⟩ := (route hd).surjective k.1
  rw [←hb, d.take.capacity_route Badge.chip S.clock m (route hd).injective b]
  change (↑b.val.q * WorkerSet.widthAt ⊤ m) / _ = _ * (1 / _)
  rw [d.armory.rate _ b.prop, WorkerSet.widthAt_top]
  ring


lemma Record.Check.request {c : R.Check} {v : PieSeason} {m : Micro} {ε P : ℝ}
    (C : Type) [Fintype C]
    (hr : R.Ready) (h : c.Good P) (e : c.Enough v) (fit : R.Fit c.cut ε)
    (few : Fintype.card (stock d m).Leaf ≤ m.lg ^ 10)
    (count : Fintype.card C ≤ v.B)
    (cash : (1 + v.B⁻¹) * (c.dose * (1 - ε/3)) ≤ d.W) :
    Request v R.L (tag hd m) c.rack C c.dose := by
  have hv : 0 < v.B := lt_of_lt_of_le zero_lt_one e.rich
  refine ⟨few, fun _ => (h.regular hr e).1, ?_, fun k => ?_, count, ?_⟩
  · rw [Fintype.sum_unique]
    exact e.dose.2
  · rw [Fintype.sum_unique, capacity_eq, c.use]
    have lo := h.pos
    calc
      _ ≤ (1+v.B⁻¹) * (c.dose * ((1-ε/3)*x s k)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (fit.1.openup k).2 lo.le) (by positivity)
      _ ≤ _ := by rw [←mul_assoc c.dose, ←mul_assoc]; gcongr; exact (xpos _ _).le
  · intro
    exact ⟨(), (h.regular hr e).2, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff
