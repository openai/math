module

public import OAI.NumberTheory.Langlands.LatticeModifications.Matinee
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Paper

/-! # Accounting for a wage by a silent reading -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Matinee

open Lab Film _root_.Filter _root_.Topology Euler Wall Wall.Ordnance

variable {R : Roster} {S : Wall.Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {b : A.ChartBook σ}

structure Printed (F : Matinee b) (X : A.Rig) (p : Paper (b.q X)) : Prop where
  reads {s} : (b.q X).dir.Eligible s →
    F.showAt X s = watch (b.q X).dir.old (p.read s)
  zero (d) : diff ((b.q X).desk.deriv ((b.q X).desk.v d)) p.χ = 0

/-- Reading from vertical-silent papers. -/
def Silent (F : Matinee b) :=
  ∀ ⦃X⦄, b.shelf.Active X → ∃ p, F.Printed X p

variable {F : Matinee b} {X : A.Rig} {p : Paper (b.q X)}

lemma Printed.plays (h : F.Printed X p)
    (v : F.Valid) (x : b.shelf.Active X) (z l) :
    (v.meter x z l).Plays p.χ ((runeAt z l).comp (watch (b.q X).dir.old)) := by
  intro s t a i j e
  change runeAt _ _ (F.showAt X s) - runeAt _ _ (F.showAt X t) = _
  rw [h.reads i,h.reads j]
  exact p.plays ((runeAt z l).comp (watch (b.q X).dir.old)) i j e

theorem Silent.no_loss (w : F.Silent) (v : F.Valid) (x : b.shelf.Active X)
    {m : Interval} {G} (h : G ∈ m.loss (b.q X))
    (z l) : G (v.meter x z l) = 0 := by
  obtain ⟨p,q⟩ := w x
  exact (q.plays v x z l).no_loss h q.zero

end OAI.NumberTheory.Langlands.LatticeModifications.Matinee
