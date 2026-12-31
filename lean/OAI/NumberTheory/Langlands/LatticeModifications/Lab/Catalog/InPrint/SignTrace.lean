module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.MarkTrace
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Writer
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Take
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.Varying
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.BookEuler
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Tracing formulae

The crucial application of variation through collapse (P4,
`Collapse.Mark.Varying`): componentwise ink signs at a traced mark.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog
open CategoryTheory DG Collapse _root_.Filter Topology Euler
open scoped Euler.CoeffNorm

variable {ι I : Type} {L : Lab ι} {U : UFrame I} {B : Catalog U L}
    {P : Press B.C} [Finite ι] {d : ℕ}
    [BookLaw] (h : B.InPrint d P)
include h

theorem InPrint.writer {f : I → Venue.Writer ι} {a : Venue.Writer ι}
    (t : ∀ x, Tendsto (fun i => f i x) U.f (𝓝 (a x))) (X : (B.K P).pre.Obj) :
    Tendsto (fun i => B.scale i • Venue.promote (B.path i) (f i) ((B.A i).P.χ (X.1 i)))
      U.f (𝓝 (a ((B.print P).P.χ ((B.K P).ob X)))) := by
  refine (tendsto_linear_degree (P := fun i => B.piece i (X.1 i))
    (h.stock.lot.mono fun _ l => l.piece_degree _) (h.χ X) t).congr fun i => ?_
  rw [piece,map_smul]; rfl

theorem InPrint.sign [Price.InitialAPI]
    {m : Mark (B.print P).C} {n : ∀ i, Mark (B.C i)} {v}
    (e : Mark.Trace (B.K P) n m) (r : Mark.Runs B n v)
    (s : ∀ᶠ i in U.f, (n i).Self)
    {q} (p : (B.K P).Summable q)
    {f : I → Venue.Writer ι} {a : Venue.Writer ι}
    (t : ∀ x, Tendsto (fun i => f i x) U.f (𝓝 (a x)))
    (b : ∀ᶠ i in U.f, (B.A i).Ink (n i)
      ((B.scale i : ℂ) • Venue.promote (B.path i) (f i)) (q i)) :
    (B.print P).Sign m a ((B.K P).take q) := by
  intro X
  apply e.induction h r s (fun Y => (B.K P).take q Y = a ((B.print P).P.χ Y))
  · intro Y W Z c _ _ _ y z
    rw [p.isCharge h.valid c, h.bench.add c, y,z,map_add]
  · rintro Y ⟨x,⟨i⟩,k⟩ _
    rw [(p.isCharge h.valid).iso i,h.bench.χ_iso i]
    refine tendsto_nhds_unique (p.tendsto h.valid x) ((h.writer t x).congr' ?_)
    exact (b.and k).mono fun _ g => (g.1 _ g.2).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog
