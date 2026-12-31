module

public import OAI.NumberTheory.Langlands.LatticeModifications.WidenAnchored
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ready.SaleLeg

/-!
# Widening with matching banded tickets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene


open Lab Widen DG CategoryTheory

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}
    {A B : Scene L} {m n : Seal.Mode} {i : Graph.Map A.seed B.seed}
    {r s : ℝ} {θ : (A.sec m).C ⟶ (B.sec n).C}
    {V : Venue M} {p : Route ι κ}
    {x : A.seed.Rep V.C.Obj} {y : B.seed.Rep V.C.Obj}
    {a : (A.sec m).C.Obj → ℂ} {b : (B.sec n).C.Obj → ℂ} {v : V.C.Obj → ℂ}

/-- At a pair of stations related by widening, consider two sales into a
common venue (at rates proportionate to width), issued at seeds which are
banded. Then at **any** common payment script supported by through-pricing,
the pull from wide charges to narrow has exactly the width ratio. -/
lemma Ready.banded_tender [BookLaw] [SealLaw] (α : A.Ready) (β : B.Ready)
    (w : (A.bedplate m).Widening ((B.bedplate n).pre i) r θ)
    (t : V.License L p) (d : Banded (y.pre i) x)
    (e : A.SoldAt m V p x (r*s)) (f : B.SoldAt n V p y s)
    (k : V.Through (p L.base) v)
    (j : A.Tender m V p x v a) (l : B.Tender n V p y v b) :
    θ.collect r b = a := by
  obtain ⟨G,e⟩ := e
  obtain ⟨F,f⟩ := f
  rw [← j.via α t k e, ← l.via β t k f]
  rw [← (t.late k).isCharge.collect_comp]
  have : θ ≫ F = G := by
    apply (α.anchored m).square (t.seats m) w f.shows e.shows
    exact (d.post (V.delay L p)).of_iso
      (Graph.Rep.isoPre f.gen.some.symm i) e.gen.some.symm
  rw [this]

end OAI.NumberTheory.Langlands.LatticeModifications.Scene
