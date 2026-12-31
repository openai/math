module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Viewer

/-!
# Sending a pinning criterion

Portable variant (e.g., for Sleeve). Suppose f is determined as an
arrow into a seed by its sparse readings, via detecting through a mint.
We can send not only f but these very readings to the larger category,
where they determine that sent arrow.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG Emission Oriel Licence
open scoped Ac

variable {ι : Type} [Fintype ι] {d : ι → ℕ}

/-- Criterion: if at a detecting set of packets, each arrow reads as the same
inclusion (monic in the raw heart), they are the same up to iso.

No compatibility of the chosen isos needed. -/
theorem Licence.Watch.Detects.same_minted
    {H : Heart} (Y : Mint H) (h : Y.Good 1)
    {S : Test ι} {G : Graph} {R : Roll G S.Packet Y.metal.C.Obj}
    {C : DGCat.{0}} [Stable C] {q : (ι → ℂ) → Price C.triCat} {g : G.Rep C.Obj}
    {w : Watch d Y.metal R q g} {T} (hd : w.Detects T)
    {A B E : C.Obj} {f : A ⟶ E} {k : B ⟶ E}
    (t : ∀ x ∈ T, ∃ (X Z : H.C) (m : Mor X Z)
      (e : (w.seen x).obj E ≅ Y.up.obj Z), m.Monic ∧
        Same ((w.seen x).map f ≫ e.hom) (Y.up.map m) ∧
        Same ((w.seen x).map k ≫ e.hom) (Y.up.map m)) : Same f k := by
  refine hd fun x hx => ?_
  obtain ⟨X,Z,m,e,hmon,hf,hk⟩ := t x hx
  refine ⟨Metal.Dawn.cancel e ((h.dawn hmon).of_same hf.symm), ?_⟩
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
    (hf.trans hk.symm).post e.inv

namespace Enlarge.Viewer

variable {U : Studio ι}
  {s : Stamp U} {c : Seal.Mode}
  {V : Lab.Venue (Lab.orthant ι)} {g : U.seed.Rep V.C.Obj}
  {p : Posted s (Lab.orthant ι) c V g}
  (a : Viewer d p)
  {i : U.seed.Obj} {A : V.C.Obj} (f : A ⟶ g.obj i)

/-- Send a reading at a live packet. -/
theorem pinned_send (x : U.test.Packet) (h : U.roll.live i x) :
    Same ((a.w.seen x).map (p.send.h.map f) ≫ (a.pinned i x h).hom)
      ((a.source.seen x).map f ≫ (a.source.iso i x h).hom) := by
  rw [← a.frame]
  exact ⟨((a.iso x).app A).symm, (a.iso x).inv.naturality_assoc f _⟩

/-- Authenticate even in the larger category as the same arrow,
if we have the same sparse readings. -/
theorem same_sent [SparseLaw] (u : s.Supplied d)
    {B} {k : B ⟶ p.send.h.obj (g.obj i)}
    {T} (r : RichSet T)
    (t : ∀ x ∈ T, ∃ (h : U.roll.live i x) (X : U.heart.C)
      (m : Mor X (U.roll.obj i x)), m.Monic ∧
        Same ((a.source.seen x).map f ≫ (a.source.iso i x h).hom)
          ((s.pull a.Y).up.map m) ∧
        Same ((a.w.seen x).map k ≫ (a.pinned i x h).hom)
          ((s.pull a.Y).up.map m)) :
    Same (p.send.h.map f) k := by
  refine (a.detects u r).same_minted (s.pull a.Y) a.good_pull fun x hx => ?_
  obtain ⟨h,X,m,hmon,hf,hk⟩ := t x hx
  exact ⟨X,_,m,a.pinned i x h,hmon,(a.pinned_send f x h).trans hf,hk⟩

end Enlarge.Viewer
end OAI.NumberTheory.Langlands.LatticeModifications
