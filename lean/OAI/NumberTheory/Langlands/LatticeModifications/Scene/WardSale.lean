module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ready.SaleLeg
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.Free.WardVenue

/-! Tendering from ward seeds. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open CategoryTheory DG Lab Collapse

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}
  {A : Scene L} {m : Seal.Mode} {V : Venue M}
  {p : Route ι κ} {g : A.seed.Rep V.C.Obj}
  {u : Mark V.C} (h : Mark.Free V u)

include h
private theorem lift (d : ∀ i, u.Ward (g.obj i)) :
    ∃ r : A.seed.Rep h.wing.C.Obj, Nonempty (r.post h.ι'.arr.h ≅ g) := by
  have : h.ι'.h.Full := (V.C.reindex_qff _).full
  let x (i) : h.wing.C.Obj := ⟨_,d i⟩
  let r : A.seed.Rep h.wing.C.Obj := ⟨x, fun e => h.ι'.h.preimage (g.map e)⟩
  refine ⟨r, ⟨r.postIso h.ι'.hArr ≪≫ Graph.Rep.isoMk (fun i => Iso.refl _) ?_⟩⟩
  intro i j e
  let f : h.ι'.h.obj (x i) ⟶ h.ι'.h.obj (x j) := g.map e
  exact (Category.comp_id _).trans
    ((h.ι'.h.map_preimage f).trans (Category.id_comp _).symm)

theorem Tender.ward [BookLaw] [Price.InitialAPI] [SealLaw]
    (d : ∀ i, u.Ward (g.obj i)) (a : A.Ready) (v : V.License L p)
    {x y} (c : V.Through (p L.base) x) (e : V.Through (p L.base) y)
    (w : ∀ X, u.Ward X → x X = y X)
    {z} (t : A.Tender m V p g x z) :
    A.Tender m V p g y z := by
  obtain ⟨_,b⟩ := v.bound
  obtain ⟨r,⟨i⟩⟩ := lift h d
  have j : h.wing.License L p := ⟨⟨v.finite,_,h.bench b⟩,v.localFinite,v.safe⟩
  have l : h.wing.Leg V L p p h.ι'.arr 1 := (h.leg b).restrict v.safe
  have k : h.ι'.arr.collect 1 x = h.ι'.arr.collect 1 y := by
    funext X
    have xi := h.ι'.hArr.app X
    rw [DMap.collect_apply,DMap.collect_apply,c.isCharge.iso xi,e.isCharge.iso xi,
      w (h.ι'.h.obj X) X.property]
  apply of_iso _ i
  rw [← a.tender_leg j v l e,← k,a.tender_leg j v l c]
  exact t.of_iso i.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Scene
