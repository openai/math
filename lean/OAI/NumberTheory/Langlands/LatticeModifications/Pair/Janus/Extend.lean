module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Pocket

/-! # Extending a two-way seat comparison -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Janus
open scoped Ac



variable {C D E : Ac.{0}} {F G : AF C D} {o : C} {I : Type}

/-- If a seat comparison extends naturally on every view (and there
is enough detection on the seat), it extends naturally, with exactly
those views. -/
theorem extend (gen : Generates o)
    (v : I → AF D E)
    (detect : ∀ f g : Mor (F o) (G o), (∀ i, (v i).map f = (v i).map g) → f = g)
    (W : ∀ i, AI (F.seq (v i)) (G.seq (v i)))
    (seat : IsoA (F o) (G o))
    (at_o : ∀ i, (v i).map seat.hom = ((W i).app o).hom) :
    ∃ t : AI F G, ∀ i x, (v i).map (t.app x).hom = ((W i).app x).hom := by
  have n (p) : F.map p ≫ₐ seat.hom = seat.hom ≫ₐ G.map p := by
    refine detect _ _ (fun i => ?_)
    rw [AF.map_seq, AF.map_seq, at_o]
    exact (W i).natural p
  obtain ⟨t, eq⟩ := gen.extendIso seat n
  refine ⟨t, fun i x => ?_⟩
  have a : (t.post (v i)).hom = (W i).hom :=
    gen.extAT (show (v i).map (t.app o).hom = ((W i).app o).hom by rw [eq, at_o])
  exact congrArg (·.app x) a

/-- Square version: the viewed objects are identified with chosen
models; the comparison is specified on models. -/
theorem extend_square (gen : Generates o)
    (v : I → AF D E)
    (detect : ∀ f g : Mor (F o) (G o), (∀ i, (v i).map f = (v i).map g) → f = g)
    {X Y : I → AF C E}
    (a : ∀ i, AI (X i) (F.seq (v i)))
    (b : ∀ i, AI (Y i) (G.seq (v i)))
    (δ : ∀ i, AI (X i) (Y i))
    (seat : IsoA (F o) (G o))
    (at_o : ∀ i, ((a i).app o).hom ≫ₐ (v i).map seat.hom =
      ((δ i).app o).hom ≫ₐ ((b i).app o).hom) :
    ∃ t : AI F G,
      ∀ i x, ((a i).app x).hom ≫ₐ (v i).map (t.app x).hom =
        ((δ i).app x).hom ≫ₐ ((b i).app x).hom := by
  let W i := (a i).symm.trans ((δ i).trans (b i))
  have first (i) : (v i).map seat.hom = ((W i).app o).hom :=
    (IsoA.inv_hom_seq ..).symm.trans (congrArg (_ ≫ₐ ·) (at_o i))
  obtain ⟨t, h⟩ := extend gen v detect W seat first
  refine ⟨t, fun i x => ?_⟩
  rw [h]
  exact IsoA.hom_inv_seq ..

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Janus
