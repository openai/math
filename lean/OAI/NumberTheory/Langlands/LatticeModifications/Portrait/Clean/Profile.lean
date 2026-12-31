module

public import OAI.NumberTheory.Langlands.LatticeModifications.Portrait

/-! # Recognize actions on two vertices -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Portrait

open DG CategoryTheory

variable {T A C : Type*} [Category* T] [Category* A] [Category* C] {G : Graph}
  {P : Portrait T C A} {R : Roll G T A}

theorem Clean.action (p : P.Clean) (r : P.Positive R)
    {i j} {X Y : C}
    (x : R.Vertex (P.view.obj X) i) (y : R.Vertex (P.view.obj Y) j)
    (f : ∀ t, R.obj i t ⟶ R.obj j t)
    (n : ∀ {t u} (k : t ⟶ u),
      R.live i t → R.live i u → R.live j t → R.live j u →
      R.map i k ≫ f u = f t ≫ R.map j k) :
    ∃! g : X ⟶ Y, ∀ t (u : R.live i t) (w : R.live j t),
        (P.view.map g).app t ≫ (y.iso t w).hom =
        (x.iso t u).hom ≫ f t := by
  obtain ⟨g,hg⟩ := p.full _ ((r.live i).and (r.live j))
    (fun t a => p.ok (x.iso t a.1) (r.ok a.1))
    (fun t a => p.ok (y.iso t a.2) (r.ok a.2))
    (fun t a => (x.iso t a.1).hom ≫ f t ≫ (y.iso t a.2).inv)
    (by
      intro t u k a b
      rw [← cancel_mono ((y.iso u b.2).hom)]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
        x.naturality_assoc k a.1 b.1, n k a.1 b.1 a.2 b.2,
        y.naturality k a.2 b.2, Iso.inv_hom_id_assoc])

  refine ⟨g, fun t u w => by rw [hg t ⟨u,w⟩]; simp, ?_⟩
  intro h m
  refine p.faithful (p.lit r x) (p.lit r y) _ _ (((r.live i).and (r.live j)).mono ?_)
  intro t a
  rw [hg t a, ← cancel_mono ((y.iso t a.2).hom), m t a.1 a.2]
  simp

end OAI.NumberTheory.Langlands.LatticeModifications.Portrait
