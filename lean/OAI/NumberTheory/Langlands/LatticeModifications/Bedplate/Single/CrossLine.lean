module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Single.Reassay
public import OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.CastLine

/-!
# Comparing two pencil witnesses
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bedplate

open _root_.CategoryTheory Probe DG Graph

variable {ι σ : Type} [Fintype σ] {d : σ → ℕ} {L : Lab ι} {s : Lab.Stencil σ ι}
    {G : Graph} {S T : Bedplate L G} {r t c : ℝ}
    {H : Heart} {A : Mint H} {R R' : Roll G (Line ℚ d) H.C} {u : R.Thread R'}
    {θ : S.C ⟶ T.C}
    {Γ : T.C.Obj ⥤ A.metal.C.Obj} {Γ' : S.C.Obj ⥤ A.metal.C.Obj}
    {p : Line ℚ d}
    {x : ∀ i, R.live i p → (Γ.obj (T.gen.obj i) ≅ A.up.obj (R.obj i p))}
    {y : ∀ i, R'.live i p → (Γ'.obj (S.gen.obj i) ≅ A.up.obj (R'.obj i p))}

lemma Single.crossLine [PricingAPI] [PrismLaw] (a : S.Single)
    (w : S.Widening T r θ) (m : A.Good c) (h : u.Casing)
    (meet : ∃ z ∈ upper, s.route z ∈ L.tube)
    {q : T.gen ⟶ S.gen.post θ.h} (k : Widen.Pinned q)
    (src : T.CastLine s p (R.post A.up) Γ t x)
    (dst : S.CastLine s p (R'.post A.up) Γ' (r*t) y) :
    ∃ e : θ.h ⋙ Γ ≅ Γ', ∀ i vx vy,
      Γ.map (q.app i) ≫ e.hom.app (S.gen.obj i) ≫ (y i vy).hom =
        (x i vx).hom ≫ A.up.map (u.app i p) := by
  obtain ⟨f,hf,X,E,cx⟩ := src
  obtain ⟨g,hg,Y,B,cy⟩ := dst
  obtain ⟨_,l,eq⟩ := a.reassay w m h meet hf hg k X Y
  let Z := A.metal.atLine p
  let i : θ.h ⋙ Light.trace f p ≅ Light.trace g p := Functor.isoWhiskerRight l Z
  refine ⟨Functor.isoWhiskerLeft θ.h E.symm ≪≫ i ≪≫ B, fun j v vy => ?_⟩
  have b := eq j p v vy
  change Z.map (f.h.map (q.app j) ≫ l.hom.app (S.gen.obj j)) ≫ (Y.iso j p vy).hom =
    (X.iso j p v).hom ≫ A.up.map (u.app j p) at b
  erw [Functor.map_comp, Category.assoc, cy, cx, Iso.trans_hom, Iso.trans_hom, Category.assoc] at b
  change Γ.map _ ≫ (E.inv.app _ ≫ i.hom.app _ ≫ B.hom.app _) ≫ _ = _
  rw [← cancel_epi (E.hom.app _), ← E.hom.naturality_assoc, Category.assoc,
    E.hom_inv_id_app_assoc, Category.assoc]
  exact b

end OAI.NumberTheory.Langlands.LatticeModifications.Bedplate
