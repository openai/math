module

public import OAI.NumberTheory.Langlands.LatticeModifications.Distance

/-! # Testing lattice relations on perfect points -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {A B : CommAlgCat.{0} k}
variable {u v w : List (Step n E)} {X : Space k}

namespace lat

lemma hom_ext {Y : Space k} [ZariskiSep Y] {f g : lat p k n ⟶ Y}
    (h : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (L : Lat p n A),
      f.app L.pt = g.app L.pt) : f = g :=
  (Lat.onPerfect p k n).hom_ext h

lemma eta_eq (L : Raw p k n A) :
    (eta p k n).app L = (lat p k n).map (core.proj p A) (Lat.pt (A := core p A) L) :=
  ((Lat.onPerfect p k n).proj_point L).symm

lemma monotone (f : lat p k n ⟶ lat p k n)
    (hf : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p],
      Monotone (fun L : Lat p n A => f.app L.pt)) :
    Monotone (f.app (A := A)) := by
  intro x y h
  exact le_local (((le_def ..).mp h).mono (by
    rintro _ φ ⟨u,v,eu,ev,h⟩
    rw [← f.naturality, ← f.naturality, ← eu, ← ev, eta_eq, eta_eq, f.naturality, f.naturality]
    exact map_le _ (hf _ h)))

lemma down_local {x y : lat p k n A} {r : ℕ}
    (h : ZLocal A fun φ => Down r ((lat p k n).map φ x) ((lat p k n).map φ y)) : Down r x y :=
  perfectGen_saturated _ _ h

lemma mapsDown (f : lat p k n ⟶ lat p k n) (r : ℕ)
    (hf : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (L M : Lat p n A),
      Lat.Down r L M → Down r (f.app L.pt) (f.app M.pt))
    {x y : lat p k n A} (h : Down r x y) : Down r (f.app x) (f.app y) := by
  apply down_local
  apply h.mono
  rintro _ φ ⟨C, _, ψ, ⟨x',y'⟩, e, L, M, hm, hx, hy⟩
  cases hx; cases hy
  obtain ⟨u,v⟩ := Prod.mk.inj e
  rw [← f.naturality, ← f.naturality, ← u, ← v, f.naturality, f.naturality]
  exact (hf C L M hm).map ψ

lemma shrink_hom (f : lat p k n ⟶ lat p k n)
    (hf : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p],
      ShrinkHom (fun L : Lat p n A => f.app L.pt)) :
    ShrinkHom (f.app (A := A)) where
  mono := monotone f (fun A _ => (hf A).mono)
  shrink i x := by
    have e : shrink p k n i ≫ f = f ≫ shrink p k n i :=
      hom_ext fun A _ L => by
        rw [comp_app, comp_app, shrink_app, shrink_app, ← Lat.shrinkHom_pt.shrink]
        exact (hf A).shrink i L
    exact congrArg (·.app x) e

end lat
end OAI.NumberTheory.Langlands.LatticeModifications
