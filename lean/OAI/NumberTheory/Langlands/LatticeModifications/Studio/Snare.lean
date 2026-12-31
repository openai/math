module

public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Waltz
public import OAI.NumberTheory.Langlands.LatticeModifications.Narrow
import OAI.NumberTheory.Langlands.LatticeModifications.Torsion.Slit.OnPlate
import OAI.NumberTheory.Langlands.AFExact

/-!
# High probes of period pairs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Studio

open DG Torsion _root_.CategoryTheory

variable {ι : Type} {U : Studio ι}

open Filter Probe

-- Control projection costs as in Narrow
set_option backward.isDefEq.lazyProjDelta false

theorem Drum.sample {x : U.seed.Obj} {a b : U.seed.edge x x} (d : U.Drum a b)
    {Y : Mint U.heart} {r} (y : Y.Good r) {p} (hp : U.roll.live x p)
    {C : Y.metal.C.Obj} {f g : C ⟶ C} (i : C ≅ Y.up.obj (U.roll.obj x p))
    (hi : f ≫ i.hom = i.hom ≫ Y.up.map (U.roll.stroke a p))
    (ki : g ≫ i.hom = i.hom ≫ Y.up.map (U.roll.stroke b p)) :
    Nonempty (Slit Y.metal.C.triCat f g) := by
  obtain ⟨h,k⟩ := d p hp
  obtain ⟨s⟩ := Slit.in_heart (y.exact.map_exact h) (y.exact.map_exact k)
  exact ⟨s.dress i hi ki⟩

variable {C : DGCat.{0}} {g : U.seed.Rep C.Obj} {Y : Mint U.heart}
  {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ ι} {P : U.test.Pencil d s}
  {j : Light C Y.metal d}


theorem Drum.high {x} {a b : U.seed.edge x x} (k : U.Drum a b)
    {r} (y : Y.Good r) (e : Light.Draws j ((U.film P).post Y.up) g) (h : U.High P) :
    ∀ᶠ t in atTop, Nonempty (Slit Y.metal.C.triCat ((j.eval t).map (g.map a))
      ((j.eval t).map (g.map b))) := by
  obtain ⟨v⟩ := e
  filter_upwards [eventually_map.mp (h x)] with t ht
  exact k.sample y ht ((v.vertex x).iso (bundle d t) ht)
    (v.naturality a _ ht ht) (v.naturality b _ ht ht)

theorem High.lit [PrismLaw] (h : U.High P) {r} (y : Y.Good r)
    (e : Light.Draws j ((U.film P).post Y.up) g) (x) :
    j.Lit (g.obj x) :=
  Light.lit e.some y.metal h x

end Studio
end OAI.NumberTheory.Langlands.LatticeModifications
