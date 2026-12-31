module
public import OAI.NumberTheory.Langlands.Reservoir.Timber
public import OAI.NumberTheory.Langlands.Cloud.WidenCloud

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac
open _root_.CategoryTheory TriCat DG
open LatticeModifications PIT Bench
open Filter Topology
open scoped Real

variable {I D : Type} [AddCommGroup D] {R : River I} {b : R.Boat}
  {H : Hedge b.M} {eff : D → Prop}

local notation "U" => H.st.U
local notation "G" => H.grove.seeds eff

open Supply
variable [Wires.ExtensionKit.{0, 0}]

private lemma fit (A : Cloud) [QLinear A.C] {d w : Width} (h : d ≤ w)
    {X : A.bench.N} {f g : A.bench.Arr X X}
    (hf : A.center.W.Period f d) (hg : A.center.W.Period g (w-d : ℝ)) :
    (A.slide h).Fits f g :=
  A.slide_fits h ⟨hf.rank, hf.delay, hf.reaches⟩ ⟨hg.rank, hg.delay, hg.reaches⟩

/-- Ready for `WireFits` at constant year-pair. -/
lemma sounding {d w : Width} (h : d ≤ w) {x : (G).Obj} {p q : (G).edge x x}
    (hp : Anchor d x p) (hq : Anchor (w-d : ℝ) x q) :
    ∀ᶠ i in (U).f, ∃ f g : (R.bench i).Arr (x.1.1.aux i) (x.1.1.aux i),
      (H.grove.shoot _ p).val i = Ent.ofEq _ _ rfl f ∧
      (H.grove.shoot _ q).val i = Ent.ofEq _ _ rfl g ∧
      ((R.A i).slide h).Fits f g := by
  obtain ⟨o, f, hf, p, rfl⟩ := hp
  obtain ⟨o', g, hg, q, rfl⟩ := hq
  exact (p.and q).mono fun i t => ⟨f i, g i, rfl, rfl, fit (R.A i) h t.1 t.2⟩

end OAI.NumberTheory.Langlands.Reservoir

end
end
