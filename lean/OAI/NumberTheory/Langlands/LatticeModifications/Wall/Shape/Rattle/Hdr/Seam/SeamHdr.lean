module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hdr
public import OAI.NumberTheory.Langlands.AG.GD.GDRestrict

/-!
# Price seam on the special fibre
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hdr

open AG Ordnance _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {A : Ordnance S} {r : S.Rattle} {h : r.Hdr A}
variable {O : Layer S} {M : Model O A.T}
variable {P : Layer r.dst} {T : Trait r.dst} {N : Model P T}
variable {U : Space R.k} {f : U ⟶ M.special.space} {g : U ⟶ N.special.space}

/-- Compatibility of corrected price and right price on the special fibre. -/
def Seam (h : r.Hdr A) (a : M.Map h.M)
    (G : GD.Map (M.special.gd.restrict f) N.special.gd g) : Prop :=
  ∀ w, EPicR.pull (M.special.gd.restrictMap f) (EPicR.pull a.special.gdMap (h.price w)) =
    EPicR.pull G (N.farm.hrz (w ∘ r.perm.symm))

namespace Seam

variable {a : M.Map h.M} {G : GD.Map (M.special.gd.restrict f) N.special.gd g}
variable {L : Layer S} {X : A.Cell L}

lemma right (hv : h.toHeat.Valid) (b : A.Body)
    (hx : h.On X) (ha : a.layer.e = 1)
    (u : X.M.Map M) (hu : u.layer.e = 1)
    (w) :
    EPicR.pull u.special.gdMap (EPicR.pull a.special.gdMap (h.price w)) =
      h.right X hx w := by
  rw [h.right_eq]
  have e := hx.map_uniq b hv (u.trans a) (by change u.layer.e * _ = _; rw [hu, one_mul]; exact ha)

  change _ = EPicR.pull hx.map.special.gdMap _
  rw [← e, ← EPicR.pull_comp]
  change _ = EPicR.pull (u.special.trans a.special).gdMap _
  rw [Special.Map.gd_trans]; rfl

lemma criterion (hs : h.Seam a G)
    (hv : h.toHeat.Valid) (b : A.Body) (hm : h.min ≤ O.level)
    (ha : a.layer.e = 1) (ea : M.act.Equivariant h.M.act a.map)
    (w') :
    ∃ β : EPicR M.special.gd, EPicR.pull (M.special.gd.restrictMap f) β =
      EPicR.pull G (N.farm.hrz w') ∧
      ∀ {L} (X : A.Cell L) (u : X.M.Map M), u.layer.e = 1 →
        X.M.act.Equivariant M.act u.map →
          ∃ hx : h.On X, EPicR.pull u.special.gdMap β = h.right X hx (w' ∘ r.perm) := by
  refine ⟨_,?_,fun X u hu eu => ⟨?_,right hv b _ ha _ hu _⟩⟩
  · simpa only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using hs (w' ∘ r.perm)
  · refine ⟨hm.trans (ENat.natCast_le_natCast.mp u.layer.le),u.trans a,?_,eu.trans ea⟩
    change u.layer.e * _ = 1
    rw [hu,one_mul]
    exact ha

end Seam
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hdr
