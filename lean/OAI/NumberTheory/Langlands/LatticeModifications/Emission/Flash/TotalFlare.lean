module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Flash.Flare
public import OAI.NumberTheory.Langlands.ULPlan.Total
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Flash: transfer of arrows to the total (fallback) presentation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Flash
open Filter
open scoped Ac

variable [Serre.Available.{0}]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {A : I → Heart} {b : U.Branch V} {B : J → Heart}
variable {F : Flash A b B}

local notation "P" => Heart.plan U A
local notation "Q" => Heart.plan V B
local notation "N" => Heart.plan U (fun i => Heart.step (b.over i) B)
local notation "Z" => Heart.plan (U.bind b.over) (fun ij => B (Sigma.snd ij))

namespace Place

variable {X Y : ∀ i, (A i).C} {X' Y' : ∀ j, (B j).C}
variable (x : F.Place X X') (y : F.Place Y Y')
variable (hx : (Heart.plan U A).ok X) (hy : (Heart.plan U A).ok Y)

/-- Placement from the total representatives. -/
def total :
    IsoA (F.left ((P).totalObj X)) (right b B ((Q).totalObj X')) :=
  (F.left.iso ((P).totalIso X hx)).trans
    ((x.iso hx).trans ((right b B).iso ((Q).totalIso X' (x.ok' hx))).symm)

private theorem totalMap {K : Type} {W : UFrame K} {H : K → Heart}
    {D : Ac.{0}} (G : AF (Heart.plan W H).cat D) {S T}
    (a : (Heart.plan W H).ok S) (c : (Heart.plan W H).ok T) (f) :
    let R := Heart.plan W H
    G.map (R.totalMap S T f) =
      (G.iso (R.totalIso S a)).hom ≫ₐ
      G.map (R.map (R.obj _ a) (R.obj _ c) f) ≫ₐ
      (G.iso (R.totalIso T c)).inv := by
  dsimp only
  rw [ULPlan.totalMap,dite_eq_left (And.intro a c),AF.map_seq,AF.map_seq]
  rfl

variable {x y} {f : ∀ i, Mor (X i) (Y i)}
variable {p : ∀ j, Mor (X' j) (X' j)} {g : ∀ j, Mor (X' j) (Y' j)}

theorem Rel.total (h : x.Rel y f g) :
    F.left.map ((P).totalMap _ _ f) ≫ₐ (y.total hy).hom =
      (x.total hx).hom ≫ₐ (right b B).map ((Q).totalMap _ _ g) := by
  have e := h.eq hx hy
  unfold lmap rmap at e
  rw [totalMap _ hx hy, totalMap _ (x.ok' hx) (y.ok' hy)]
  simp only [Place.total, IsoA.trans, IsoA.symm, Mor.seq_assoc,
    raₐ% IsoA.inv_hom, raₐ% e]

theorem Sail.total (h : x.Sail y f p g) :
    ((right b B).map ((Q).totalMap _ _ p)).IsIso ∧
    (right b B).map ((Q).totalMap _ _ p) ≫ₐ (x.total hx).inv ≫ₐ
      F.left.map ((P).totalMap _ _ f) ≫ₐ (y.total hy).hom =
      (right b B).map ((Q).totalMap _ _ g) := by
  obtain ⟨hi,e⟩ := h.eq hx hy
  unfold lmap rmap at e
  rw [totalMap _ hx hy, totalMap _ (x.ok' hx) (y.ok' hy), totalMap _ (x.ok' hx) (x.ok' hx)]
  refine ⟨.seq (IsoA.hom_isIso _) (hi.seq (IsoA.inv_isIso _)), ?_⟩
  rw [← e]
  simp only [Place.total,IsoA.trans,IsoA.symm,Mor.seq_assoc,raₐ% IsoA.inv_hom]

end Place
end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Flash
