module

public import OAI.NumberTheory.Langlands.LatticeModifications.Panel
public import OAI.NumberTheory.Langlands.LatticeModifications.UpperColumn
public import OAI.NumberTheory.Langlands.LatticeModifications.LatCoset
public import OAI.NumberTheory.Langlands.AG.Grass.BlockBasis.BlockCell

/-! # Axes and standard patch of a panel at perfect points -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type}
    {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]

namespace Lat
omit [PerfectRing k p]

variable {L : Lat p n A} {g : MatUnit n (Ghost p A)}

def shaft (h : ofFrame g = L) (i : Fin n) : L.sub :=
  (coords h).symm (Pi.single i 1)

lemma shaft_val (h : ofFrame g = L) (i : Fin n) : (shaft h i).val = g.shaft i := by
  rw [shaft,coords_symm,Columns.build_single]
  exact funext fun j => (MatUnit.shaft_apply g i j).symm

lemma mem_low (s : Step n E) (g : MatUnit n (Ghost p A)) (i : Fin n)
    (h : ¬ s.High s.factor i) :
    g.shaft i ∈ (shrinkBy s.grShift
      (ofFrame (g * s.diag (power p A 1) s.factor))).sub := by
  classical
  rw [mem_shrink]
  suffices scale (-s.grShift) (g.shaft i) =
      MatUnit.shaft (g * s.diag (power p A 1) s.factor) i by
    rw [this,← shaft_val rfl]
    exact Subtype.prop _
  funext j
  rw [scale_apply,Pi.smul_apply,MatUnit.shaft_apply,MatUnit.shaft_apply,Units.val_mul]
  change _ = (g.val * Gauge.matrix (s.diag (power p A 1)) s.factor) j i
  rw [s.matrix_diag, Matrix.mul_diagonal, smul_eq_mul,mul_comm]
  cases d : s.down <;> simp [Step.High,d] at h <;> simp [Step.grShift,d,h,power,not_lt.mpr]

end Lat

namespace lat

variable {x : lat p k n A} {y : lat p k n B} {g : MatUnit n (Ghost p A)}

def axes (h : (Lat.ofFrame g).pt = x) :
    Module.Basis (Fin n) A ((red p k n).obj x) :=
  (Pi.basisFun A _).map
    ((Lat.coordsRed (lattice_eq h)).symm.trans (redEquiv (pt_lattice x)))

lemma axes_val (h : (Lat.ofFrame g).pt = x) (i : Fin n) :
    axes h i = residue (pt_lattice x) (Lat.shaft (lattice_eq h) i) := by
  rw [axes, Module.Basis.map_apply,Pi.basisFun_apply,LinearEquiv.trans_apply,
    ← redEquiv_red]
  congr 1
  apply (Lat.coordsRed (lattice_eq h)).injective
  rw [LinearEquiv.apply_symm_apply,Lat.coordsRed_red,Lat.shaft,LinearEquiv.apply_symm_apply]
  ext j
  by_cases e : j = i <;> simp [e]

lemma axes_map (h : (Lat.ofFrame g).pt = x) (φ : A ⟶ B)
    {g' : MatUnit n (Ghost p B)}
    (e : g' = MatUnit.map (Ghost.map φ.hom.toRingHom) g)
    (h' : (Lat.ofFrame g').pt = y) (a) (i) :
    (red p k n).map φ a (axes h i) = axes h' i := by
  rw [axes_val,axes_val]
  apply map_residue
  intro j
  rw [Lat.shaft_val, Lat.shaft_val,e,MatUnit.shaft_map]
  rfl

end lat

namespace chain

open Algebra.Langlands

variable [Finite E] {s : Step n E}

lemma patch (c : chain p k [s] A) (g : MatUnit n (Ghost p A))
    {x : latSpace p k n E A} (e : c.src = x) (h : (Lat.ofFrame g).pt = x s.factor)
    (v : s.UpperIdx → A)
    (ht : c.tgt s.factor =
      (Lat.ofFrame (g *
        s.upper (algebraMap (WittVector p A) _ ∘ WittVector.teichmuller p ∘ v) s.factor *
        s.diag (Lat.power p A 1) s.factor)).pt) :
    (panel ..).app c =
      ⟨x, BlockCell.pt (lat.axes h) _ v s.card_high_grRank⟩ := by
  subst x
  refine congrArg (Grass.Point.mk (M := latSpace.red p k n s.factor) _)
    (BlockCell.unique (lat.axes h) _ v s.card_high_grRank ((panel ..).app c).pt ?_)
  intro j
  let w := WittVector.teichmuller p ∘ v
  let t := algebraMap (WittVector p A) (Ghost p A) ∘ w
  let a := Lat.shaft (lat.lattice_eq h)
  let l := a j + ∑ i, w (i,j) • a i
  have hl : BlockCell.rel (lat.axes h) _ v j = lat.residue (lat.pt_lattice _) l := by
    simp [BlockCell.rel,lat.axes_val,l,a,LinearMap.map_smulₛₗ,w]
  rw [hl]
  apply (panel_test c l).mpr
  have he : l.val = MatUnit.shaft (g * s.upper t s.factor) j := by
    rw [s.shaft_mul_upper]
    simp [l,a,Lat.shaft_val,t]
  rw [he,ht, lat.lattice_pt]
  exact Lat.mem_low s _ _ j.property

end chain
end OAI.NumberTheory.Langlands.LatticeModifications

