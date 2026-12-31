module

public import OAI.NumberTheory.Langlands.LatticeModifications.TagsResidue
public import OAI.NumberTheory.Langlands.Witt.Laurent.Order
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Degree on the reduction of a lattice
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG _root_.OAI.NumberTheory.Langlands.Witt Matrix

variable {n p : ℕ} {E : Type} [Fact p.Prime]

namespace Residual

variable {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  {ι : Type} [Fintype ι] [DecidableEq ι]

def degree (g : GL ι (Laurent p k)) : ℤ :=
  g.val.det.ord.untopD 0

lemma ord_det (g : GL ι (Laurent p k)) :
    g.val.det.ord = ↑(degree g) := by
  obtain ⟨a,h⟩ := Laurent.exists_ord_eq (GeneralLinearGroup.det g).ne_zero
  change g.val.det.ord = _ at h
  rw [degree, h]
  rfl

lemma degree_mul (g h : GL ι (Laurent p k)) :
    degree (g * h) = degree g + degree h := by
  apply WithTop.coe_injective
  rw [WithTop.coe_add, ← ord_det, ← ord_det, ← ord_det,
    Units.val_mul, det_mul, Laurent.ord_mul]

lemma degree_one : degree (1 : GL ι (Laurent p k)) = 0 := by
  simpa using (degree_mul (1 : GL ι (Laurent p k)) 1)

lemma degree_of (g : GL ι (WittVector p k)) :
    degree (GeneralLinearGroup.map Laurent.of g) = 0 := by
  have nn (x : GL ι (WittVector p k)) :
      0 ≤ degree (GeneralLinearGroup.map Laurent.of x) := by
    rw [← WithTop.coe_le_coe, ← ord_det, Laurent.le_ord_iff]
    change ((Laurent.of.mapMatrix x.val).det).Fil _
    rw [← RingHom.map_det]
    exact Laurent.fil_of _
  have h := degree_mul (GeneralLinearGroup.map Laurent.of g) (GeneralLinearGroup.map Laurent.of g⁻¹)
  rw [← map_mul, mul_inv_cancel, map_one, degree_one] at h
  linarith [nn g, nn g⁻¹]

end Residual

section

variable {k : Type} [Field k] [CharP k p] [PerfectRing k p]

def Coset.degreeAt (x : Coset n E (WittVector p k) (Laurent p k)) (e : E) : ℤ :=
  lift (fun g ↦ Residual.degree (g e))
    (by
      intro g h
      change Residual.degree (g e * GeneralLinearGroup.map Laurent.of (h e)) = _
      rw [Residual.degree_mul, Residual.degree_of, add_zero]) x

lemma Coset.degreeAt_mk (g : Gauge n E (Laurent p k)) (e : E) :
    (mk (WittVector p k) g).degreeAt e = Residual.degree (g e) := rfl

end

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharP K p] [PerfectRing K p]
local notation "A" => WittVector p (unitBall K)

def Coset.redDegree (x : Coset n E A (Frame p K)) : ℤ :=
  ∑ᶠ e, x.red.degreeAt e

lemma Coset.redDegree_mk (g : Gauge n E (Frame p K)) :
    (mk A g).redDegree =
      ∑ᶠ e, Residual.degree (GeneralLinearGroup.map (Frame.red p K) (g e)) := rfl

lemma Coset.Close.redDegree {x y : Coset n E A (Frame p K)} {s : ℝ}
    (h : Coset.Close (Tags.depth p K s) x y) (hs : 0 < s) :
    x.redDegree = y.redDegree := by
  unfold Coset.redDegree; rw [h.red hs]

def Tags.String.redDegree {P : Profile n E} {D : Tags P A (Frame p K)}
    (x : D.String) : ℤ :=
  (x.lat (Fin.last _)).redDegree

end OAI.NumberTheory.Langlands.LatticeModifications
