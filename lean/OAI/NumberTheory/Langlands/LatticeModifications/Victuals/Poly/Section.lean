module

public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly.Cone
public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly.Projection
import OAI.NumberTheory.Langlands.AG.AffSpace.Affine

/-!
# Homogeneous realization of sections by generators
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly

open AG _root_.CategoryTheory Space QC

variable {k : Type} [Field k] {ι : Type} {X Y : Space k}
variable {L : Line X} (f : X ⟶ Y) (t : ι → L.sheaf.Sec)

private lemma aff (hy : IsAffine Y) (ι : Type) : IsAffine (AffSpace Y ι) := by
  obtain ⟨A, ⟨e⟩⟩ := hy
  refine ⟨_, ⟨(asIso (AffSpace.ofSpec A ι)) ≪≫ ?_⟩⟩
  exact
    { hom := AffSpace.map e.hom ι
      inv := AffSpace.map e.inv ι
      hom_inv_id := by rw [← AffSpace.map_comp, e.hom_inv_id, AffSpace.map_id]
      inv_hom_id := by rw [← AffSpace.map_comp, e.inv_hom_id, AffSpace.map_id] }

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

theorem form [Infinite k] [ProperDescent k]
    (hy : IsAffine Y) (h : UniversallyClosed f)
    (gen : Generates t) (sep : Separates f t)
    (s : L.sheaf.Sec) :
    ∃ n : ℕ, ∃ P : Form Y ι, Homogeneous P (p ^ n) ∧
      ∀ {K : CommAlgCat.{0} k}, IsField K → ∀ (x : X K) (e : L.Frame x),
        read P (f.app x) (fun i => e.coeff ((t i).eval x)) = e.coeff (s.eval x) ^ (p ^ n) := by
  let u := AffSpace.π X ι
  let g := AffSpace.map f ι
  have sep' : Separates (L := L.pull u) g (fun i => (t i).pull u) := by
    intro K hk x y e c nz hx hy
    have e' : (f.app x.1, x.2) = (f.app y.1, y.2) := e
    have q := congrArg Prod.snd e'
    exact Prod.ext (sep hk _ _ (congrArg Prod.fst e') _ nz hx hy) q
  obtain ⟨n, a, ha⟩ := cone (L := L.pull u) g (fun i => (t i).pull u) p (aff hy _)
    (h.base (AffSpace.isPullback f ι).flip) (gen.pull _) sep' (s.pull u) (AffSpace.coord Y)
  refine ⟨n, _, homogeneous_project a _, ?_⟩
  intro K hk x e
  let := hk.toField
  have : Infinite K := Infinite.of_injective _ (algebraMap k K).injective
  refine read_project a _ _ fun r => ?_
  let y : AffSpace X ι K := (x, fun i => r * e.coeff ((t i).eval x))
  rw [← mul_pow]
  exact ha hk y (Line.Frame.pull u e) r (fun _ => rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly
