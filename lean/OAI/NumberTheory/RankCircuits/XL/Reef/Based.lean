module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Tate

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal
open scoped Matrix
variable {p : Nat.Primes} {G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {E E' : WeierstrassCurve ℚ} {V W : GRep p}

namespace Mesh
variable (m : Mesh p G)

private lemma change_basis (b : Leaf p →+ G) (hb : Function.Injective b) :
    ∃ B : Mat (ZMod p), IsUnit B ∧ ∀ x, m.residue (B *ᵥ x) = b x := by
  have hk (x : Leaf p) : p.val • x = 0 := by
    funext i
    rw [Pi.smul_apply,nsmul_eq_mul,CharP.cast_eq_zero,zero_mul]
    rfl
  choose y hy using fun x => m.residue_full (b x) (by rw [← map_nsmul,hk,map_zero])
  let f : Leaf p →+ Leaf p :=
    ⟨⟨y,m.residue_injective (by rw [hy,map_zero,map_zero])⟩,
      fun x z => m.residue_injective (by rw [hy,map_add,map_add,hy,hy])⟩
  let B := LinearMap.toMatrix' (f.toZModLinearMap p)
  have hB (x) : m.residue (B *ᵥ x) = b x := by
    rw [LinearMap.toMatrix'_mulVec]
    exact hy x
  refine ⟨B, Matrix.mulVec_injective_iff_isUnit.mp (fun x z hx => hb ?_), hB⟩
  rw [← hB, ← hB, hx]

open Matrix in
def turn (A : (Mat ℤ_[p])ˣ) : Mesh p G where
  node k := (m.node k).comp ((toLin' A.val).toAddMonoidHom)
  compat k v := m.compat k _
  kernel k v := by
    change m.node k (A.val *ᵥ v) = 0 ↔ _
    rw [m.kernel]
    constructor
    · rintro ⟨w,hw⟩
      use (A⁻¹).val *ᵥ w
      rw [← mulVec_smul, ← hw, mulVec_mulVec, Units.inv_mul, one_mulVec]
    · rintro ⟨w,rfl⟩
      exact ⟨_,mulVec_smul ..⟩
  full k P hp := by
    obtain ⟨v,rfl⟩ := m.full k P hp
    use (A⁻¹).val *ᵥ v
    change m.node k (A.val *ᵥ _) = m.node k v
    rw [mulVec_mulVec,Units.mul_inv,one_mulVec]

lemma turn_basis (b : Leaf p →+ G) (hb : Function.Injective b) :
    ∃ A : (Mat ℤ_[p])ˣ, (m.turn A).residue = b := by
  obtain ⟨B,hu,hB⟩ := m.change_basis b hb
  have lift : ∃ A : Mat ℤ_[p], PadicInt.toZMod.mapMatrix A = B := by
    use Matrix.of (fun i j => (B i j).val)
    ext i j
    exact (map_natCast PadicInt.toZMod _).trans (ZMod.natCast_zmod_val _)
  obtain ⟨A,rfl⟩ := lift
  have ua : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, Auto.padic_isUnit,RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  obtain ⟨A,rfl⟩ := ua
  refine ⟨A,DFunLike.ext _ _ fun x => ?_⟩
  obtain ⟨v,rfl⟩ := flush_surjective x
  rw [residue_flush,← hB]
  change m.node 1 (A.val *ᵥ v) = _
  rw [← m.residue_flush]
  exact congrArg m.residue (funext fun i => PadicInt.toZMod.map_mulVec _ _ i)

end Mesh

theorem based [Geometry] [E.IsElliptic]
    (b : Leaf p →+ Pt (spread E QB)) (hb : Function.Injective b) :
    ∃ (V : GRep p) (r : Realization E V), r.residue = b := by
  obtain ⟨V,⟨r⟩⟩ := tate E p
  obtain ⟨A,rfl⟩ := r.turn_basis b hb
  obtain ⟨ρ,hc,ha⟩ := (r.turn A).galois
  refine ⟨⟨ρ,hc,fun g => ?_⟩, ⟨_,ha⟩,rfl⟩
  have cr : V.rho g * A.val = A.val * ρ g := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    refine r.detect (fun k => ?_)
    rw [← r.action]
    exact ha g k _
  have ed := congrArg Matrix.det cr
  rw [Matrix.det_mul,Matrix.det_mul,V.det,mul_comm _ (A.val.det)] at ed
  exact mul_left_cancel₀ ((Matrix.isUnit_iff_isUnit_det _).mp A.isUnit).ne_zero ed.symm

end OAI.NumberTheory.RankCircuits.XL.Reef
