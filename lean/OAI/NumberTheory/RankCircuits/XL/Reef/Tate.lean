module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Weave
public import OAI.NumberTheory.RankCircuits.XL.Reef.Uniform
public import OAI.NumberTheory.RankCircuits.EC.Ratio
public import OAI.NumberTheory.RankCircuits.XL.North.Global
public import OAI.NumberTheory.RankCircuits.XL.North.Axis
import OAI.NumberTheory.RankCircuits.Analytic.HW.Model

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal
open scoped Matrix
variable {p : Nat.Primes} {G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {E E' : WeierstrassCurve ℚ} {V W : GRep p}

namespace LoomWork
open OAI.NumberTheory.RankCircuits.EC (Grid)

variable {n : ℕ} [NeZero n]

private lemma pair_nat (a b : ℕ) :
    (Grid.ofPair ((a : ZMod n), b) : EC.Pt) =
      EC.pr (EC.Z.mk ((a:ℝ)/n) ((b:ℝ)/n)) := by
  simpa using! Grid.pair_intCast (n := n) a b

private lemma hz : (arch (zeta n)) ^ n = 1 := by
  rw [← map_pow,(primitive_zeta (NeZero.ne n)).pow_eq_one,map_one]

private lemma pair_chi (a b c d : ZMod n) :
    Grid.chi n (Grid.ofPair (c,d)) (Grid.ofPair (a,b)) =
      arch (zeta n) ^ (a*d-b*c).val := by
  have sur (x : ZMod n) : ∃ i : ℕ, (i : ZMod n) = x := ⟨_, ZMod.natCast_zmod_val _⟩
  obtain ⟨a,rfl⟩ := sur a
  obtain ⟨b,rfl⟩ := sur b
  obtain ⟨c,rfl⟩ := sur c
  obtain ⟨d,rfl⟩ := sur d
  have bb (i j : ℕ) :
      EC.bar (EC.Z.mk ((i:ℝ)/n) ((j:ℝ)/n)) = EC.Z.mk ((i:ℝ)/n) ((j:ℝ)/n) := by
    apply EC.bar_grid (NeZero.ne n)
    rw [← pair_nat]
    exact (Grid.ofPair ((i : ZMod n), j)).prop
  rw [Grid.chi_eq (pair_nat c d).symm (pair_nat a b).symm, EC.phase_def,
    bb,bb,EC.Z.area, EC.Z.u_mk,EC.Z.u_mk,EC.Z.v_mk,EC.Z.v_mk]
  rw [← Nat.cast_mul, ← Nat.cast_mul, sub_eq_add_neg ((a*d : ℕ) : ZMod n),
    root_add hz, root_neg hz, root_nat hz, root_nat hz, arch_zeta]
  simp only [EC.turn,AddChar.coe_mk,← Complex.exp_nat_mul]
  rw [← Complex.exp_neg, ← Complex.exp_add]
  apply congrArg Complex.exp
  have : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  push_cast
  field_simp
  ring

variable (p : Nat.Primes)

def cell (k : ℕ) : Lane p →+ Grid (p.val^k) where
  toFun v := Grid.ofPair (mask p k v 0, mask p k v 1)
  map_zero' := by rw [map_zero]; exact map_zero (Grid.ofPair (n := p.val^k))
  map_add' v w := by rw [map_add, ← map_add Grid.ofPair]; rfl

lemma cell_chi (k : ℕ) (v w : Lane p) :
    Grid.chi _ (cell p k w) (cell p k v) =
      arch (zeta (p.val^k)) ^ (Auto.residue p k (v 0 * w 1 - v 1 * w 0)).val := by
  rw [map_sub,map_mul,map_mul]
  exact pair_chi _ _ _ _

lemma cell_surjective (k : ℕ) : Function.Surjective (cell p k) := by
  intro P
  obtain ⟨⟨a,b⟩, rfl⟩ := Grid.ofPair.surjective P
  obtain ⟨v,hv⟩ := mask_surjective p k ![a,b]
  refine ⟨v,?_⟩
  change Grid.ofPair (mask p k v 0, mask p k v 1) = _
  rw [hv]; rfl

lemma cell_compat (k : ℕ) (v : Lane p) :
    (cell p k v : EC.Pt) = p.val • (cell p (k+1) v : EC.Pt) := by
  let f (i : Fin 2) := (mask p (k+1) v i).val
  have e {j} (hj : j ≤ k+1) (i) : mask p j v i = f i := by
    let s := ZMod.castHom (pow_dvd_pow p.val hj) (ZMod (p.val^j))
    have h : mask p (k+1) v i = f i := (ZMod.natCast_zmod_val _).symm
    calc mask p j v i
        = s (mask p (k+1) v i) := (Auto.castHom_residue p hj (v i)).symm
      _ = _ := (congrArg s h).trans (map_natCast ..)
  have E {j} (hj : j ≤ k+1) :
      cell p j v = Grid.ofPair (f 0, f 1) := by
    rw [← e hj, ← e hj]; rfl
  rw [E (Nat.le_succ k),E le_rfl,pair_nat,pair_nat,← map_nsmul]
  apply congrArg EC.pr
  have hp : (p.val:ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  apply EC.Z.ext <;> simp [pow_succ] <;> field_simp

def torus : Mesh p EC.Pt where
  node k := (EC.grid _).subtype.comp (cell p k)
  compat := cell_compat p
  kernel k v := by
    rw [← mask_eq_zero]
    change (Grid.ofPair (mask p k v 0, mask p k v 1) : EC.Pt) = (↑(0 : Grid (p.val^k))) ↔ _
    rw [Subtype.val_injective.eq_iff,map_eq_zero_iff _ Grid.ofPair.injective]
    constructor
    · intro h
      funext i
      fin_cases i
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    · intro h; rw [h]; rfl
  full k P hp := by
    obtain ⟨v,hv⟩ := cell_surjective p k ⟨P,hp⟩
    exact ⟨v,congrArg Subtype.val hv⟩

variable (M : EC.Model)

lemma det (g : Gal(ℂ/ℚ)) (A : Mat ℤ_[p])
    (ha : ∀ k v, M.auto g.toRingEquiv ((torus p).node k v) = (torus p).node k (A *ᵥ v)) :
    A.det = (cycl p (resC g) : ℤ_[p]) := by
  refine (cycl_ext p _ _ fun k => ?_).symm
  change ∀ k v, M.auto g.toRingEquiv (cell p k v) = ↑(cell p k (A *ᵥ v)) at ha
  have e := M.chi_natural (ha k (Pi.single 1 1)) (ha k (Pi.single 0 1))
  rw [cell_chi,cell_chi,Matrix.mulVec_single_one,Matrix.mulVec_single_one] at e
  rw [Pi.single_eq_same,Pi.single_eq_same,Pi.single_eq_of_ne (by decide : (1:Fin 2) ≠ 0),
      zero_mul, sub_zero, mul_one, map_one, root_one hz] at e
  rw [show A.det = A 0 0 * A 1 1 - A 1 0 * A 0 1 by rw [Matrix.det_fin_two]; ring]
  apply arch.injective
  rw [arch_resC,map_pow]
  exact e

lemma tate_berth [Geometry] [E.IsElliptic] (b : Berth M.T (spread E ℂ)) :
    ∃ V : GRep p, Realizes E V := by
  have hw (g : Gal(ℂ/ℚ)) (P) :
      b.equiv (M.auto g.toRingEquiv P) = Pt.act (g : ℂ →+* ℂ) (b.equiv P) := by
    apply Pt.ext <;> simp [b.x_equiv,b.y_equiv]
  obtain ⟨r,hr⟩ := Mesh.pull (Geometry.fibrous (spread E QB)) (Geometry.fibrous (spread E ℂ))
    (Pt.act arch) (Pt.act_injective arch) ((torus p).transport b.equiv)
  change ∀ k v, Pt.act arch (r.node k v) = b.equiv ((torus p).node k v) at hr
  obtain ⟨ρ,hc,ha⟩ := r.galois
  refine ⟨⟨ρ,hc,?_⟩,⟨r,ha⟩⟩
  intro g
  obtain ⟨g,rfl⟩ := surjective_resC g
  refine det p M g _ (fun k v => ?_)
  apply b.equiv.injective
  rw [hw, ← hr, ← hr, ← ha]
  apply Pt.ext <;> simp [arch_resC]

end LoomWork

open WeierstrassCurve in
/-- Tate representation with cyclotomic determinant. -/
theorem tate [Geometry] (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) :
    ∃ V : GRep p, Realizes E V := by
  obtain ⟨W,⟨h1,h2,h3,hd⟩,c,hc⟩ := HW.exists_short E
  have hdisc : 4*W.a₄^3 + 27*W.a₆^2 ≠ 0 := by
    intro h
    apply hd
    rw [Δ,b₂,b₄,b₆,h1,h2,h3]
    linear_combination -16*h
  obtain ⟨T,hT⟩ := EC.exists_fits hdisc
  have b : Berth T (spread (c • E) ℂ) := by
    rw [hc]
    constructor <;> simp [spread,hT.A,hT.B,h1,h2,h3]
  obtain ⟨V,hV⟩ := LoomWork.tate_berth p hT.model b
  exact ⟨V,hV.change c⁻¹ (inv_smul_smul ..)⟩

end OAI.NumberTheory.RankCircuits.XL.Reef
