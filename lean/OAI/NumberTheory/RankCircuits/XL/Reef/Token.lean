module
public import OAI.NumberTheory.RankCircuits.XL.North.Axis
public import OAI.NumberTheory.RankCircuits.XL.Reef.Weave

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal
open scoped Matrix
namespace Jet

variable {p : Nat.Primes} {k : ℕ}

def area (v w : Lane p) := v 0 * w 1 - v 1 * w 0

def token (k : ℕ) (v w : Lane p) : QB :=
  zeta (p.val^k) ^ (Auto.residue p k (area v w)).val

lemma root_ok (p : Nat.Primes) (k : ℕ) : zeta (p.val^k) ^ (p.val^k) = 1 :=
  (primitive_zeta (NeZero.ne _)).pow_eq_one

lemma token_pow (k) (v w : Lane p) : token k v w ^ (p.val^k) = 1 := by
  rw [token,pow_right_comm,root_ok,one_pow]

@[simp] lemma token_zero (k) (v : Lane p) : token k v 0 = 1 := by simp [token,area]

lemma token_add (k) (v w z : Lane p) : token k v (w+z) = token k v w * token k v z := by
  have : area v (w+z) = area v w + area v z := by
    simp only [area,Pi.add_apply]; ring
  rw [token,this,map_add,root_add (root_ok ..)]
  rfl

lemma token_add_left (k) (v w z : Lane p) : token k (v+w) z = token k v z * token k w z := by
  have : area (v+w) z = area v z + area w z := by
    simp only [area,Pi.add_apply]; ring
  rw [token,this,map_add,root_add (root_ok ..)]
  rfl

lemma token_lift (k) (v w : Lane p) : token (k+1) (p.val • v) w = token k v w := by
  have h : area (p.val • v) w = p.val * area v w := by
    simp only [area,Pi.smul_apply,nsmul_eq_mul]; ring
  have hz : zeta (p.val^(k+1)) ^ p.val = zeta (p.val^k) := by
    rw [pow_succ',zeta_pow p.prop.ne_zero]
  rw [token,token,h,map_mul,map_natCast,root_mul (root_ok ..),root_nat (root_ok ..),hz,
      ← Auto.castHom_residue p (Nat.le_succ k), root_cast (root_ok ..)]

lemma token_congr {v w z : Lane p} (h : mask p k w = mask p k z) :
    token k v w = token k v z := by
  have he (i) : Auto.residue p k (w i) = Auto.residue p k (z i) := congrFun h i
  simp only [token,area,map_sub,map_mul,he]

lemma token_detect {w : Lane p} (h : ∀ v, token k v w = 1) : mask p k w = 0 := by
  have ha (v) : Auto.residue p k (area v w) = 0 :=
    root_injective (primitive_zeta (NeZero.ne _)) ((h v).trans (by simp))
  funext i
  change Auto.residue p k (w i) = 0
  fin_cases i
  · simpa [area] using ha ![0,1]
  · simpa [area] using ha ![1,0]

lemma token_ne (k) (v w : Lane p) : token k v w ≠ 0 := by
  intro h
  exact zero_ne_one ((zero_pow (NeZero.ne _)).symm.trans ((congrArg (· ^ (p.val^k)) h.symm).trans
    (token_pow k v w)))

lemma token_action (W : GRep p) (g : GQ) (k) (v w : Lane p) :
    g (token k v w) = token k (W.rho g *ᵥ v) (W.rho g *ᵥ w) := by
  have ha : area (W.rho g *ᵥ v) (W.rho g *ᵥ w) = (W.rho g).det * area v w := by
    simp only [area, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
    ring
  rw [token,token,ha,map_mul,W.det,root_mul (root_ok ..),map_pow,cycl_pow p g (root_ok ..)]
