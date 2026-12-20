module

public import OAI.NumberTheory.RankCircuits.Freeze.Slat
public import OAI.NumberTheory.RankCircuits.Freeze.Erosion

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square Arena
open scoped Surf

variable {E : Env}
variable {g : Scale} {A : Arena g} {V : A.Obj}

def shill (E : Env) : ℕ := rungDeg E + 2 * (1 + Fintype.card (Recto (rungDeg E)))

def ballast (E : Env) : ℕ := E.r * shill E

namespace Reef

variable (R : Reef E V) (X : V.Pt)

def Paid (c : ℕˢ) (r : g.R) :=
  R.Calm X r ∧ ∀ i s, R.splash X (pin c i s) ≤ r

variable {R X} {c : ℕˢ} {r : g.R}

theorem Paid.one (p : R.Paid X c r)
    (i) {u v : Wave E} (hu : Buoy u) (hv : Buoy v)
    (cut : Cut (rungDeg E) (pin c i (std false)) (pin c i (std true)) 1 1 u v) :
    R.spray X u v ≤ shill E * r := by
  apply (R.cut_bound_unary X (pin_buoy ..) (pin_buoy ..) p.1 hu hv cut).trans
  unfold shill
  push_cast
  rw [add_mul,mul_assoc,add_mul,one_mul]
  gcongr <;> apply p.2

variable {y z : Strings E}

theorem Paid.step (p : R.Paid X c r) (hc : c * std E.ℓ ∣ masterN E)
    (hy : Batten c y) (hy' : Batten (c * std E.ℓ) y) :
    R.spray X (mark c y) (mark (c * std E.ℓ) y) ≤ ballast E * r := by
  rw [mark_prod,mark_prod]
  apply (R.spray_prod X (fun _ => hy.slat_buoy _) (fun _ => hy'.slat_buoy _) _).trans
  refine (Finset.sum_le_sum (fun i _ => p.one _ (hy.slat_buoy (std i))
    (hy'.slat_buoy _) (cut_step _ _ hy.1 hc))).trans_eq ?_
  simp [Dot,ballast,mul_assoc]

theorem Paid.jitter (p : R.Paid X c r)
    (hy : Batten c y) (hz : Batten c z) (hp : Batten c (y+z)) :
    R.spray X (mark c y * mark c z) (mark c (y+z)) ≤ ballast E * r := by
  rw [mark_prod,mark_prod,mark_prod,← Finset.prod_mul_distrib]
  apply (R.spray_prod X (fun _ => (hy.slat_buoy _).mul (hz.slat_buoy _))
    (fun _ => hp.slat_buoy _) _).trans
  refine (Finset.sum_le_sum (fun i _ => p.one _ ((hy.slat_buoy (std i)).mul (hz.slat_buoy _))
    (hp.slat_buoy _) (cut_pair _ _ hy.1 hz.1))).trans_eq ?_
  simp [Dot,ballast,mul_assoc]

end Reef
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
