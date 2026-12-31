module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Writer
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Density
import OAI.NumberTheory.Langlands.LatticeModifications.Certify
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.Euler.Limit

/-!
# Writer at finite generators suffices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

open DG Lab Venue MvPolynomial

variable {κ : Type} {M : Lab κ} {V : Venue M}

theorem writer_bound (a : Writer κ) (v : V.Staffed) {z} (hz : z ∈ M.tube) :
    ∃ b, ∀ x, ‖a (V.P.χ x)‖ ≤ b * (V.P.price z).mass x := by
  have := v.finite
  obtain ⟨s,g,inv⟩ := M.determining_neg_tube.reconstruct v.degree
  let h := (a.comp g).toContinuousLinearMap
  choose d close using fun i : s => v.bench.linked hz (show -i.val.val ∈ M.tube from i.val.2)
  obtain ⟨d',u⟩ := (Set.finite_range d).bddAbove
  refine ⟨‖h‖ * Real.exp d', fun x => ?_⟩
  let c := fun i : s => eval i.val.val (V.P.χ x)
  rw [← inv _ (v.bench.degree x), mul_assoc]
  refine (h.le_opNorm c).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg h))
  have nn := (V.P.price z).mass_nonneg x
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.exp_pos d').le nn)).mpr
  intro i
  have e := v.bench.charge (show -i.val.val ∈ M.tube from i.val.2) x
  rw [neg_neg] at e
  dsimp only [c]
  rw [← e]
  exact ((V.P.price _).norm_Z_le_mass x).trans (((close i).mass x).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (u (Set.mem_range_self _))) nn))

variable [SealLaw] [BUP.Law]
  {X : Scene M} {n : Seal.Mode} (xr : X.Ready) (v : (X.sec n).Staffed)
include xr v

theorem debt_ext {q} {a : Writer κ}
    (p : (X.sec n).Through M.base q)
    (e : ∀ x, q ((X.grow .finite n).obj x) =
      a ((X.sec n).P.χ ((X.grow .finite n).obj x))) :
    q = fun x => a ((X.sec n).P.χ x) := by
  have := v.finite
  obtain ⟨b,m⟩ := p.bound
  obtain ⟨_,w⟩ := writer_bound a v M.base_mem
  refine xr.charge_ext (fun _ _ => v.bench.linked) M.base_mem n.finite_le p.isCharge
    (fun _ _ _ t => by rw [v.bench.add t, map_add]) (a := b) ?_ w e
  intro x
  have hx := m x
  rw [v.bench.fare_eq M.base_mem] at hx
  exact hx

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
