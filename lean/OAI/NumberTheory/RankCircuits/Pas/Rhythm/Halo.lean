module
import OAI.NumberTheory.RankCircuits.Pas.Mahler.Core
public import OAI.NumberTheory.RankCircuits.EC.HaloJob

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Job

variable {E : Env} (J : Job E)

def normGate (c : ℕ) (y : Z) (x : Grid J.d) : J.K :=
  J.gate c y x / J.gate c y 0

lemma normGate_unit {p} (hp : J.Test p) (v : FinEmb J.K p)
    (c) {y} (hy : pr y ∈ J.main) (x) :
    ‖v (J.normGate c y x)‖ = 1 := by
  rw [normGate,map_div₀,norm_div,
    (J.gate_stamp c hy x).unit hp v,(J.gate_stamp c hy 0).unit hp v,div_one]

variable {c : ℕ}

private def closeGrid (hc : c ∣ J.d) (x : Grid J.d) : Grid (J.d / c) :=
  ⟨c • x.val, mem_grid.mpr (by rw [← mul_smul,Nat.div_mul_cancel hc]; exact x.prop)⟩

private lemma normGate_halo (hc : c ∣ J.d) {y} (hy : pr y ∈ J.main) (x) :
    J.incl (J.normGate c y x) =
      E.T.halo (J.closeGrid hc x) (-J.b) (pr y) := by
  rw [J.halo_lamp (J.full.nsmul_mem (J.grid_full x) _)
    (by rw [map_nsmul]; exact J.full.nsmul_mem (J.main_full hy) _)]
  rw [normGate,gate,gate]
  rw [show (0:Grid J.d).val = 0 from rfl, smul_zero]
  rfl


lemma normGate_congr (hc : c ∣ J.d) {y z}
    (hy : pr y ∈ J.main) (h : pr y = pr z) (x) :
    J.normGate c y x = J.normGate c z x :=
  J.incl.injective (by rw [normGate_halo J hc hy,normGate_halo J hc (h ▸ hy),h])

private lemma halo_ratio (hc : c ∣ J.d) (x : Grid J.d) (a t : Z)
    :
    E.T.halo (J.closeGrid hc x) (-J.b) (pr (a+t)) /
      E.T.halo (J.closeGrid hc x) (-J.b) (pr t) =
    E.T.halo (J.closeGrid hc x) ((J.d/c) • pr t + -J.b) (pr a) := by
  let y := J.closeGrid hc x
  rw [← pr_up J.b, ← map_neg, ← map_nsmul,← map_add,
    E.T.halo_eq y.pr_up, E.T.halo_eq y.pr_up, E.T.halo_eq y.pr_up]
  unfold Theta.beam
  rw [smul_add,add_assoc, div_div_div_comm]
  rw [div_div_div_cancel_right₀,div_div_div_cancel_right₀]
  · simpa using J.b_buoy.ne
  · exact J.psi_guard_zero (by rw [y.pr_up]; exact J.main.nsmul_mem (J.grid_main x) _)


open fwdDiff

lemma normGate_difference (hc : c ∣ J.d) {p} (hp : J.Test p) (v : FinEmb J.K p)
    {y t : Z} (hy : pr y ∈ J.main) (ht : pr t ∈ J.main)
    (h : E.rho (.fin (J.fin v)) (pr y) ≤ (p.val : ℝ)⁻¹)
    (x : Grid J.d) (m : ℕ) (i : ℤ) :
    ‖v (Δ_[1]^[m] (fun j : ℤ => J.normGate c (j • y + t) x / J.normGate c t x) i)‖
      ≤ (p.val : ℝ)⁻¹ ^ m := by
  let x' := J.closeGrid hc x
  let b' := (J.d/c) • pr t + -J.b
  have hb : J.Buoy b' := J.b_buoy.neg.add_left (J.main.nsmul_mem ht _)
  have hx := hb.add_left (Q := x'.val) (J.main.nsmul_mem (J.grid_main x) _)
  have he : (fun j : ℤ => J.incl (J.normGate c (j • y + t) x / J.normGate c t x))
      = fun j => E.T.halo x' b' (j • pr y) := by
    funext j
    rw [map_div₀,normGate_halo J hc _,normGate_halo J hc ht, halo_ratio, map_zsmul]
    rw [map_add,map_zsmul]
    exact J.main.add_mem (J.main.zsmul_mem hy _) ht
  rw [← fin_incl, ← Pas.diff_iter_map, he]
  refine (E.halo_difference _ (E.slack_good _ hp.good) x'
    (hb.rho hp _) (hx.rho hp _) (h.trans_lt ?_) m i).trans
    (pow_le_pow_left₀ (E.rho_nonneg ..) h _)
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt)


end OAI.NumberTheory.RankCircuits.EC.Job
