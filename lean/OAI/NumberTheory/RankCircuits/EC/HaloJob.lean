module
public import OAI.NumberTheory.RankCircuits.EC.Flame
public import OAI.NumberTheory.RankCircuits.EC.HaloDisk

/-!
# Gate normalization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Job

variable {E : Env} (J : Job E) {n : ℕ}

lemma halo_mem {x : Grid n} {b y}
    (hx : x.val ∈ J.full) (hb : b ∈ J.full) (hy : n • y ∈ J.full) :
    E.T.halo x b y ∈ J.S := by
  have a : pr x.up ∈ J.full := by simpa
  have f : pr b.up ∈ J.full := by simpa
  have z : pr (n • y.up + b.up) ∈ J.full := by
    rw [map_add,map_nsmul,pr_up]
    exact J.full.add_mem hy f
  exact J.S.div_mem (J.S.div_mem (J.psi_mem z a) (J.psi_mem f a))
    (J.S.div_mem (J.sigma_mem z) (J.sigma_mem f))

lemma halo_lamp {x : Grid n} (hx : x.val ∈ J.full) {y : Z} (hy : pr (n • y) ∈ J.full) :
    E.T.halo x (-J.b) (pr y) =
      J.incl (J.lamp (n • y) x.val / J.lamp (n • y) 0) := by
  have hm : pr x.val.up ∈ J.full := by simpa
  conv_lhs => rw [←pr_up J.b,←map_neg,E.T.halo_eq x.pr_up,Theta.beam]
  rw [←map_zero pr,J.lamp_pr,lamp,map_div₀,J.incl_candle hy hm,J.incl_candle hy (by simp),
    sub_eq_add_neg,Theta.psi_zero_right,Theta.psi_zero_right]

  rfl

lemma halo_gate {y} (hy : pr y ∈ J.main) (x) :
    E.T.halo x (-J.b) (pr y) = J.incl (J.gate 1 y x / J.gate 1 y 0) := by
  simpa [gate] using J.halo_lamp (y:=y) (J.main_full (J.grid_main x))
    (by rw [map_nsmul]; exact J.full.nsmul_mem (J.main_full hy) _)

end OAI.NumberTheory.RankCircuits.EC.Job
