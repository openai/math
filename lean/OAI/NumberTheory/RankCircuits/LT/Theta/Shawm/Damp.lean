module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Shawm.Law

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

namespace Theta

open Filter Topology XL Seed North
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}

namespace Duet
variable (t : Duet K L)

open Auto GL2 MeasureTheory
open scoped ComplexOrder
variable (v : Spot K (some p))

variable {t v} {d : v.Fˣ} {F : GL2 v.F → t.J v → ℂ}

def Still (F : GL2 v.F → t.J v → ℂ) (a : v.F) : Prop :=
  (∀ g, F (g * upper a) = F g) ∧ (∀ g, F (g * lower a) = F g)

lemma Law.still (h : t.Law v d F) (a : v.F)
    (u : ∀ x, F 1 x ≠ 0 → t.chirp v (a / d.val) x = 1)
    (l : ∀ x, t.whirl v d.val (F 1) x ≠ 0 → t.chirp v (-a / d.val) x = 1) :
    Still F a := by
  constructor
  · apply h.fixed _ (det_upper a)
    conv_lhs => rw [← mul_one (upper a)]
    funext x
    rw [h.up,map_one,one_mul]
    by_cases e : F 1 x = 0
    · rw [e,mul_zero]
    rw [u x e,one_mul]
  apply h.fixed _ (det_lower a)
  apply whirl_inj (h.reed _) (h.reed _) d.ne_zero
  funext x
  have := h.low a 1 x
  rw [mul_one,map_one,one_mul] at this
  rw [this]
  by_cases e : t.whirl v d.val (F 1) x = 0
  · rw [e,mul_zero]
  rw [l x e,one_mul]

lemma Reed.gag {f : t.J v → ℂ} (hf : t.Reed v f) (b : v.F) :
    ∀ᶠ a in 𝓝 0, ∀ x, f x ≠ 0 → t.chirp v (a / b) x = 1 := by
  have g := lc_eventually (f := fun a x => t.chirp v (a / b) x)
    (v.isLocallyConstant_ψ.comp_continuous
      ((continuous_fst.div_const b).mul ((t.continuous_q v).comp continuous_snd))) hf.supp 0
  filter_upwards [g] with a ha x hx
  rw [ha x (subset_tsupport _ hx)]
  simp [chirp]

lemma Law.tiny (h : t.Law v d F) : ∀ᶠ a in 𝓝 0, Still F a := by
  have n : Tendsto (fun z : v.F => -z) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0 : v.F)
  filter_upwards [(h.reed 1).gag d.val,n.eventually (((h.reed 1).whirl d.ne_zero).gag d.val)] with a u l
  exact h.still a u l

lemma Law.clear (h : t.Law v d F) (g : GL2 v.F) (r z y : v.F)
    (ez : g.c + g.d * z = r) (ey : r * y + g.d = 1)
    (lz : Still F z) (uy : Still F y) (lr : Still F (-r))
    (ux : Still F ((g * lower z * upper y).b / (det g).val)) : F g = F 1 := by
  let j := g * lower z * upper y
  have c : j.c = r := by simpa [j] using ez
  have d' : j.d = 1 := by simp [j,ez,ey]
  have dt : det j = det g := by simp [j]
  have e : j * lower (-r) = diagA (det g) * upper (j.b / (det g).val) := by
    ext <;> simp [c,d']
    · rw [← dt,val_det,d',c]
      ring
    · field_simp
  rw [← lz.2 g, ← uy.1 (g * lower z), ← lr.2 j,e,ux.1]
  simpa using h.dia (det g) 1


lemma Law.lc_one (h : t.Law v d F) : ∀ᶠ g in 𝓝 1, F g = F 1 := by
  obtain ⟨R,hR,quiet⟩ := Metric.mem_nhds_iff.mp h.tiny
  obtain ⟨r,rpos,rlt⟩ := NormedField.exists_norm_lt v.F hR
  have rn := norm_pos_iff.mp rpos
  let g₀ : GL2 v.F := 1
  let z (g : GL2 v.F) := (r - g.c) / g.d
  let y (g : GL2 v.F) := (1 - g.d) / r
  let x (g : GL2 v.F) := (g * lower (z g) * upper (y g)).b / (det g).val
  have hd : g₀.d ≠ 0 := one_ne_zero
  have cz : ContinuousAt z g₀ :=
    ((continuous_const.sub continuous_c).continuousAt).div continuous_d.continuousAt hd
  have cy : ContinuousAt y g₀ := ((continuous_const.sub continuous_d).div_const _).continuousAt
  have cx : ContinuousAt x g₀ :=
    (continuous_b.continuousAt.comp
      ((continuousAt_id.mul (continuous_lower.continuousAt.comp cz)).mul
        (continuous_upper.continuousAt.comp cy))).div
      (Units.continuous_val.comp continuous_det).continuousAt (det g₀).ne_zero

  have q {f : GL2 v.F → v.F} (c : ContinuousAt f g₀) (m : ‖f g₀‖ < R) :
      ∀ᶠ g in 𝓝 g₀, Still F (f g) :=
    (c.norm.eventually (gt_mem_nhds m)).mono fun _ k =>
      quiet (by simpa [Set.mem_Iio] using k)
  filter_upwards [q cz (by simp [z,g₀,rlt]), q cy (by simp [y,g₀,hR]),
      q cx (by simp [x,y,g₀,hR]),continuous_d.continuousAt.eventually_ne hd]
      with g qz qy qx ng
  apply h.clear g r _ _ _ _ qz qy (quiet (by simpa)) qx
  · dsimp only [z]
    rw [mul_div_cancel₀ _ ng]
    ring
  · dsimp only [y]
    rw [mul_div_cancel₀ _ rn]
    ring

lemma Law.lc (h : t.Law v d F) : IsLocallyConstant F := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
  have n : Tendsto (· * g⁻¹) (𝓝 g) (𝓝 1) := by
    simpa using (show Continuous (· * g⁻¹) from continuous_id'.mul continuous_const).tendsto g
  simpa using n.eventually (h.right g).lc_one

lemma Law.both (h : t.Law v d F) : IsLocallyConstant (Function.uncurry F) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun p => ?_
  filter_upwards [(continuous_fst.tendsto p).eventually (h.lc.eventually_eq p.1),
    (continuous_snd.tendsto p).eventually ((h.reed p.1).lc.eventually_eq p.2)]
    with z e k
  rw [Function.uncurry_apply_pair,e]
  exact k

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
