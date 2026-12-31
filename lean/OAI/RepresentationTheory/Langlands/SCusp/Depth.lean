module

public import OAI.RepresentationTheory.Langlands.SCusp.Dapple

/-!
# A minimum level
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open IsLocalRing

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {n : Type} [Fintype n] [DecidableEq n]

open Filter Topology

variable {π : SmRep (GP n K)} {w z : n → ℝ} {s t : ℝ}

structure Near (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (w : n → ℝ) (t : ℝ) (z : n → ℝ) (s : ℝ) : Prop where
  holds (i j : n) (x : K) :
    (‖x‖ ≤ radius K (cost z z s i j) → ‖x‖ ≤ radius K (cost w w t i j)) ∧
    (‖x‖ < radius K (cost w w t i j) → ‖x‖ < radius K (cost z z s i j))

omit [DecidableEq n] in
lemma near_eventually (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (w : n → ℝ) (t : ℝ) :
    ∀ᶠ x in 𝓝 (w,t), Near K w t x.1 x.2 := by
  suffices ∀ᶠ y in 𝓝 (w,t), ∀ i j (x : K),
    (‖x‖ ≤ radius K (cost y.1 y.1 y.2 i j) → ‖x‖ ≤ radius K (cost w w t i j)) ∧
    (‖x‖ < radius K (cost w w t i j) → ‖x‖ < radius K (cost y.1 y.1 y.2 i j)) from
    this.mono (fun _ h => ⟨h⟩)
  rw [eventually_all]
  intro i
  rw [eventually_all]
  intro j
  have hc : Continuous (fun y : (n → ℝ) × ℝ => cost y.1 y.1 y.2 i j) := by
    unfold cost; fun_prop
  exact (hc.tendsto (w,t)).eventually (off_wall K _)

omit [Fintype n] [DecidableEq n] in
lemma Near.back (h : Near K w t z s) {A : M n K} {a}
    (hz : Film z z s A a) : Clears w w t A :=
  clears_iff.mpr fun i j => (h.holds i j _).1 (hz i j).le

lemma Near.forward (h : Near K w t z s) {g}
    (hw : Leap w t g (0 : M n (resField K))) : Leap z s g 0 :=
  stricter_iff.mpr fun i j => (h.holds i j _).2 (stricter_iff.mp hw i j)

def Lands (π : SmRep (GP n K)) (w : n → ℝ) (t : ℝ) : Prop :=
  ∃ v : π, v ≠ 0 ∧ StrictFixed w t v

lemma Near.lands (h : Near K w t z s) : Lands π z s → Lands π w t :=
  fun ⟨v,hv,hz⟩ => ⟨v,hv,fun _ hg => hz (h.forward hg)⟩

lemma lands_closed (π : SmRep (GP n K)) :
    IsClosed {x : (n → ℝ) × ℝ | Lands π x.1 x.2} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨w,t⟩ hn
  exact (near_eventually K w t).mono fun y h hy => hn (h.lands hy)

omit [LocalFld K] [IsUltrametricDist K] in
lemma carries_ne (g : GP n K) {v : π} (hv : v ≠ 0) : π.ρ g v ≠ 0 := by
  intro hh
  apply hv
  rw [← π.ρ_one v, ← inv_mul_cancel g, π.ρ_mul, hh, map_zero]

lemma Lands.move (ht : Lands π w t) {g : GP n K} {u : GP n (resField K)}
    (h : Film z w s g.val u.val) : Lands π z t := by
  obtain ⟨v,hv,f⟩ := ht
  refine ⟨π.ρ g v,carries_ne g hv,fun k hk => ?_⟩
  have r := hk.conj h.inv
  rw [mul_zero,zero_mul,inv_inv] at r
  simpa only [← π.ρ_mul,mul_assoc,mul_inv_cancel_left] using congrArg (π.ρ g) (f r)

lemma Lands.fraction (ht : Lands π w t) : Lands π (fun i => Int.fract (w i)) t := by
  let x (i : n) := key K ^ ⌊w i⌋
  have hu : IsUnit (Matrix.diagonal x) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ =>
      zpow_ne_zero _ (key_ne K))
  apply ht.move (g := hu.unit) (u := 1) (s := 0)
  rw [Units.val_one, ← Matrix.diagonal_one]
  apply Film.diagonal
  intro i
  rw [show cost (fun i => Int.fract (w i)) w 0 i i = (⌊w i⌋ : ℝ) by
    simp only [cost,Int.fract]; ring]
  exact Foil.pow _

lemma Lands.flat (m : ℤ) (ht : Lands π w m) : Lands π 0 m := by
  obtain ⟨v,hv,f⟩ := ht.fraction
  refine ⟨v,hv,fun k hk => f (stricter_iff.mpr fun i j => ?_)⟩
  let x := (k.val - 1) i j
  change ‖x‖ < _
  by_cases hx : x = 0
  · rw [hx,norm_zero]; exact radius_pos ..
  obtain ⟨d,hd⟩ := exists_radius hx
  have k' : ‖x‖ < radius K m := by simpa [x,cost] using stricter_iff.mp hk i j
  rw [hd, (radius_anti K).lt_iff_gt] at k' ⊢
  have hmd : m < d := by exact_mod_cast k'
  have h : (m : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (show m+1 ≤ d by omega)
  unfold cost
  linarith [Int.fract_nonneg (w i), Int.fract_lt_one (w j)]

structure Bottom (π : SmRep (GP n K)) (t : ℝ) : Prop where
  nonneg : 0 ≤ t
  attains : ∃ w, Lands π w t
  minimal (w r) : 0 ≤ r → Lands π w r → t ≤ r

lemma bottom_of (hw : Lands π w t) (ht : 0 ≤ t) : ∃ r, Bottom π r := by
  let box := Set.Icc (0 : n → ℝ) 1
  let S := box ×ˢ Set.Icc 0 t ∩ {x | Lands π x.1 x.2}
  have hs : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right (lands_closed π)
  have mem (z r) (hr : r ∈ Set.Icc 0 t) (hz : Lands π z r) :
      (fun i => Int.fract (z i), r) ∈ S :=
    ⟨⟨⟨fun _ => Int.fract_nonneg _,fun _ => (Int.fract_lt_one _).le⟩,hr⟩, hz.fraction⟩
  obtain ⟨x,hx,min⟩ :=
    hs.exists_isMinOn ⟨_,mem w t ⟨ht,le_rfl⟩ hw⟩ continuous_snd.continuousOn
  refine ⟨x.2, hx.1.2.1, ⟨_,hx.2⟩,fun z r hr hz => ?_⟩
  rcases le_total r t with h|h
  · exact min (mem z r ⟨hr,h⟩ hz)
  · exact hx.1.2.2.trans h

lemma exists_bottom {v : π} (hv : v ≠ 0) : ∃ t, Bottom π t := by
  by_contra hn
  have nh (m : ℕ) : ¬ StrictFixed 0 m v :=
    fun h => hn (bottom_of ⟨v,hv,h⟩ (Nat.cast_nonneg m))
  unfold StrictFixed at nh
  push Not at nh
  choose g hg ng using nh
  have near (f : ℕ → GP n K) (hf : ∀ᶠ m : ℕ in atTop, Leap 0 m (f m) 0) :
      Tendsto (fun m => (f m).val) atTop (𝓝 1) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (key_pos K).le (key_small K))
    filter_upwards [hf] with m hm
    simpa [cost,radius] using (hm.film i j).le
  have fw := near g (Eventually.of_forall hg)
  have bw : Tendsto (fun m => MulOpposite.op ((g m)⁻¹).val) atTop (𝓝 1) := by
    refine (MulOpposite.continuous_op.tendsto _).comp (near (fun m => (g m)⁻¹) ?_)
    filter_upwards [eventually_gt_atTop 0] with m hm
    simpa using (hg m).inv (Nat.cast_pos.mpr hm)
  have hp : Tendsto g atTop (𝓝 1) :=
    Units.isEmbedding_embedProduct.isInducing.tendsto_nhds_iff.mpr (by rw [map_one]; exact fw.prodMk_nhds bw)
  obtain ⟨m,e⟩ := (hp.eventually (π.smooth v)).exists
  exact ng m e

end OAI.RepresentationTheory.Langlands.SCusp
