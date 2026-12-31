module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slope.Radial
import OAI.NumberTheory.Langlands.LatticeModifications.Slope.Residue

/-!
# Generic residues approach digit infima

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Slope

open Set Filter Topology

variable {α X Y K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {P : Pit α X Y} {p : Y → ℝ} {W : P.Window K} {d : α → ℝ}

variable [IsAlgClosed K]

lemma avoid [Fintype α] {a : α → K} {r : ℝ} (hr : 0 < r)
    (hz : ∃ z : K, ‖z‖ = r) (ha : ∀ i, ‖a i‖ ≤ r) :
    ∃ x : K, ‖x‖ ≤ r ∧ ∀ i, ‖x - a i‖ = r := by
  classical
  obtain ⟨z, hz⟩ := hz
  have nz := norm_pos_iff.mp (hr.trans_eq hz.symm)
  let s := Finset.univ.image (fun i => a i / z)
  have h : ∀ x ∈ s, ‖x‖ ≤ 1 := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    rw [norm_div, hz]
    exact (div_le_one hr).mpr (ha i)
  obtain ⟨y,hy,fresh⟩ := exists_fresh_residue s h
  refine ⟨y*z, by simp [hy,hz], fun i => ?_⟩
  have m : a i / z ∈ s := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have := fresh _ m
  rw [← div_mul_cancel₀ (a i) nz, ← sub_mul, norm_mul, hz, this, one_mul]

lemma many [Fintype α] :
    ∃ s : α → K, (∀ i, ‖s i‖ = 1 ∧ ‖s i - 1‖ = 1) ∧
      Pairwise fun i j => ‖s i - s j‖ = 1 := by
  obtain ⟨u,h,sep⟩ := exists_residues K
  let f (i) := (Fintype.equivFin α i).val + 1
  have inj : Function.Injective f := fun _ _ e =>
    (Fintype.equivFin α).injective (Fin.ext (Nat.succ.inj e))
  have nz : u 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)
  refine ⟨fun i => u (f i) / u 0, fun i => ⟨by simp [h], ?_⟩, ?_⟩
  · rw [div_sub_one nz, norm_div, sep (Nat.succ_ne_zero _), h, div_one]
  · intro i j hij
    rw [← sub_div, norm_div, sep (inj.ne hij), h, div_one]

variable [Fintype α] {x : X} {a c : α → K}

lemma near (hp : P.Regular K p) (full : W.Full) (hx : W.Roots x a) (hd : d ∈ W.band)
    (hc : ∀ i, ‖c i‖ ≤ 1) (close : ∀ i, ‖c i - a i‖ ≤ W.r d i)
    {b} (hb : P.value p x d < b) :
    ∃ y ∈ P.box W.x W.lo, (∀ i, ‖W.digit y i - c i‖ < W.r d i) ∧ p y < b := by
  obtain ⟨z, hz⟩ := full c hc
  rw [← hz.value hx hd close] at hb
  have nh : ∀ᶠ e in 𝓝 d, e ∈ W.band ∧ P.value p z e < b :=
    (eventually_mem_set.mpr (W.open_band.mem_nhds hd)).and
      ((value_cont hp (W.band_subset hd)).eventually (gt_mem_nhds hb))
  have ht : Tendsto (fun t : ℝ => d + t • (1 : α → ℝ)) (𝓝[>] 0)
      (𝓝 (d + (0:ℝ) • (1 : α → ℝ))) :=
    tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).smul tendsto_const_nhds)
  rw [zero_smul, add_zero] at ht
  obtain ⟨t, ht', hm, h⟩ := (eventually_mem_nhdsWithin.and (ht.eventually nh)).exists
  by_contra! bad
  refine h.not_ge (P.le_value (W.band_subset hm) fun y hy => ?_)
  rw [hz.mem hm] at hy
  exact bad y hy.1 fun i => (hy.2 i).trans_lt (W.r_lt (by simpa using ht'))

lemma near_zero (hp : P.Regular K p) (full : W.Full) (hd : d ∈ W.band)
    (hc : ∀ i, ‖c i‖ ≤ W.r d i) {b} (hb : P.value p W.x d < b) :
    ∃ y ∈ P.box W.x W.lo, (∀ i, ‖W.digit y i - c i‖ < W.r d i) ∧ p y < b :=
  near hp full W.roots_zero hd (fun i => (hc i).trans (W.r_small hd i)) (by simpa) hb

lemma shell (hp : P.Regular K p) (full : W.Full) (hd : d ∈ W.band)
    (hs : ∀ i, ∃ z : K, ‖z‖ = W.r d i) {b} (hb : P.value p W.x d < b) :
    ∃ y ∈ P.box W.x d, (∀ i, ‖W.digit y i‖ = W.r d i) ∧ p y < b := by
  choose c hc using hs
  obtain ⟨y, hy, close, low⟩ := near_zero hp full hd (fun i => (hc i).le) hb
  have eq i := ueq (close i) (hc i)
  refine ⟨y, ?_, eq, low⟩
  rw [W.central (W.band_closed hd)]
  exact ⟨hy, fun i => (eq i).le⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Slope
