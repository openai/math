module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Flag.Lab

/-!
## The auxiliary game and comparison to the input moment

Replace hypotheses by one dominating flag. The resulting value both
bounds the original game and is bounded by the given exponential moment.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR Real MeasureTheory

lemma tent_fubini (p : Param) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {x y : Ω → ℝ} (hx : Measurable x) (hy : Measurable y)
    (h : Integrable (fun ω => exp (y ω - x ω)) μ) :
    Integrable (fun z => ∫ ω, tent p (x ω) (y ω) z ∂μ) ∧
    (∫ z, ∫ ω, tent p (x ω) (y ω) z ∂μ) = ∫ ω, exp (y ω - x ω) ∂μ := by
  have ht : Integrable (fun z : ℝ × Ω => tent p (x z.2) (y z.2) z.1) (volume.prod μ) := by
    refine (integrable_prod_iff' ?_).mpr ⟨.of_forall (fun ω => integrable_tent p (x ω) (y ω)), ?_⟩
    · unfold tent
      fun_prop
    · simp only [Real.norm_of_nonneg (tent_nn ..), integral_tent]
      exact h
  refine ⟨ht.integral_prod_left, (integral_integral_swap (f := fun z ω => tent p (x ω) (y ω) z) ht).trans ?_⟩
  simp_rw [integral_tent]

/-- The scalar switch score is this weighted chord. -/
def mix (p : Param) {X : Type*} [Flags X] (x y : X) : X :=
  cadd (dil (ρ p) y) (dil (θ p) x)

section
variable (p : Param) {X : Type*} [Flags X] {S : Set X} {x y : X}

lemma mix_mem (hs : MaxFlat S) (hx : x ∈ S) (hy : y ∈ S) : mix p x y ∈ S :=
  hs.flat.cadd_mem (hs.flat.dil_mem hy _) (hs.flat.dil_mem hx _)

lemma mix_ae (hs : MaxFlat S) {μ} (m : ScoreLaw S μ) (hx : x ∈ S) (hy : y ∈ S) :
    ∀ᵐ ω ∂μ, ω (mix p x y) = ρ p * ω y + θ p * ω x := by
  filter_upwards [m.ae_cadd (hs.flat.dil_mem hy (ρ p)) (hs.flat.dil_mem hx (θ p)),
    m.ae_dil hy (ρ_pos p).le, m.ae_dil hx (θ_pos p).le] with ω h₁ h₂ h₃
  rw [mix, h₁, h₂, h₃]

end

namespace Lab

universe u
variable {p : Param} {ι : Type} [FlagTheory.{u}] {L : Type u} [RankLat L]

/-- Root unchanged; all outgoing flags dominate the previous outgoing flags. -/
structure Covers (Y X : Lab p ι L) : Prop where
  root : Y.x none = X.x none
  dom (i j : ι) : X.x (some i) ≤ Y.x (some j)

variable [Fintype ι] {X Y : Lab p ι L}

lemma Covers.a (h : Y.Covers X) : Y.game.a = X.game.a := by
  rw [game_a, game_a, μ, μ, h.root]

variable [Nonempty ι]

lemma Covers.b (h : Y.Covers X) (i : ι) (I : Seg L) :
    I.d (X.μ (some i)) ≤ I.d Y.game.b := by
  rw [d_b]
  exact le_avg (fun j => d_mass_mono (α_pos p i).le (X.cap _) (Y.cap _) (h.dom i j) I)

lemma Covers.value (h : Y.Covers X) (I : Seg L) : X.game.value I ≤ Y.game.value I := by
  refine X.game.value_mono I Y.game (fun J => by rw [h.a]) (fun J => ?_)
  rw [d_b]
  exact avg_le_const fun i => h.b i J

lemma Covers.guess (h : Y.Covers X) {I J : Seg L} {s : ℝ}
    (b : X.game.Band I s 0) (hJ : J ≤ I) (i : ι) :
    J.d (X.μ (some i)) / N ι ≤ Y.game.value J / N ι ^ θ p +
      (X.game.obj 0 J.fst - X.game.obj 0 I.fst) :=
  b.guess (N_pos ι) _ (fun K => (div_le_iff₀' (N_pos ι)).mpr (X.d_le_b i K))
    h.a (h.b i) hJ

omit [Fintype ι] [Nonempty ι] in
lemma value_le_moment (g : Game p L) (x y : F L) (cx : Capped x) (cy : Capped y)
    (ha : g.a = mass (-(1 / ρ p)) x) (hb : g.b = mass (1 / θ p) y) :
    g.value ⊤ ≤ ∫ t, exp t ∂displ x y := by
  obtain ⟨S,hs,hx,hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ,m⟩ := hs.scores
  have := m.finite
  have hd : displ x y = μ.map (fun ω => ω y - ω x) := by simp [m.map_diff hx hy]
  rw [hd, integral_map (by fun_prop) (by fun_prop)]
  have ex : Measurable (fun ω : F L → ℝ => ω x) := by fun_prop
  have ey : Measurable (fun ω : F L → ℝ => ω y) := by fun_prop
  obtain ⟨hi,he⟩ := tent_fubini p μ ex ey
    (m.int_two hs hx hy cx cy (f := fun s t => exp (t-s)) (by fun_prop))
  rw [← he]
  refine integral_mono (g.risk_int _) hi (fun z => ?_)
  let U : L := cut (mix p x y) z
  have hm := mix_mem p hs hx hy
  have hu : indic U ∈ S := hs.cut_mem hm z
  have ht : indic (⊤ : L) ∈ S := hs.patch.top_mem
  have na : -(1 / ρ p) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero (ρ_pos p).ne')
  have nb : 1 / θ p ≠ 0 := one_div_ne_zero (θ_pos p).ne'
  refine (g.risk_le_cost ⊤ z (Seg.mem_top U)).trans (le_of_eq ?_)
  rw [Game.cost, Seg.top_fst, Seg.top_snd, ha, hb, mass_bot, sub_zero,
      mass_eq hs m hx cx hu na, mass_eq hs m hy cy ht nb, mass_eq hs m hy cy hu nb,
      ← integral_sub (int_mass hs m hy cy ht _) (int_mass hs m hy cy hu _),
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((int_mass hs m hx cx hu _).const_mul _)]
  swap
  · exact ((int_mass hs m hy cy ht (1 / θ p)).sub
      (int_mass hs m hy cy hu (1 / θ p))).const_mul _
  refine integral_congr_ae ?_
  filter_upwards [mix_ae p hs m hx hy, m.ae_ind_cut hs hm z, m.ae_anchor 1] with ω e h t
  rw [e] at h
  change ω (indic U) = _ at h
  rw [show indic (⊤ : L) = anchor 1 from ind_top, t, h]
  split
  · rename_i hz
    rw [tent_left p hz, one_mul, one_mul, sub_self, mul_zero, add_zero, ← exp_add]
    congr 1
    ring
  · rename_i hz
    rw [tent_right p (not_le.mp hz).le, zero_mul, zero_mul, mul_zero, zero_add,
        sub_zero, one_mul, ← exp_add]
    congr 1
    ring

lemma exists_cover (X : Lab p ι L) (y : F L) (hy : ∀ i, X.x (some i) ≤ y) (cy : Capped y) :
    ∃ Y : Lab p ι L, Y.Covers X ∧ Y.game.value ⊤ ≤ ∫ t, exp t ∂displ (X.x none) y := by
  let Y : Lab p ι L := {
    x := fun
      | none => X.x none
      | some _ => y
    cap := fun
      | none => X.cap none
      | some _ => cy }
  refine ⟨Y, ⟨rfl, fun i _ => hy i⟩, value_le_moment _ _ _ (X.cap _) cy rfl ?_⟩
  ext U
  rw [game_b]
  simp [μ, Y]

end Lab
end OAI.NumberTheory.ShaFiniteness.Thermal
