module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed.RealizationBasic
public import OAI.NumberTheory.Langlands.StepInduction
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Generating all scalar scores
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

section
variable {L : Type*} [CompleteLattice L] {x y : Score L}

theorem _root_.OAI.NumberTheory.Langlands.Score.gt_neg_full (hx : 0 ≤ x) {t : ℝ} (ht : t < 0) : x.gt t = ⊤ :=
  top_unique <| (by simpa [Score.zero_def] using hx 0 : ⊤ ≤ x.ge 0).trans (x.ge_le_gt ht)

theorem _root_.OAI.NumberTheory.Langlands.Score.ext_gt_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ s, 0 ≤ s → x.gt s = y.gt s) : x = y :=
  Score.ext_gt <| fun _ => (lt_or_ge _ 0).elim
    (fun ht => (Score.gt_neg_full hx ht).trans (Score.gt_neg_full hy ht).symm)
    (h _)

private theorem zero_gt {s : ℝ} (hs : 0 ≤ s) : (0 : Score L).gt s = ⊥ := by
  apply bot_unique
  refine iSup₂_le fun t ht => ?_
  rw [Score.zero_def, Score.ge_constant, ite_eq_right (hs.trans_lt ht).not_ge]
end

namespace Reed.Valid

open Mixed
open scoped NNReal

variable {K : GField} {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  {D : Reed K L} {r w : ℝ} (h : D.Valid r w)
  {f g : Profile K.G}
include h

theorem ramp_zero : D.ramp 0 = 0 := by
  refine Score.ext_gt_nonneg (D.ramp_nonneg _) le_rfl fun s hs => ?_
  rw [h.gt_ramp .zero hs, smul_zero, h.zero, zero_gt hs]

theorem ramp_sup (hf : f.Step) (hg : g.Step) :
    D.ramp (f ⊔ g) = D.ramp f ⊔ D.ramp g := by
  refine Score.ext_gt_nonneg (D.ramp_nonneg _) ((D.ramp_nonneg _).trans le_sup_left)
    fun s hs => ?_
  rw [h.gt_ramp (hf.sup hg) hs, Score.gt_sup, h.gt_ramp hf hs, h.gt_ramp hg hs,
    ← h.sup (hf.smul _) (hg.smul _)]
  congr 1
  ext z
  simp only [Profile.smul_apply, Profile.sup_apply]
  exact mul_max_of_nonneg _ _ (by positivity)

theorem weight_shift (p : Nat.Primes) (t) :
    D.weight p t = (D.weight p w).addConst (t-w) ⊔ 0 := by
  refine Score.ext_gt_nonneg (D.weight_nonneg _ _) le_sup_right fun s hs => ?_
  rw [h.gt_weight _ _ hs, Score.gt_sup, zero_gt hs, sup_bot_eq, Score.gt_addConst]
  rcases lt_or_ge (s - (t-w)) 0 with ht | ht
  · rw [Score.gt_neg_full (D.weight_nonneg _ _) ht]
    refine h.index_top (Finsupp.single_nonneg.mpr (le_max_right _ _)) ?_
    rw [Finsupp.degree_single]
    exact le_max_of_le_left (by linarith)
  · rw [h.gt_weight _ _ ht, show w-(s-(t-w)) = t-s by ring]

variable {M : Type} [CompleteLattice M] [Ranked M] [CutOK M]

/-- To get pairing, it suffices to exhibit mates on short single-color box ramps
of small area, together with `weight` at full width. -/
theorem admits_of_generators (P : ScorePair L M) {d : ℝ} (hd : 0 < d)
    (bar : ∀ a ℓ v : ℝ, 0 < ℓ → ℓ < d → 0 < v → ℓ * v < w → ∀ g : K.G,
      ∃ y, P.rel (D.ramp (Profile.colored a (a+ℓ) {g} v)) y)
    (weights : ∀ p, ∃ y, P.rel (D.weight p w) y) :
    D.Admits P where
  weight p t := by
    rw [h.weight_shift]
    obtain ⟨y, hy⟩ := weights p
    exact ⟨_, (hy.shift _).sup P.zero⟩
  ramp {f} hf := by
    obtain ⟨c, hc, hfc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ z, f z ≤ c := by
      obtain ⟨c, hc⟩ := f.bdd
      refine ⟨max c 1, by positivity, fun z => le_max_of_le_left ?_⟩
      simpa only [Profile.norm_apply] using hc z
    have := h.w_pos
    refine hf.induction (fun f => ∃ y, P.rel (D.ramp f) y) (d := min d (w/c))
      (by positivity) ?_ ?_ ?_
    · rw [h.ramp_zero]
      exact ⟨_, P.zero⟩
    · intro a b hab hmin g _
      obtain ⟨hd, hw⟩ := lt_min_iff.mp hmin
      let z := (Multiplicative.ofAdd b, g)
      change ∃ y, P.rel (D.ramp (Profile.colored a b {g} (f z))) y
      rcases (f.nonneg z).eq_or_lt with hz|hz
      · have eq : Profile.colored a b {g} (f z) = 0 := by
          ext
          simp [Profile.colored, Profile.coe_bar, ← hz]
        rw [eq, h.ramp_zero]
        exact ⟨_, P.zero⟩
      · have hw' : (b-a)*f z < w :=
          (mul_le_mul_of_nonneg_left (hfc z) (sub_nonneg.mpr hab.le)).trans_lt
            ((lt_div_iff₀ hc).mp hw)
        simpa using bar a (b-a) (f z) (sub_pos.mpr hab) hd hz hw' g
    · rintro u v hu hv _ _ _ ⟨y, hy⟩ ⟨z, hz⟩
      rw [h.ramp_sup hu hv]
      exact ⟨_, hy.sup hz⟩

theorem taper_zero_left (hg : g.Step) : D.taper 0 g = 0 := by
  refine Score.ext_gt_nonneg (D.taper_nonneg _ _) le_rfl fun s hs => ?_
  rw [zero_gt hs, h.gt_taper .zero hg (c := 0) (by simp) hs]
  convert h.zero using 2
  ext z
  simp

/-- Profiles with `f = v • g`, `v>0`, give a scaled ramp. -/
theorem taper_eq_scale_ramp {v : ℝ≥0} (hv : 0 < v) (hg : g.Step) :
    D.taper (v • g) g = (D.ramp (v • g)).scale v := by
  have hv' : (0:ℝ) < v := hv
  apply Score.ext_gt
  intro s
  rw [Score.gt_scale _ hv']
  rcases lt_or_ge s 0 with hs | hs
  · rw [Score.gt_neg_full (D.taper_nonneg _ _) hs,
      Score.gt_neg_full (D.ramp_nonneg _) (div_neg_of_neg_of_pos hs hv')]
  rw [h.gt_taper (hg.smul v) hg le_rfl hs,
    h.gt_ramp (hg.smul v) (div_nonneg hs hv'.le)]
  congr 1
  ext z
  rw [Profile.sub_apply, Profile.smul_apply, Profile.smul_apply, Profile.smul_apply,
    Real.coe_toNNReal _ hs, Real.coe_toNNReal']
  rw [Profile.smul_apply, ← sub_mul, ← mul_assoc]
  rw [max_mul_of_nonneg _ _ hv'.le, sub_mul 1, div_mul_cancel₀ _ hv'.ne', one_mul, zero_mul,
    max_mul_of_nonneg _ _ (g.nonneg z), zero_mul]

theorem taper_join {f' g' : Profile K.G} {c : ℝ≥0}
    (hf : f.Step) (hg : g.Step) (hf' : f'.Step) (hg' : g'.Step)
    (hb : f ≤ c • g) (hb' : f' ≤ c • g') (hbb : f ⊔ f' ≤ c • (g ⊔ g'))
    (hd : ∀ z, (f z = 0 ∧ g z = 0) ∨ (f' z = 0 ∧ g' z = 0)) :
    D.taper (f ⊔ f') (g ⊔ g') = D.taper f g ⊔ D.taper f' g' := by
  refine Score.ext_gt_nonneg (D.taper_nonneg _ _) ((D.taper_nonneg _ _).trans le_sup_left)
    fun s hs => ?_
  rw [h.gt_taper (hf.sup hf') (hg.sup hg') hbb hs, Score.gt_sup,
    h.gt_taper hf hg hb hs, h.gt_taper hf' hg' hb' hs,
    ← h.sup (hf.sub (hg.smul _)) (hf'.sub (hg'.smul _))]
  congr 1
  ext z
  rcases hd z with hz|hz <;> simp [hz]

end Reed.Valid

namespace Reed
open scoped NNReal

/-- Also paired: all step tapered ramps (duration varying within the profile). -/
theorem Sync.taper {K : GField} {L M : Type}
    [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M]
    {D : Reed K L} {E : Reed K M} {P : ScorePair L M}
    {r w r' w' : ℝ} {f g : Profile K.G} {c : ℝ≥0}
    (h : D.Sync E P) (hD : D.Valid r w) (hE : E.Valid r' w')
    (hf : f.Step) (hg : g.Step) (hb : f ≤ c • g) :
    P.rel (D.taper f g) (E.taper f g) := by
  let x : Bool → Profile K.G := fun i => if i then g else f
  have hx : ∀ i, (x i).Step := by rintro (_|_); exact hf; exact hg
  refine (Profile.step_induction_family (fun y =>
    (y false).Step ∧ (y true).Step ∧ y false ≤ c • y true ∧
    P.rel (D.taper (y false) (y true)) (E.taper (y false) (y true)))
    hx zero_lt_one ?_ ?_ ?_).2.2.2
  · refine ⟨.zero,.zero, by simp, ?_⟩
    simp only [Pi.zero_apply, hD.taper_zero_left .zero, hE.taper_zero_left .zero]
    exact P.zero
  · intro a b _ _ u _
    let z := (Multiplicative.ofAdd b, u)
    have hbz : f z ≤ c * g z := hb z
    refine ⟨Profile.step_bar .., Profile.step_bar .., fun z' => ?_, ?_⟩
    · simp only [Profile.smul_apply, Profile.colored, Profile.coe_bar]
      by_cases hz : z' ∈ TimeGroup.rect a b {u}
      · simp only [Set.indicator_of_mem hz, max_eq_left (Profile.nonneg_apply ..)]
        exact hbz
      · simp [hz]
    let F := Profile.colored a b {u} (f z)
    let G := Profile.colored a b {u} (g z)
    have hG : G.Step := Profile.step_bar ..
    change P.rel (D.taper F G) (E.taper F G)
    rcases (f.nonneg z).eq_or_lt with hz|hz
    · have eq : F = 0 := by ext; simp [F, Profile.colored, Profile.coe_bar, ← hz]
      rw [eq, hD.taper_zero_left hG, hE.taper_zero_left hG]
      exact P.zero
    · have hgz : 0 < g z := pos_of_mul_pos_right (hz.trans_le hbz) (by positivity)
      let v : ℝ≥0 := ⟨f z / g z, (div_pos hz hgz).le⟩
      have hv : 0 < v := div_pos hz hgz
      have eq : F = v • G := by
        ext z'
        simp only [F, G, Profile.smul_apply, Profile.colored, Profile.coe_bar,
          max_eq_left (Profile.nonneg_apply ..)]
        by_cases hz' : z' ∈ TimeGroup.rect a b {u}
        · simp only [Set.indicator_of_mem hz']
          exact (div_mul_cancel₀ (f z) hgz.ne').symm
        · simp [hz']
      rw [eq, hD.taper_eq_scale_ramp hv hG, hE.taper_eq_scale_ramp hv hG]
      exact (h.ramp (hG.smul v)).scale _
  · rintro y v hd ⟨hy,hy',hyb,py⟩ ⟨hv,hv',hvb,pv⟩
    have hb : y false ⊔ v false ≤ c • (y true ⊔ v true) := by
      intro z
      simp only [Profile.sup_apply, Profile.smul_apply, mul_max_of_nonneg _ _ c.coe_nonneg]
      exact max_le_max (hyb z) (hvb z)
    have hz (z) : (y false z = 0 ∧ y true z = 0) ∨ (v false z = 0 ∧ v true z = 0) :=
      (hd z).imp (fun h => ⟨h _, h _⟩) (fun h => ⟨h _, h _⟩)
    refine ⟨hy.sup hv, hy'.sup hv', hb, ?_⟩
    simp only [Pi.sup_apply, hD.taper_join hy hy' hv hv' hyb hvb hb hz,
      hE.taper_join hy hy' hv hv' hyb hvb hb hz]
    exact py.sup pv

end Reed

end OAI.NumberTheory.Langlands.ArithmeticIntersections
