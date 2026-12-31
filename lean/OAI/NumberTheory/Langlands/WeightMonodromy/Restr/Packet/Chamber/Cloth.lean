module

public import OAI.NumberTheory.Langlands.Cluster
public import OAI.NumberTheory.Langlands.MeasureDefs
import OAI.NumberTheory.Langlands.PhaseFold
import OAI.NumberTheory.Langlands.BandMeasure
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Estimates

/-!
# Fundamental cloth

For critical bends we work on profiles over a single phase period,
with a budget on row occupancy. Here we prepare cuts on the slope axis
and a repeated-halving lemma.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber

open Real Set

variable {G : Type} {P : PhaseData G} {B : ℝ} {x y : StepProfile G}

/-- Fundamental budget condition. -/
def Fits (P : PhaseData G) (B : ℝ) (x : StepProfile G) : Prop :=
  ∃ l b z, P.Veil l b z ∧ b ≤ B ∧ x ≤ z

variable {a b c l : ℝ}

lemma fits (h : P.Veil l b x) (hb : b ≤ B) : Fits P B x :=
  ⟨l, b, x, h, hb, le_rfl⟩

lemma Fits.mono (h : Fits P B y) (he : x ≤ y) : Fits P B x := by
  obtain ⟨_, _, _, v, hb, k⟩ := h
  exact ⟨_, _, _, v, hb, he.trans k⟩

lemma scale_le (x : StepProfile G) {t} (ht : t ≤ 1) : x.scale t ≤ x :=
  (StepProfile.scale_mono le_rfl ht).trans_eq x.scale_one

lemma Fits.interval (h : Fits P B x) :
    ∃ l, x.support ≤ Band.Ico l (l + P.L) := by
  obtain ⟨_, _, _, v, -, k⟩ := h
  exact ⟨_, (StepProfile.support_mono k).trans v.interval⟩

def tail (x : StepProfile G) (a : ℝ) : StepProfile G :=
  x.restrict (Band.Ico a x.support.right)

lemma tail_le (x : StepProfile G) (a) : tail x a ≤ x := x.restrict_le _

lemma tail_apply (x : StepProfile G) (a s g) :
    tail x a s g = if a ≤ s then x s g else 0 := by
  simp only [tail, StepProfile.restrict_apply, Band.mem_Ico, mem_Ico]
  by_cases hx : x s g = 0
  · simp [hx]
  · simp [(x.support.le_hull (show (s,g) ∈ _ from hx)).2]

lemma tail_join (x y : StepProfile G) (a) : tail (x ⊔ y) a = tail x a ⊔ tail y a := by
  ext s g
  simp only [tail_apply, StepProfile.sup_apply]
  split
  · rfl
  · exact (max_self _).symm

lemma tail_mono (h : x ≤ y) (a) : tail x a ≤ tail y a := by
  rw [← sup_eq_right, ← tail_join, sup_eq_right.mpr h]

lemma tail_eq (h : x.support ≤ Band.Ico a b) : tail x a = x := by
  ext s g
  rw [tail_apply]
  by_cases hx : x s g = 0
  · simp [hx]
  · exact ite_eq_left (h (show (s,g) ∈ _ from hx)).1

lemma tail_zero (h : x.support ≤ Band.Ico a b) (hc : b ≤ c) : tail x c = 0 := by
  ext s g
  rw [tail_apply, StepProfile.zero_apply]
  by_cases hx : x s g = 0
  · simp [hx]
  · exact ite_eq_right (not_le_of_gt (((h (show (s,g) ∈ _ from hx)).2.trans_le hc)))

private lemma raw_tail (P : PhaseData G) (x) (a s r) :
    P.raw (tail x a) s r = if a ≤ s then P.raw x s r else 0 := by
  classical
  split <;> simp [PhaseData.raw_apply, tail_apply, *]

private lemma veil_tail (h : P.Veil l b x) (ha : l ≤ a) : P.Veil a b (tail x a) := by
  refine ⟨h.nonneg, ?_, fun s r => ?_⟩
  · rw [tail, StepProfile.support_restrict]
    intro _ hp
    exact ⟨hp.2.1, (h.interval hp.1).2.trans_le (by gcongr)⟩
  · rw [raw_tail]
    split
    · exact h.flat s r
    · exact .inl rfl

lemma cluster_tail {j} (h : P.Cluster l j b c x y) (ha : l ≤ a) :
    P.Cluster a j b c (tail x a) (tail y (a + j * P.L)) := by
  refine ⟨veil_tail h.left ha, veil_tail h.right (by gcongr), ?_, h.nonneg, ?_⟩
  · intro s r
    simp [raw_tail, h.equal s r]
  · intro s g k hx hy
    rw [tail_apply] at hx hy
    simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at hx hy
    exact h.contact hx.2 hy.2

private lemma vanishes (P : PhaseData G)
    (h : x.support ≤ Band.Ico a b) {s} (hs : s ∉ Ico a b) (r) :
    P.raw x s r = 0 := by
  by_contra hn
  exact hs (x.lump_support P.row h (show (s,r) ∈ _ from hn))

private lemma apart (hp : P.Valid) (hf : Fits P B (x ⊔ y))
    (hx : x.support ≤ Band.Ico a c) (hy : y.support ≤ Band.Ico c b) :
    P.Apart x y := by
  obtain ⟨l, hl⟩ := hf.interval
  rw [StepProfile.support_sup, sup_le_iff] at hl
  intro s r
  obtain ⟨i, hi⟩ := (existsUnique_add_zsmul_mem_Ico hp.L_pos s l).exists
  rw [zsmul_eq_mul] at hi
  have e (z) (hz : StepProfile.support z ≤ Band.Ico l (l + P.L)) :
      P.fold z s r = P.raw z (s + i * P.L) ((P.step ^ i) r) :=
    (P.fold_period _ s r i).symm.trans
      ((P.raw z).fold_of_short hp.L_pos _ (z.lump_support P.row hz) hi _)
  rw [e x hl.1, e y hl.2]
  rcases lt_or_ge (s + i * P.L) c with h|h
  · exact .inr (vanishes P hy (fun k => h.not_ge k.1) _)
  · exact .inl (vanishes P hx (fun k => h.not_gt k.2) _)

private lemma split_interval (hp : P.Valid) (hf : Fits P B x)
    (hx : x.support ≤ Band.Ico a b) (c) :
    ∃ y z : StepProfile G,
      x = y ⊔ z ∧ Disjoint y z ∧ P.Apart y z ∧
      y.support ≤ Band.Ico a c ∧ z.support ≤ Band.Ico c b := by
  let y := x.restrict (Band.Ico a c)
  let z := x.restrict (Band.Ico c b)
  have hy : y.support ≤ Band.Ico a c := by
    rw [StepProfile.support_restrict]; exact inf_le_right
  have hz : z.support ≤ Band.Ico c b := by
    rw [StepProfile.support_restrict]; exact inf_le_right
  have e : x = y ⊔ z := by
    refine le_antisymm ?_ (sup_le (x.restrict_le _) (x.restrict_le _))
    rw [StepProfile.le_iff]
    intro s g
    by_cases h : x s g = 0
    · rw [h]; exact StepProfile.nonneg ..
    obtain ⟨ha, hb⟩ : a ≤ s ∧ s < b := hx (show (s,g) ∈ _ from h)
    simp [y, z, mem_Ico, ha, hb]
    rcases lt_or_ge s c with h'|h'
    · exact .inl (ite_eq_left h').ge
    · exact .inr (ite_eq_left h').ge
  rw [e] at hf
  refine ⟨y, z, e, StepProfile.disjoint_support.mp ?_, apart hp hf hy hz, hy, hz⟩
  exact Band.disjoint_iff.mpr fun _ _ k h => (hy k).2.not_ge (hz h).1


private lemma exp_half (h : a ≤ b) : ∃ c ∈ Icc a b, exp c = (exp a + exp b) / 2 := by
  have em := exp_log (by positivity : 0 < (exp a + exp b) / 2)
  refine ⟨_, ⟨exp_le_exp.mp ?_, exp_le_exp.mp ?_⟩, em⟩ <;>
    rw [em] <;> linarith only [exp_le_exp.mpr h]

/-- If discrepancy is subadditive in splitting apart, and bounded by
a constant times mass times price uncertainty on each slope interval,
it is nonpositive. -/
lemma no_excess [Finite G] (hp : P.Valid) (hx : Fits P B x)
    (hs : x.support ≤ Band.Ico a b) (hab : a ≤ b)
    (D : StepProfile G → ℝ) (C : ℝ)
    (bound : ∀ y ≤ x, ∀ c d, y.support ≤ Band.Ico c d → a ≤ c → c ≤ d → d ≤ b →
      D y ≤ C * y.mass * (exp d - exp c))
    (split : ∀ y z, y ⊔ z ≤ x → Disjoint y z → P.Apart y z →
      D (y ⊔ z) ≤ D y + D z) :
    D x ≤ 0 := by
  let good (u : StepProfile G × ℝ × ℝ) := u.1 ≤ x ∧
    u.1.support ≤ Band.Ico u.2.1 u.2.2 ∧ a ≤ u.2.1 ∧ u.2.1 ≤ u.2.2 ∧ u.2.2 ≤ b
  refine squeeze_halving good (fun u => D u.1)
    (fun u => C * u.1.mass * (exp u.2.2 - exp u.2.1))
    (fun _ h => bound _ h.1 _ _ h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
    ?_ (x,a,b) ⟨le_rfl, hs, le_rfl, hab, le_rfl⟩
  rintro ⟨w,c,d⟩ hw
  simp only [good] at hw
  obtain ⟨he,hws,hac,hcd,hdb⟩ := hw
  obtain ⟨m, ⟨hcm,hmd⟩, hm⟩ := exp_half hcd
  obtain ⟨y,z,rfl,dis,ha,hy,hz⟩ := split_interval hp (hx.mono he) hws m
  refine ⟨(y,c,m), (z,m,d),
    ⟨sup_le_iff.mp he |>.1, hy, hac, hcm, hmd.trans hdb⟩,
    ⟨sup_le_iff.mp he |>.2, hz, hac.trans hcm, hmd, hdb⟩,
    split y z he dis ha, le_of_eq ?_⟩
  dsimp only
  rw [hm, StepProfile.mass_sup dis]
  ring

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber
