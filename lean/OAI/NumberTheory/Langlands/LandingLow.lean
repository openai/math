module

public import OAI.NumberTheory.Langlands.Prism.RayLimit
public import OAI.NumberTheory.Langlands.RankLimit.Reaches
import OAI.NumberTheory.Langlands.RankLimit.Recorded
import OAI.NumberTheory.Langlands.RankLimit.ScoreLimitMoment
import OAI.NumberTheory.Langlands.RankLimit.HasScore.ScoreLimitOps
import OAI.NumberTheory.Langlands.Prism.PrismLinksSends
import OAI.NumberTheory.Langlands.PrismScore
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Limit revenue in any window containing the target

A signed and L² version of the limit claim. Only need caps above
the target here. The order part applies the unsigned lemma to a shift;
for costs we give the charge bound without shifting.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
open BT BTMetric Filter Topology

section
variable {X : Type} [Lattice X] [Ranked X] [BT X] (o x : X) {a b : ℝ}

def BT.pan (a b : ℝ) := (x ⊓ shift o b) ⊔ shift o a

theorem BT.pan_mem (hab : a ≤ b) : pan o x a b ∈ Set.Icc (shift o a) (shift o b) :=
  ⟨le_sup_right, sup_le inf_le_right (shift_mono_right _ hab)⟩

theorem BT.pan_shift (hab : a ≤ b) :
    shift (pan o x a b) (-a) = lid o (b-a) (shift x (-a)) := by
  rw [pan, shift_sup, shift_inf, shift_shift, shift_shift, add_neg_cancel, shift_zero,
    sup_comm, lid, sup_inf_assoc_of_le _ (le_shift o (sub_nonneg.mpr hab))]
  rfl

theorem BT.gap_pan (hab : a ≤ b) : gap (pan o x a b) x ≤ gap (shift o a) x := by
  rw [← gap_shift_shift _ _ (-a), pan_shift _ _ hab]
  apply (gap_lid ..).trans
  rw [← gap_shift_shift (shift o a) x (-a), shift_shift, add_neg_cancel, shift_zero]

end

variable {I : Type} {U : UFrame I} {c : I → ℝ}
    {L : I → Type} {M : Type}
    [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
    [CompleteLattice M] [Ranked M] [CutOK M]
    {R : RankLimit U L c M}
    {f g : ∀ i, Score (L i)} {F : Score M}

theorem RankLimit.Records.close_d2 (hf : R.Records f F) (hg : R.Records g F) :
    Tendsto (fun i => √(c i) * (f i).d2 (g i)) U.f (𝓝 0) := by
  obtain ⟨x,hx,hxf⟩ := hf.rep
  obtain ⟨y,hy,hyg⟩ := hg.rep
  have h := hx.tendsto_d2 hy
  let z : Score2 M := ⟨F,hf.l2⟩
  change Tendsto _ _ (𝓝 (dist z z)) at h
  rw [dist_self] at h
  refine h.congr' ?_
  filter_upwards [hxf, hyg] with i hi hj
  rw [hi,hj]

variable {X : I → Type} {Y : Type}
    [∀ i, Lattice (X i)] [∀ i, Ranked (X i)] [∀ i, BT (X i)]
    [Lattice Y] [Ranked Y] [BT Y]
    {o : ∀ i, X i} {p : Y}
    (T : BTLimit U o c p)
    (x : ∀ i, X i) {a b : ℝ}

theorem BT.StdBound.pan (hab : a ≤ b) :
    StdBound U o (fun i => BT.pan (o i) (x i) a b) :=
  .mk _ _ (.of_forall fun _ => pan_mem _ _ hab)

def BTLimit.look (a b : ℝ) := T.lim (fun i => pan (o i) (x i) a b)

theorem BTLimit.shift_look (hab : a ≤ b) :
    shift (T.look x a b) (-a) = T.cap (b-a) (fun i => shift (x i) (-a)) := by
  rw [look, ← T.lim_shift (.pan x hab)]
  exact congrArg T.lim (funext fun i => pan_shift _ _ hab)

theorem BTLimit.look_mem (hab : a ≤ b) :
    T.look x a b ∈ Set.Icc (shift p a) (shift p b) := by
  simp only [Set.mem_Icc]
  rw [← shift_le_shift_iff (t := -a), ← shift_le_shift_iff (x := T.look x a b) (t := -a),
    T.shift_look x hab, shift_shift, shift_shift, add_neg_cancel, shift_zero]
  exact T.cap_mem (sub_nonneg.mpr hab) _

variable {x T} {P : ∀ i, Prism (L i) (o i)} {Q : Prism M p}
    {q : ∀ i, L i → ℝ}

namespace Prism

theorem Limits.charge_pan [∀ i, RankCC (X i)] [RankCC Y] (h : Limits P Q R T)
    (x : ∀ i, X i) (hab : a ≤ b) (u : ∀ i, L i) :
    Tendsto (fun i => c i * (P i).J (.ind (u i)) (pan (o i) (x i) a b)) U.f
      (𝓝 (Q.J (.ind (R u)) (T.look x a b))) := by
  have hb : StdBound U o (fun i => (P i).strip a b (u i)) :=
    .mk _ _ (.of_forall fun _ => ⟨le_strip .., strip_le _ hab _⟩)
  rw [Q.charge_gap hab (T.look_mem x hab), ← h.lim_strip]
  refine (((R.tendsto_rk u).const_mul b).sub (T.tendsto_gap hb (.pan x hab))).congr ?_
  intro i
  rw [(P i).charge_gap hab (pan_mem _ _ hab)]
  ring

variable [∀ i, MetricSpace (X i)] [∀ i, BTMetric (X i)] [∀ i, CompleteSpace (X i)]
    [RankCC Y]

theorem Limits.forecast (h : Limits P Q R T)
    (hs : R.Reaches f F) (hc : ∀ᶠ i in U.f, Fluid (P i))
    (hx : ∀ᶠ i in U.f, (P i).Tracks (x i) (f i) (q i))
    (hab : a ≤ b) (hf : F.InRange a b) :
    Q.send F ≤ T.look x a b ∧
      R.Revenue q (fun u => Q.J (.ind u) (T.look x a b)) ∧
      Tendsto (fun i => √(c i) *
        dist (x i ⊓ shift (o i) b) (pan (o i) (x i) a b)) U.f (𝓝 0) := by
  have _r (i) := BTMetric.rankCC (X i)
  have hl := hs.caps a
  rw [inf_eq_right.mpr hf.1] at hl
  have hm := R.records_constant a
  refine ⟨?_, ?_, ?_⟩
  · rw [← shift_le_shift_iff (t := -a), T.shift_look x hab]
    have ht := sub_nonneg.mpr hab
    have hs' := Q.sends_bounded hs.bounded
    have he : shift (Q.send F) (-a) ≤ shift p (b-a) := by
      rw [sub_eq_add_neg, ← shift_shift, shift_le_shift_iff]
      exact hs'.mono (Q.sends_constant b) hf.2
    rw [← inf_eq_left.mpr he]
    exact (h.inf_le_cap (hx.mono fun i hi => ((P i).sends hi.l2).addConst (-a))
      (hs'.addConst (-a)) (hs.hasScore.addConst tendsto_const_nhds)
      (hs.bounded.addConst _) ht).trans
        (T.cap_mono ht (hx.mono fun _ hi => shift_mono_left _ hi.le))
  · intro u v huv
    have hh := ((h.charge_pan x hab v).sub (h.charge_pan x hab u)).sub (hm.mean.sub hl.mean)
    rw [sub_self, sub_zero] at hh
    refine ⟨_, hh, ?_⟩
    filter_upwards [hx,hc,huv,R.nonneg] with i hi hc huv hn
    rw [← mul_sub, ← mul_sub, ← mul_sub, hi.eq, hi.eq]
    refine mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr ?_) hn
    refine (hc.increment_gap _ _ huv).trans (add_le_add le_rfl ?_)
    refine (gap_pan _ _ hab).trans ((gap_anti_right hi.le _).trans ?_)
    rw [gap, inf_comm, ← ((P i).sends_constant a).rk_sub,
      ← (((P i).sends hi.l2).inf_constant a).rk_sub]
    linarith
  · refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ (hl.close_d2 hm)
    filter_upwards [hx] with i hi
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    have hd := dist_sup_right_le ((P i).send (f i) ⊓ shift (o i) a)
      (shift (o i) a) (x i ⊓ shift (o i) b)
    rw [sup_eq_right.mpr (inf_le_inf hi.le (shift_mono_right _ hab)), sup_comm] at hd
    refine hd.trans ?_
    rw [dist_eq_d₂]
    exact (((P i).sends hi.l2).inf_constant a).d₂_le ((P i).sends_constant a)

end Prism
end OAI.NumberTheory.Langlands
