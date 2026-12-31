module

public import OAI.NumberTheory.Langlands.Prism.PrismLinks
public import OAI.NumberTheory.Langlands.LimitLid
import OAI.NumberTheory.Langlands.Prism.PrismLinksSends
import OAI.NumberTheory.Langlands.Prism.PrismLayer
import OAI.NumberTheory.Langlands.BT.Dimmer.DimmerRestrict
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# Indicator charges through restriction and limits
-/

@[expose] public section

set_option autoImplicit false
namespace OAI.NumberTheory.Langlands.Prism
open BT Filter Topology

section

variable {L X : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    [Lattice X] [Ranked X] [BT X] [RankCC X]
    {o : X} (P : Prism L o) {x y : X}

lemma charge_gap {a b : ℝ} (hab : a ≤ b) (hx : x ∈ Set.Icc (shift o a) (shift o b)) (u : L) :
    P.J (.ind u) x = b * rk u - gap (P.strip a b u) x := by
  rw [P.J_ind hab hx.1 hx.2, P.fee_evaluate, gap, P.rk_strip hab]
  ring

lemma increment_gap_bounded {a b : ℝ} (hab : a ≤ b)
    (hx : x ∈ Set.Icc (shift o a) (shift o b))
    (hy : y ∈ Set.Icc (shift o a) (shift o b))
    {u v} (h : u ≤ v) :
    P.J (.ind v) x - P.J (.ind u) x ≤ P.J (.ind v) y - P.J (.ind u) y + gap x y := by
  simp only [P.J_ind hab hx.1 hx.2, P.J_ind hab hy.1 hy.2, fee_evaluate]
  let U := P.strip a b u
  let V := P.strip a b v
  have h₁ : gap (V ⊓ x) (V ⊓ y) ≤ gap x y := by
    convert gap_mono_left (inf_le_right (a := V) (b := x)) y using 1
    rw [gap, gap, ← inf_assoc, inf_eq_left.mpr inf_le_left]
  have h₂ := (gap_triangle (V ⊓ x) (V ⊓ y) U).trans (add_le_add_left h₁ _)
  have he (z : X) : gap (V ⊓ z) U = rk (V ⊓ z) - rk (U ⊓ z) := by
    rw [gap, inf_comm _ U, ← inf_assoc, inf_eq_left.mpr (P.strip_mono a b h)]
  rw [he, he] at h₂
  dsimp [U, V] at h₂
  linarith

end

section

variable {L M X Y : Type*}
    [CompleteLattice L] [Ranked L] [CutOK L] [CompleteLattice M] [Ranked M] [CutOK M]
    [Lattice X] [Ranked X] [BT X] [Lattice Y] [Ranked Y] [BT Y]
    [MetricSpace X] [BTMetric X] [CompleteSpace X]
    [MetricSpace Y] [BTMetric Y] [CompleteSpace Y]
    {o : X} {p : Y} {P : Prism L o} {Q : Prism M p}

/-- Continuity hypothesis (to be discharged in downstream proofs). -/
def Fluid (P : Prism L o) : Prop := ∀ u, Continuous (P.J (.ind u))

lemma Fluid.increment_gap (hc : Fluid P) (x y : X) {u v} (h : u ≤ v) :
    P.J (.ind v) x - P.J (.ind u) x ≤ P.J (.ind v) y - P.J (.ind u) y + gap x y := by
  have := BTMetric.rankCC X
  have ht (z) := ((hc v).sub (hc u)).continuousAt.tendsto.comp (tendsto_chop o z)
  have hg := BTMetric.continuous_gap.continuousAt.tendsto.comp
    ((tendsto_chop o x).prodMk_nhds (tendsto_chop o y))
  refine le_of_tendsto_of_tendsto (ht x) ((ht y).add hg) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact P.increment_gap_bounded (neg_le_self ht)
    ⟨le_chop .., chop_le _ _ ht⟩ ⟨le_chop .., chop_le _ _ ht⟩ h

variable {e : M → L} {d : Dimmer o p}

omit [CutOK L] [CutOK M] [MetricSpace X] [BTMetric X] [CompleteSpace X]
    [MetricSpace Y] [BTMetric Y] [CompleteSpace Y] in
lemma Dims.rk_eq (h : Dims P Q e d) (u : M) : rk (e u) = rk u := by
  rw [← P.rk_rect ⟨1,one_pos⟩, ← h, d.rk_emb, rk_rect]

lemma Dims.charge (h : Dims P Q e d) (hP : Fluid P) (hQ : Fluid Q) (u : M) (x : X) :
    P.J (.ind (e u)) x = Q.J (.ind u) (d.restrict x) := by
  have := BTMetric.rankCC X
  have := BTMetric.rankCC Y
  apply tendsto_nhds_unique_of_eventuallyEq
    ((hP _).continuousAt.tendsto.comp (tendsto_chop o x))
    (((hQ _).comp d.continuous_restrict).continuousAt.tendsto.comp (tendsto_chop o x))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  set z := chop o x t
  have hx : z ∈ Set.Icc (shift o (-t)) (shift o t) :=
    ⟨le_chop .., chop_le _ _ ht.le⟩
  have hy : d.restrict z ∈ Set.Icc (shift p (-t)) (shift p t) := by
    simpa [d.restrict_shift, d.restrict_base] using
      And.intro (d.monotone_restrict hx.1) (d.monotone_restrict hx.2)
  dsimp only [Function.comp_apply]
  rw [P.charge_gap (neg_le_self ht.le) hx, Q.charge_gap (neg_le_self ht.le) hy, h.rk_eq]
  let f : Frame := ⟨-t, ⟨t - -t, by linarith⟩⟩
  have hz : f.Has o z := ⟨hx.1, by simpa [f, Frame.hi] using hx.2⟩
  rw [strip, strip, dite_eq_left f.w.2, dite_eq_left f.w.2, ← h]
  exact congrArg (_ - ·) (d.gap_make_emb hz _)

end

variable {I : Type*} {U : UFrame I} {c : I → ℝ}
    {L : I → Type*} {M : Type*} {X : I → Type*} {Y : Type*}
    [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
    [CompleteLattice M] [Ranked M] [CutOK M]
    [∀ i, Lattice (X i)] [∀ i, Ranked (X i)] [∀ i, BT (X i)] [∀ i, RankCC (X i)]
    [Lattice Y] [Ranked Y] [BT Y] [RankCC Y]
    {o : ∀ i, X i} {p : Y} {P : ∀ i, Prism (L i) (o i)} {Q : Prism M p}
    {R : RankLimit U L c M} {T : BTLimit U o c p}

lemma Limits.charge_cap (h : Limits P Q R T) (x : ∀ i, X i) {t : ℝ} (ht : 0 ≤ t) (u : ∀ i, L i) :
    Tendsto (fun i => c i * (P i).J (.ind (u i)) (lid (o i) t (x i))) U.f
      (𝓝 (Q.J (.ind (R u)) (T.cap t x))) := by
  have hb : StdBound U o (fun i => (P i).strip 0 t (u i)) :=
    .mk 0 t (.of_forall fun _ => ⟨le_strip .., strip_le _ ht _⟩)
  rw [Q.charge_gap ht (by simpa using T.cap_mem ht x), ← h.lim_strip]
  refine (((R.tendsto_rk u).const_mul t).sub (T.tendsto_gap hb (.lid _ ht x))).congr ?_
  intro i
  rw [(P i).charge_gap ht (by simpa using lid_mem (o i) ht (x i))]
  ring

end OAI.NumberTheory.Langlands.Prism
