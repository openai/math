module

public import OAI.NumberTheory.Langlands.RankLimit.TrialLimit
public import OAI.NumberTheory.Langlands.Prism.PrismLinksJ
public import OAI.NumberTheory.Langlands.RankedInterval
public import OAI.NumberTheory.Langlands.ScoreLimit
import OAI.NumberTheory.Langlands.Prism.PrismLinksSends
import OAI.NumberTheory.Langlands.PrismScore
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.SliceLaw

/-!
# Lower revenue estimate for restricted local charges

After restriction from an ambient room to a segment, a solar
point dominates that of the sliced score but need not equal it.
To search with restricted points we need a limit charging rule.
Assume the sliced scores have a censored nonnegative limit. At
each cap depth we obtain a local point in the limiting room with
a *lower* charge comparison suitable for `TrialLimit`.
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Prism
open BT Filter Topology

section

variable {L M X Y : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M]
    [Lattice X] [Ranked X] [BT X] [Lattice Y] [Ranked Y] [BT Y]
    {o : X} {p : Y} {P : Prism L o} {Q : Prism M p}

/-- The data at one stage of a restriction. -/
structure Tracks (P : Prism L o) (x : X) (f : Score L) (q : L → ℝ) : Prop where
  l2 : f.L2
  le : P.send f ≤ x
  eq (u : L) : q u = P.J (.ind u) x

variable [MetricSpace X] [BTMetric X] [CompleteSpace X]

lemma Tracks.gap {x f q} (h : P.Tracks x f q) :
    Langlands.gap o x ≤ -(f ⊓ (0 : Score L)).mean := by
  have := BTMetric.rankCC X
  apply (gap_anti_right h.le _).trans
  rw [Score.zero_def, ← ((P.sends h.l2).inf_constant 0).rk_sub, shift_zero, Langlands.gap,
    inf_comm, neg_sub]

variable [MetricSpace Y] [BTMetric Y] [CompleteSpace Y]
    {e : M → L} {d : Dimmer o p} {f : Score L}

lemma Dims.tracks (h : Dims P Q e d) (hP : Fluid P) (hQ : Fluid Q)
    (hf : f.L2) {g : Score M} (hg : g.L2) (hle : ∀ b, e (g.ge b) ≤ f.ge b) :
    Q.Tracks (d.restrict (P.send f)) g (fun u => P.J (.ind (e u)) (P.send f)) :=
  ⟨hg, h.le_restrict (P.sends hf) (Q.sends hg) hle, (h.charge hP hQ · _)⟩

lemma Dims.tracks_slice {k : L} {Q : Prism (RankIcc (bot_le (a := k))) p}
    (h : Dims P Q RankIcc.val d) (hP : Fluid P) (hQ : Fluid Q) (hf : f.L2) :
    Q.Tracks (d.restrict (P.send f)) (f.slice bot_le) (fun u => P.J (.ind u.val) (P.send f)) :=
  h.tracks hP hQ hf (hf.slice _) (by simp)

end

variable {I : Type*} {U : UFrame I} {c : I → ℝ}
    {L : I → Type*} {M : Type*} {X : I → Type*} {Y : Type*}
    [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
    [CompleteLattice M] [Ranked M] [CutOK M]
    [∀ i, Lattice (X i)] [∀ i, Ranked (X i)] [∀ i, BT (X i)]
    [Lattice Y] [Ranked Y] [BT Y]
    {o : ∀ i, X i} {p : Y} {P : ∀ i, Prism (L i) (o i)}

structure Claim (Q : Prism M p) (R : RankLimit U L c M) (T : BTLimit U o c p)
    (x : ∀ i, X i) (F : Score M) (q : ∀ i, L i → ℝ) : Prop where
  dry : Dry U o c x
  lower {t} : 0 ≤ t → Q.send F ⊓ shift p t ≤ T.cap t x
  revenue {t} : 0 ≤ t → R.Revenue q (fun u => Q.J (.ind u) (T.cap t x))

variable [∀ i, MetricSpace (X i)] [∀ i, BTMetric (X i)] [∀ i, CompleteSpace (X i)]
    [MetricSpace Y] [BTMetric Y] [CompleteSpace Y]
    {Q : Prism M p} {R : RankLimit U L c M} {T : BTLimit U o c p}
    {x : ∀ i, X i} {F : Score M} {f : ∀ i, Score (L i)} {q : ∀ i, L i → ℝ}

lemma Limits.claim (h : Limits P Q R T)
    (hs : R.HasScore f F) (ht : R.CapsTrace f F) (hb : F.Bounded) (hn : 0 ≤ F)
    (hc : ∀ᶠ i in U.f, Fluid (P i))
    (hx : ∀ᶠ i in U.f, (P i).Tracks (x i) (f i) (q i)) :
    Q.Claim R T x F q := by
  have _r (i) := BTMetric.rankCC (X i)
  have := BTMetric.rankCC Y
  have hd : Tendsto (fun i => c i * gap (o i) (x i)) U.f (𝓝 0) := by
    have hm : Tendsto (fun i => c i * (f i ⊓ 0).mean) U.f (𝓝 0) := by
      simpa only [show R (fun _ => ⊤) = ⊤ from map_top R, Score.pair_ind_top, ← Score.zero_def,
        inf_eq_right.mpr hn, Score.mean_zero] using ht (fun _ => ⊤) 0
    refine squeeze_zero' ?_ ?_ (show Tendsto (fun i => -(c i * (f i ⊓ 0).mean)) _ _ from
      neg_zero (G := ℝ) ▸ hm.neg)
    · exact R.nonneg.mono fun _ hi => mul_nonneg hi (gap_nonneg ..)
    · filter_upwards [R.nonneg, hx] with i hi hx
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left hx.gap hi
  refine ⟨hd, ?_, ?_⟩
  · intro t ht
    refine (h.inf_le_cap (hx.mono fun i hx => (P i).sends hx.l2)
      (Q.sends hb.l2) hs hb ht).trans ?_
    exact T.cap_mono ht (hx.mono fun _ hx => hx.le)
  · intro t ht a b hab
    have hl := ((h.charge_cap x ht b).sub (h.charge_cap x ht a)).sub hd
    rw [sub_zero] at hl
    refine ⟨_, hl, ?_⟩
    filter_upwards [hx, hc, hab, R.nonneg] with i hi hc hab hnn
    rw [← mul_sub, ← mul_sub, hi.eq, hi.eq]
    refine mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr ?_) hnn
    exact (hc.increment_gap _ _ hab).trans (add_le_add_right (gap_lid ..) _)

end OAI.NumberTheory.Langlands.Prism
