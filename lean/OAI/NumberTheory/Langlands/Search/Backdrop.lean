module

public import OAI.NumberTheory.Langlands.Search.Fixed
public import OAI.NumberTheory.Langlands.Compress.Local.LocalCompress
public import OAI.NumberTheory.Langlands.Search.Compartment
public import OAI.NumberTheory.Langlands.Prism.RaySlice
public import OAI.NumberTheory.Langlands.BT.AptAPI
import OAI.NumberTheory.Langlands.RankLimit.SlopeTrial
import OAI.NumberTheory.Langlands.TrialSlack
import OAI.NumberTheory.Langlands.Clean
import OAI.NumberTheory.Langlands.Search.LiftPair
import OAI.NumberTheory.Langlands.Degree.NeutralHN
import OAI.NumberTheory.Langlands.BT.Dimmer.DimmerRestrict
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.PrismScore
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.ScoreDegree

/-!
# Local comparisons for a censored limit of compartments on segments
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Search
open BT _root_.Filter

variable {I : Type} {U : UFrame I} {c : I → ℝ}
    {L : Type} {S : I → Type} {M : Type}
    [CompleteLattice L] [Ranked L] [CutOK L]
    [∀ i, CompleteLattice (S i)] [∀ i, Ranked (S i)] [∀ i, CutOK (S i)]
    [CompleteLattice M] [Ranked M] [CutOK M]
    {k : ∀ i, S i}

public structure Backdrop (D : Degree L) (E : Degree M)
    (Λ : I → ℝ) (d : ∀ i, Degree (S i)) (H : ∀ i, Score L → Score (S i))
    (R : RankLimit U (fun i => RankIcc (bot_le (a := k i))) c M)
    (emit : Score L → Score M) : Prop where
  target : E.Neutral
  basic (i) : BasicCompartment (Λ i) D (d i) (H i)
  relax : R.Relaxes (fun i u => d i u.val) E
  reach {f} : Score.Bounded f → R.Reaches (fun i => (H i f).slice bot_le) (emit f)

variable {D : Degree L} {E : Degree M}
    {Λ : I → ℝ} {d : ∀ i, Degree (S i)} {H : ∀ i, Score L → Score (S i)}
    {R : RankLimit U (fun i => RankIcc (bot_le (a := k i))) c M}
    {emit : Score L → Score M}

namespace Backdrop

omit [CutOK L] in
lemma source (h : Backdrop D E Λ d H R emit) : D.Neutral :=
  (h.basic (Classical.choice U.f.nonempty_of_neBot)).source

public lemma slack (h : Backdrop D E Λ d H R emit) : Slack D E emit := by
  refine .of_trial h.source h.target (fun _ hf => (h.reach hf).bounded) (fun f hf => ?_)
  refine h.relax.slopeTrial (q := fun i u => (H i f).pair (.ind u))
    (h.reach (h.source.tilt_bounded hf))
    (h.reach hf).revenue_low (.of_forall fun i => ?_)
  refine ⟨_, ((h.basic i).hn hf).symm, fun u => ?_⟩
  rw [Degree.add_apply, Score.degree_apply ((h.basic i).l2 hf.l2).l1]

variable {X : Type} [Lattice X] [Ranked X] [BT X] {o : X} {P : Prism L o}

lemma bound [RankCC X] {f : Score L} (hf : f.Bounded) : IsScalarBound o (P.send f) :=
  let ⟨_,_,hr⟩ := hf.exists_inRange
  ⟨_, (P.sends_bounded hf).bounds hr⟩

omit [CutOK L] [CutOK M] in
lemma linked {Y : Type} [Lattice Y] [Ranked Y] [BT Y]
    [MetricSpace X] [BTMetric X] [Flat X]
    [MetricSpace Y] [BTMetric Y] [Flat Y]
    {p : Y} {Q : Prism M p} {Λ n : ℝ} {T : X → Y}
    (h : LocalCompartment Λ D E emit n P Q T)
    {x y z : X} {a : ℝ} (hx : IsScalarBound o x) (hy : IsScalarBound o y)
    (hz : IsScalarBound o z) (e : interp x y a = z) :
    interp (T x) (T y) a = T z := by
  have : CAT0 X := Flat.cat
  have : CAT0 Y := Flat.cat
  rw [← interp_clamp] at e ⊢
  have h1 := le_max_left 0 (min a 1)
  have h2 := max_le zero_le_one (min_le_right a 1)
  symm
  apply eq_interp h1 h2
  · rw [dist_eq_d₂, dist_eq_d₂,h.dist hz hx,h.dist hx hy, ← e, ← dist_eq_d₂,
      dist_interp_left x y h1 h2, dist_eq_d₂, mul_div_assoc]
  · rw [dist_eq_d₂, dist_eq_d₂,h.dist hz hy,h.dist hx hy]
    rw [← e, ← dist_eq_d₂, dist_interp_right x y h1 h2, dist_eq_d₂, mul_div_assoc]

variable {W Y : I → Type} {Z : Type}
    [MetricSpace X] [BTMetric X] [RankCC X]
    [∀ i, Lattice (W i)] [∀ i, Ranked (W i)] [∀ i, BT (W i)]
    [∀ i, Lattice (Y i)] [∀ i, Ranked (Y i)] [∀ i, BT (Y i)]
    [Lattice Z] [Ranked Z] [BT Z]
    [∀ i, MetricSpace (W i)] [∀ i, BTMetric (W i)] [∀ i, CompleteSpace (W i)]
    [∀ i, MetricSpace (Y i)] [∀ i, BTMetric (Y i)] [∀ i, CompleteSpace (Y i)]
    [MetricSpace Z] [BTMetric Z] [CompleteSpace Z]
    {w : ∀ i, W i} {y : ∀ i, Y i} {z : Z}
    {T : BTLimit U y c z}
    {Pw : ∀ i, Prism (S i) (w i)}
    {Py : ∀ i, Prism (RankIcc (bot_le (a := k i))) (y i)}
    {Q : Prism M z}
    {dim : ∀ i, Dimmer (w i) (y i)}
    {lift : ∀ i, X → W i}
    {n : ℝ} {C : Compress D E}

public lemma echo [Prism.FluidAPI] [AptAPI.{0}]
    (h : Backdrop D E Λ d H R C.S) (hn : 0 < n)
    (hl : ∀ i, LocalCompartment (Λ i) D (d i) (H i) n P (Pw i) (lift i))
    (hd : ∀ i, Prism.Dims (Pw i) (Py i) RankIcc.val (dim i))
    (lim : Prism.Limits Py Q R T) :
    let obs (x) (i) := (dim i).restrict (lift i x)
    (∀ {f}, Score.Bounded f → 0 ≤ f → Dry U y c (obs (P.send f))) ∧
      ∃ r : C.Local P Q, ∀ t x, r.R t x = T.cap t (obs x) := by
  intro obs
  have _ (i) := BTMetric.rankCC (W i)
  have _ (i) := BTMetric.rankCC (Y i)
  have := BTMetric.rankCC Z
  have := AptAPI.flat X
  have _ (i) := AptAPI.flat (W i)
  have _ (i) := AptAPI.flat (Y i)
  have := AptAPI.flat Z
  have claim {f} (hf : Score.Bounded f) (hf0 : 0 ≤ f) :
      Q.Claim R T (obs (P.send f)) (C.S f)
        (fun i u => (Pw i).J (.ind u.val) ((Pw i).send (H i f))) := by
    obtain ⟨_,_,hr⟩ := hf.exists_inRange
    have hh := lim.claim_slice (.of_forall hd)
      (.of_forall fun i => (h.basic i).l2 hf.l2)
      (C.inRange (show f.InRange 0 _ from ⟨hf0,hr.2⟩)).1 (h.reach hf)
    simpa only [obs,fun i => (hl i).send hf] using hh
  refine ⟨fun hf hf0 => (claim hf hf0).dry, ?_⟩
  have test {t} (ht : 0 ≤ t) {f} (hf : Score.Bounded f) (hf0 : 0 ≤ f) :
      C.TestDepth P Q n t f (T.cap t (obs (P.send f))) := by
    refine ⟨h.source,h.target,hn,ht,hf,hf0,T.cap_mem ht _,(claim hf hf0).lower ht,?_⟩
    obtain ⟨j⟩ := U.f.nonempty_of_neBot
    obtain ⟨D',_,ha,-⟩ := (hl j).local_hn (bound hf)
    refine ⟨D',ha,h.relax.slopeTrial
      (q := fun i u => n * (Pw i).J (.ind u) ((Pw i).send (H i f)))
      (h.reach (ha.bounded h.source hn hf hf0))
      (((claim hf hf0).revenue ht).mul hn.le) (.of_forall fun i => ?_)⟩
    obtain ⟨D'',F,hb,hF,eq⟩ := (hl i).local_hn (bound hf)
    obtain rfl : D' = D'' := Degree.ext fun u => (ha u).trans (hb u).symm
    rw [(hl i).send hf] at hF
    exact ⟨F,eq.symm,hF⟩
  refine ⟨{
    R := fun t x => T.cap t (obs x)
    range := fun ht _ => T.cap_mem ht _
    clip := fun ht hu _ => T.cap_clip hu (ht.trans hu) _
    lower := fun ht _ hf hf0 => (test ht hf hf0).lower
    upper := fun ht _ hf hf0 => (test ht hf hf0).upper
    exact_neutral := fun ht _ hf hf0 => (test ht hf hf0).exact_neutral
    clean := fun ht _ _ _ _ hf _ => (test ht hf.bounded hf.1).clean
    concave := fun ht _ _ _ hf hf0 hg hg0 hh _ a e =>
      T.interp_cap ht (claim hf hf0).dry (claim hg hg0).dry (.of_forall fun i =>
        ((dim i).interp_le_restrict ..).trans (le_of_eq (congrArg _
          (linked (hl i) (bound hf) (bound hg) (bound hh) e)))) }, fun _ _ => rfl⟩

end Backdrop
end OAI.NumberTheory.Langlands.Search
