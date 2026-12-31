module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Mesh
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.GaussianPot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Separate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.LegPair

/-!
# Winding payment from local lower asymptotics

Superadditivity of credit along a split, and assembly lemmas at a
single focus and then through aggregation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open Combinatorics.Langlands

open ArithmeticIntersections Price _root_.MeasureTheory ProbabilityTheory

variable {R : Arith} [R.Coherent] {u : R.Place}
  {K : GField} {p : Nat.Primes}
  {s : Arith.Specialization u} {len : R.C → ℝ}
  {X Y : R.Bundle} {P : Profile K.G → X.Cut} {M : K.G → Score2 Y.Cut}
  {σ : u.Eval → FinPlace K}
  {b r w L : ℝ} {I J H : FBand b}
  {k a : K.G → ℝ} {f : K.G → ℝ → ℝ}

lemma overlap_zero_under_stamp {v : FinPlace K}
    (hs : I.len ≤ logPrime v.p) {d : ℝ} {i : K.G} {q q' : Profile K.G}
    (hq : q ≤ stamp I i d) (hq' : q' ≤ stamp I i d) :
    overlap v q q' = 0 := by
  have ht : ThinOrbits v (stamp I i d) := by rw [← leg_stamp]; exact thinOrbits_leg hs
  refine overlap_zero ?_
  intro z z' hn hn' ho
  exact ht z z' ho
    (((q.nonneg z).lt_of_ne hn.symm).trans_le (hq z)).ne'
    (((q'.nonneg z').lt_of_ne hn'.symm).trans_le (hq' z')).ne'

lemma Split.inf_stamp (hs : Split I J H) (i : K.G) (d) :
    (stamp J i d ⊓ stamp H i d).mass = 0 := by
  rw [(disjoint_stamp (Or.inr hs.disjoint)).eq_bot]
  exact Profile.mass_zero

lemma Split.pieces_sup (hs : Split I J H) (h : IsSlots X r w P) :
    pieces X Y P I f M = pieces X Y P J f M ⊔ pieces X Y P H f M := by
  funext i
  rw [Pi.sup_apply]
  unfold pieces piece
  rw [← IndepPair.wound_sup_family]
  congr 1
  funext t
  rw [← hs.stamp_eq, h.slot_add (hs.inf_stamp ..)]

variable {j : (X.tensor Y).Cut → ℝ}

lemma Split.credit (hs : Split I J H)
    (h : LossSlots s X r w P σ) (hl : u.Focus len)
    (hr : s.ReadPair len X Y) (hj : s.Credible len (X.tensor Y) j)
    (hp : ∀ e, I.len ≤ logPrime (σ e).p) (hf : Eligible I w L a f) :
    s.credit len (X.tensor Y) j (pieces X Y P J f M) +
      s.credit len (X.tensor Y) j (pieces X Y P H f M) ≤
      s.credit len (X.tensor Y) j (pieces X Y P I f M) := by
  rw [hs.pieces_sup h.toIsSlots]
  refine h.credit_sup hl hr hj ?_ (fun i => hs.inf_stamp ..) ?_
    ((hf.subband hs.left).piece_le h.toIsSlots) ((hf.subband hs.right).piece_le h.toIsSlots)
  · rw [show stamps J a + stamps H a = stamps I a from funext fun i => hs.stamp_eq ..]
    exact hf.fits
  · exact fun i e => overlap_zero_under_stamp (hp e)
      (stamp_le_stamp hs.left le_rfl) (stamp_le_stamp hs.right le_rfl)

/-- Credit normalized by the per-label tile. -/
def coin (s : Arith.Specialization u) (len : R.C → ℝ)
    (X Y : R.Bundle) (P : Profile K.G → X.Cut) (M : K.G → Score2 Y.Cut)
    (j : (X.tensor Y).Cut → ℝ)
    (f : K.G → ℝ → ℝ) (J : FBand b) :=
  s.credit len (X.tensor Y) j (pieces X Y P J f M) / (tile J / Nat.card K.G)

lemma pays_mesh
    (h : LossSlots s X 1 w P σ) (e : u.Eval)
    (hr : s.ReadPair e.len X Y) (hj : s.Credible e.len (X.tensor Y) j)
    (hp : ∀ e', I.len ≤ logPrime (σ e').p) (hf : Eligible I w L a f)
    (hz : ∀ i, j (pieces X Y P I f M i) = 0)
    (hc : ∀ x < pot (bandKernel (σ e)) f, ∀ᶠ J in mesh I, x ≤ coin s e.len X Y P M j f J) :
    Pays X Y P M (s.lossAt e.len) j I f := by
  rw [hf.pays_iff (StampLoss.eval h e (hp e))]
  refine ⟨hz, ?_⟩
  have hn : (0 : ℝ) < Nat.card K.G := Nat.cast_pos.mpr Nat.card_pos
  rw [one_mul, mul_comm, ← mul_div_assoc, mul_comm, mul_div_assoc, mul_comm]
  refine mesh_sew (fun J => s.credit e.len (X.tensor Y) j (pieces X Y P J f M))
    (fun _ _ _ hL hs => hs.credit h (.eval e) hr hj
      (fun e' => (len_mono hL).trans (hp e')) (hf.subband hL)) ?_
  intro x hx
  filter_upwards [hc _ ((lt_div_iff₀ hn).mp hx)] with J hJ
  rw [coin,div_div_eq_mul_div, ← div_mul_eq_mul_div] at hJ
  exact le_of_mul_le_mul_right hJ hn

lemma coin_zero (h : IsSlots X r w P) (hj : s.Credible len (X.tensor Y) j) :
    coin s len X Y P M j 0 I = 0 := by
  have he : pieces X Y P I 0 M = ⊥ := by
    funext i
    change piece X Y P I i (fun _ => 0) _ = ⊥
    rw [piece_const, stamp_zero,h.slot_zero,map_bot]
  rw [coin,he,hj.credit_bot,zero_div]

lemma Eligible.proper (hf : Eligible I w L a f)
    (h : LossSlots s X r w P σ) (hl : u.Focus len) (hr : s.ReadPair len X Y) :
    s.ProperLoss len (X.tensor Y) (pieces X Y P I f M) :=
  h.proper_tensor hl hr hf.fits (hf.piece_le h.toIsSlots)

lemma Eligible.capture_eval (hf : Eligible I w L a f)
    (h : LossSlots s X r w P σ) (hr : ∀ e : u.Eval, s.ReadPair e.len X Y) :
    ∃ d, ∀ e : u.Eval, s.Captured e.len d (X.tensor Y) (pieces X Y P I f M) := by
  obtain ⟨d,hd⟩ := h.exists_capture hf.fits
  refine ⟨d, fun e => ?_⟩
  exact (h.prism (.eval e)).captured_mono ((hr e).captured_left (hd (.eval e)))
    ((h.proper hf.fits (.eval e)).left (hr e)).indep (hf.piece_le h.toIsSlots)

lemma pays_total
    (h : LossSlots s X r w P σ) (hσ : Sectors σ p) (hp : I.len ≤ logPrime p)
    (hr : ∀ e : u.Eval, s.ReadPair e.len X Y)
    {je : u.Eval → (X.tensor Y).Cut → ℝ}
    (hi : ∀ y, Integrable (fun e => je e y) u.law) (hj : ∀ y, j y = ∫ e, je e y ∂u.law)
    (hf : Eligible I w L a f)
    (he : ∀ e : u.Eval, Pays X Y P M (s.lossAt e.len) (je e) I f) :
    Pays X Y P M (s.lossAt u.len) j I f := by
  rw [hf.pays_iff (StampLoss.total h hσ hp)]
  constructor
  · intro i
    simp [hj, fun e => (he e).zero]
  · obtain ⟨_,hc⟩ := hf.capture_eval (M := M) h hr
    rw [hf.pot_mean hσ, ← integral_const_mul, Arith.Specialization.credit, hj,
      ← s.loss_integral hc, ← integral_add (s.loss_integrable hc) (hi _)]
    refine integral_mono ((hσ.integrable (fun v => pot (bandKernel v) f)).const_mul _)
      ((s.loss_integrable hc).add (hi _)) ?_
    intro e
    have hs := StampLoss.eval h e (I := I) (by rwa [hσ.prime])
    exact ((hf.pays_iff hs).mp (he e)).2

variable {g v : K.G → ℝ → ℝ}

lemma Eligible.zero (hf : Eligible I w L a f) : Eligible I w L a 0 where
  mass := hf.mass
  nonneg _ _ := le_rfl
  le i _ := hf.bound_nonneg i
  mono _ := monotone_const
  lip _ _ _ h := by simpa using mul_nonneg hf.L_nonneg (sub_nonneg.mpr h)

lemma Eligible.corner (hf : Eligible I w L a f) (hg : Eligible I w L a g)
    (hc : CornerOf f g v) : Eligible I w L a v where
  mass := hf.mass
  nonneg i t := by rcases hc i with h | h <;> rw [h]; exact hf.nonneg i t; exact hg.nonneg i t
  le i t := by rcases hc i with h | h <;> rw [h]; exact hf.le i t; exact hg.le i t
  mono i := by rcases hc i with h | h <;> rw [h]; exact hf.mono i; exact hg.mono i
  lip i _ _ hs := by rcases hc i with h | h <;> rw [h]; exact hf.lip i hs; exact hg.lip i hs

lemma Eligible.mid (hf : Eligible I w L a f) (hg : Eligible I w L a g) :
    Eligible I w L a (fun i t => (f i t + g i t) / 2) where
  mass := hf.mass
  nonneg i t := by linarith only [hf.nonneg i t,hg.nonneg i t]
  le i t := by linarith only [hf.le i t,hg.le i t]
  mono i _ _ h := by linarith only [hf.mono i h,hg.mono i h]
  lip i _ _ h := by linarith only [hf.lip i h,hg.lip i h]

/-- Asymptotic one-coordinate step estimate up to a quadratic error.
`q` typically normalized per tile as in `coin`. -/
def StepEstimate (I : FBand b) (w L : ℝ) (a k : K.G → ℝ)
    (q : (K.G → ℝ → ℝ) → FBand b → ℝ) (i : K.G) (D : ℝ) : Prop :=
  ∀ ⦃f g⦄, Eligible I w L a f → Eligible I w L a g → Bump i f g →
    ∀ δ, (∀ t, g i t - f i t ≤ δ) →
    ∀ ε > (0:ℝ), ∀ᶠ J in mesh I,
      pot k g - pot k f - D * δ ^ 2 - ε ≤ q g J - q f J

variable {q : (K.G → ℝ → ℝ) → FBand b → ℝ} {i : K.G} {D : ℝ}

lemma StepEstimate.half (h : StepEstimate I w L a k q i D) :
    StepEstimate I w L a k q i (D / 2) := by
  intro f g hf hg hb δ hδ ε hε
  let v := fun i t => (f i t + g i t) / 2
  have h₁ : Bump i f v :=
    ⟨fun j t => by unfold v; linarith only [hb.le j t],
      fun hj => funext fun _ => by unfold v; rw [hb.eq hj]; ring⟩
  have h₂ : Bump i v g :=
    ⟨fun j t => by unfold v; linarith only [hb.le j t],
      fun hj => funext fun _ => by unfold v; rw [hb.eq hj]; ring⟩
  have hv : Eligible I w L a v := hf.mid hg
  filter_upwards [h hf hv h₁ (δ/2) (fun t => by unfold v; linarith only [hδ t]) _ (half_pos hε),
    h hv hg h₂ (δ/2) (fun t => by unfold v; linarith only [hδ t]) _ (half_pos hε)]
    with J hJ hJ'
  linarith only [hJ,hJ']

lemma StepEstimate.sharp (h : StepEstimate I w L a k q i D)
    (hf : Eligible I w L a f) (hg : Eligible I w L a g)
    (hb : Bump i f g) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ J in mesh I, pot k g - pot k f - ε ≤ q g J - q f J := by
  have hs (n : ℕ) : StepEstimate I w L a k q i (D / 2^n) := by
    induction n with
    | zero => simpa using h
    | succ n ih => rw [pow_succ, ← div_div]; exact ih.half
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (D * a i ^ 2 / (ε/2)) (by norm_num : (1:ℝ) < 2)
  have hn' : D / 2 ^ n * a i ^ 2 < ε/2 := by
    rwa [div_mul_eq_mul_div, div_lt_iff₀' (by positivity), ← div_lt_iff₀ (half_pos hε)]
  filter_upwards [hs n hf hg hb (a i)
    (fun t => (sub_le_self _ (hf.nonneg _ _)).trans (hg.le _ _)) _ (half_pos hε)] with J hJ
  exact le_trans (by linarith only [hn']) hJ

lemma StepEstimate.total (h : ∀ i, ∃ D, StepEstimate I w L a k q i D)
    (hz : ∀ J, q 0 J = 0) (hf : Eligible I w L a f) :
    ∀ x < pot k f, ∀ᶠ J in mesh I, x ≤ q f J := by
  refine Bump.walk (x := 0) (y := f) (fun i t => hf.nonneg i t)
    (fun f => ∀ x < pot k f, ∀ᶠ J in mesh I, x ≤ q f J) ?_ ?_
  · intro x hx
    rw [pot_zero] at hx
    exact .of_forall fun J => hx.le.trans (hz J).ge
  · intro i g v hg hv hb _ _ _ ih x hx
    obtain ⟨D,hD⟩ := h i
    obtain ⟨ε,hε,he⟩ := exists_between (sub_pos.mpr hx)
    filter_upwards [hD.sharp (hf.zero.corner hf hg) (hf.zero.corner hf hv) hb _ hε,
      ih (x + pot k g - pot k v + ε) (by linarith only [he])] with J h₁ h₂
    linarith only [h₁,h₂]

lemma pays_of_step
    (h : LossSlots s X 1 w P σ) (e : u.Eval)
    (hr : s.ReadPair e.len X Y) (hj : s.Credible e.len (X.tensor Y) j)
    (hp : ∀ e', I.len ≤ logPrime (σ e').p) (hf : Eligible I w L a f)
    (hz : ∀ i, j (pieces X Y P I f M i) = 0)
    (hs : ∀ i, ∃ D, StepEstimate I w L a (bandKernel (σ e))
      (coin s e.len X Y P M j) i D) :
    Pays X Y P M (s.lossAt e.len) j I f :=
  pays_mesh h e hr hj hp hf hz
    (StepEstimate.total hs (fun _ => coin_zero h.toIsSlots hj) hf)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
