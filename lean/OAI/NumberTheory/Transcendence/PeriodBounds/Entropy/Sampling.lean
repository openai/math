module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.DigitCalibration
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Compression.Match
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic

/-!
# Readout assembly: heating coordinates of a cut

A cut is first made by packing, and then read using heat (GHZ). Exact
nested cuts give simultaneous product coordinates, so we can compute
distances without any error; and nesting up to a permutation of vanishing
support fraction suffices, since such a permutation acts trivially. For
readings of refined statistics, we use a third common cut to get nesting.
This implies uniqueness; equivariance and products follow from how the
cut codes transform.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter Topology OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.Circuit Compression
open scoped Alphabet

variable {ι : Type} {w : ValuedScale ι} (B : Sites w)

abbrev Sites.scale : Compression.Scale ι := ⟨w.U, B.length, B.large⟩

namespace TemperatureCalibration

variable [Digit]

def post (w : ValuedScale ι) (Y : ι → Type) [∀ i, Alphabet (Y i)] : Safe w :=
  letI : ∀ i, Fintype (Y i) := fun _ => Fintype.ofFinite _
  letI : ∀ i, DecidableEq (Y i) := fun _ => Classical.typeDecidableEq _
  Safe.mkOf w Y

structure Cal (X : Safe w) (r : ℝ) : Prop where
  neat : X.Neat
  rate : X.HasRate (B.v * r)

lemma cal_row (X : Type) [Alphabet X] : Cal B (B.row X) (width X) :=
  ⟨B.neat_row _, B.hasRate_row _⟩

variable {B}

lemma Cal.tail {T K : Safe w} {r k : ℝ} (t : Cal B T r) (s : Cal B K k)
    {Y : ι → Type} [∀ i, Alphabet (Y i)] (e : ∀ i, T i ≃ K i × Y i) :
    Cal B (post w Y) (r - k) := by
  refine ⟨(t.neat.equiv (Y := K ◇ post w Y) e).snd, ?_⟩
  have h := t.rate.equiv (Y := K ◇ post w Y) e
  rw [mul_sub]
  refine (Tendsto.sub h s.rate).congr fun i => ?_
  rw [show (K ◇ post w Y).dim i = _ from Frame.dim_prod K.toFrame (post w Y).toFrame i,
    Real.log_mul (K.dim_pos i).ne' ((post w Y).dim_pos i).ne']
  ring

variable {W : Safe w → Type*} [Wires W] [∀ X, MetricSpace (W X)] [IsometricGates W] [Nice W] (E : TemperatureCalibration W)

variable {b l t l' t' : ℝ}

lemma heat_merge {T X Y : Safe w} (hx : X.Neat) (hy : Y.Neat)
    (e : ∀ i, X i × Y i ≃ T i) (ht : b ≤ t) :
    E.heat T b t = run (AdmissibleGate.perm e) (E.heat X b t ⊠ E.heat Y b t) := by
  rw [E.pack_heat hx hy ht, E.run_heat (hx.pair hy) _ ht]

lemma dist_heat_sq {X : Safe w} {r : ℝ} (c : Cal B X r) (ht : b ≤ t) (ht' : b ≤ t') :
    dist (E.heat X b t) (E.heat X b t') ^ 2 =
      B.v / 2 * ((t - t') ^ 2 * r) := by
  rw [E.dist_heat c.neat ht ht', c.rate.rate]
  ring

/-- A relabeling that preserves the hotter key is free; here with
heterogeneous tails. -/
lemma heat_change {K Y Z : Safe w} (hk : K.Neat) (hy : Y.Neat)
    (e : ∀ i, K i × Y i ≃ K i × Z i)
    (he : ∀ i p, (e i p).1 = p.1)
    (hl : b ≤ l) (ht : l ≤ t) :
    run (AdmissibleGate.perm e) (E.heat K b t ⊠ E.heat Y b l) =
      E.heat K b t ⊠ E.heat Z b l := by
  choose f d split using fun i => byKey_tail (e i) (he i)
  have gate : (AdmissibleGate.perm e : K ◇ Y ⇝ K ◇ Z) =
      ((AdmissibleGate.perm (fun i => byKey (f i)) : K ◇ Y ⇝ K ◇ Y) ⨟
      (idG ⨷ AdmissibleGate.perm d) : K ◇ Y ⇝ K ◇ Z) := by
    hatch!
    intro i x
    exact DFunLike.congr_fun (split i) x
  rw [gate, run_seq, E.ctrl_heat hk hy _ hl ht,
    run_par, run_id, E.run_heat hy _ hl]

/-! ## Reading a cut -/

variable {X Y : Type} {p q : ℝ}

def Key (P : Cuts B.scale X) : Safe w :=
  post w fun i => (P i).K

def Tail (P : Cuts B.scale X) : Safe w :=
  post w fun i => (P i).C

variable [Alphabet X] [Alphabet Y] {P Q : Cuts B.scale X}

def out (P : Cuts B.scale X) (i : ι) : Key P i × Tail P i ≃ B.row X i :=
  (P i).chart.symm

lemma key_cal (r : Rate P p) : Cal B (Key P) p := by
  refine ⟨((B.neat_row X).equiv (Y := Key P ◇ Tail P) (fun i => (out P i).symm)).fst, ?_⟩
  refine (B.law.mul r).congr' ?_
  filter_upwards [B.large.eventually (eventually_gt_atTop (0:ℕ))] with i hi
  rw [Frame.dim, ← Nat.card_eq_fintype_card]
  change _ * (width (Key P i) / (B.length i : ℝ)) = _ * width (Key P i)
  rw [mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast hi.ne')]

lemma tail_cal (r : Rate P p) : Cal B (Tail P) (width X - p) :=
  (cal_row B X).tail (key_cal r) (fun i => (P i).chart)

def sample (P : Cuts B.scale X) (b l t : ℝ) : W (B.row X) :=
  run (AdmissibleGate.perm (X := Key P ◇ Tail P) (Y := B.row X) (out P)) (E.heat (Key P) b t ⊠ E.heat (Tail P) b l)

lemma sample_diag (r : Rate P p) (ht : b ≤ t) :
    sample E P b t t = E.heat (B.row X) b t :=
  (heat_merge E (key_cal r).neat (tail_cal r).neat (out P) ht).symm

/-- Compute through any alternate chart that preserves the key. -/
lemma sample_via (r : Rate P p) {Z : Safe w} (hz : Z.Neat)
    (e : ∀ i, Key P i × Z i ≃ B.row X i) (he : ∀ i a, (P i).key (e i a) = a.1)
    (hl : b ≤ l) (ht : l ≤ t) :
    sample E P b l t = run (AdmissibleGate.perm (X := Key P ◇ Z) (Y := B.row X) e)
      (E.heat (Key P) b t ⊠ E.heat Z b l) := by
  let g (i) := (e i).trans (out P i).symm
  rw [sample, ← heat_change E (key_cal r).neat hz (Z := Tail P) g he hl ht, ← run_seq]
  apply congrArg (fun gate => run gate _)
  hatch!
  intro i a
  exact (out P i).apply_symm_apply (e i a)

lemma sample_run (T : Sites w) (P : Cuts B.scale X) (e : ∀ i, B.row X i ≃ T.row Y i)
    (b l t : ℝ) :
    run (AdmissibleGate.perm (X := B.row X) (Y := T.row Y) e) (sample E P b l t) =
      sample (B := T) (X := Y) E (fun i => (P i).pre (e i).symm) b l t := by
  rw [sample, ← run_seq, AdmissibleGate.PermTrace.perm_seq, sample]
  rfl

lemma sample_prod {R : Cuts B.scale Y}
    (r : Rate P p) (s : Rate R q) (hl : b ≤ l) (ht : l ≤ t) :
    sample E (P.prod R) b l t = run (B.zip X Y) (sample E P b l t ⊠ sample E R b l t) := by
  -- The label types agree definitionally (posts need not).
  let k (i) : Key P i × Key R i ≃ Key (P.prod R) i := Equiv.refl _
  let c (i) : Tail P i × Tail R i ≃ Tail (P.prod R) i := Equiv.refl _
  unfold sample
  rw [heat_merge E (key_cal r).neat (key_cal s).neat (T := Key (P.prod R)) k (hl.trans ht),
    heat_merge E (tail_cal r).neat (tail_cal s).neat (T := Tail (P.prod R)) c hl]
  change _ = _
  state_circuit
  hatch!
  intros
  rfl

/-! ## Nested cuts -/

lemma dist_sample_exact (r : Rate P p) (s : Rate Q q)
    (h : ∀ i, Refines (P i).key (Q i).key)
    (hl : b ≤ l) (ht : l ≤ t) (hl' : b ≤ l') (ht' : l' ≤ t') :
    dist (sample E P b l t) (sample E Q b l' t') ^ 2 =
      B.v / 2 * ((t - t') ^ 2 * q + (t - l') ^ 2 * (p - q) + (l - l') ^ 2 * (width X - p)) := by
  choose D split alpha relates using fun i => (P i).split (Q i) (h i)
  let M := post w D
  have cm : Cal B M (p - q) := (key_cal r).tail (key_cal s) split
  -- Shared chart, three registers:
  -- Q-key / rest of P-key / rest of P.
  let e (i) : Key Q i × (M i × Tail P i) ≃ B.row X i :=
    (Equiv.prodAssoc ..).symm.trans (((split i).symm.prodCongr (Equiv.refl _)).trans (out P i))
  have he (i) (a) : (Q i).key (e i a) = a.1 := by
    rw [← relates i (e i a)]
    exact (congrArg (fun k => (split i k).1)
      ((P i).key_join ((split i).symm (a.1, a.2.1)) a.2.2)).trans
        (congrArg Prod.fst ((split i).apply_symm_apply (a.1, a.2.1)))

  let gate : Key Q ◇ (M ◇ Tail P) ⇝ B.row X := AdmissibleGate.perm e
  have fst : sample E P b l t = run gate
      (E.heat (Key Q) b t ⊠ (E.heat M b t ⊠ E.heat (Tail P) b l)) := by
    unfold gate
    rw [sample, heat_merge E (key_cal s).neat cm.neat
      (T := Key P) (fun i => (split i).symm) (hl.trans ht)]
    state_circuit
    hatch!
    intros
    rfl
  have snd : sample E Q b l' t' = run gate
      (E.heat (Key Q) b t' ⊠ (E.heat M b l' ⊠ E.heat (Tail P) b l')) := by
    rw [E.pack_heat cm.neat (tail_cal r).neat hl']
    exact sample_via E s (cm.neat.pair (tail_cal r).neat) e he hl' ht'
  rw [fst, snd, dist_run, sq_pack, sq_pack,
      dist_heat_sq E (key_cal s) (hl.trans ht) (hl'.trans ht'),
      dist_heat_sq E cm (hl.trans ht) hl', dist_heat_sq E (tail_cal r) hl hl']
  ring

lemma dist_sample (r : Rate P p) (s : Rate Q q) (h : Nested P Q)
    (hl : b ≤ l) (ht : l ≤ t) (hl' : b ≤ l') (ht' : l' ≤ t') :
    dist (sample E P b l t) (sample E Q b l' t') ^ 2 =
      B.v / 2 * ((t - t') ^ 2 * q + (t - l') ^ 2 * (p - q) + (l - l') ^ 2 * (width X - p)) := by
  obtain ⟨σ, refines, small⟩ := h
  let e (i) : B.row X i ≃ B.row X i := σ i
  let Q' : Cuts B.scale X := fun i => (Q i).pre (e i)
  have cheap (x : W (B.row X)) : run (AdmissibleGate.perm e) x = x := by
    refine E.perm_small e ?_ x
    refine small.congr fun i => ?_
    rw [prob_unif, Frame.dim, ← Nat.card_eq_fintype_card]
    rfl
  have cheap' (x : W (B.row X)) : run (AdmissibleGate.perm (fun i => (e i).symm)) x = x := by
    calc
      _ = run (invG (AdmissibleGate.perm e)) (run (AdmissibleGate.perm e) x) := by rw [cheap, AdmissibleGate.PermTrace.perm_invG]
      _ = x := run_inv ..
  have same : sample E Q b l' t' = sample E Q' b l' t' :=
    (cheap' _).symm.trans (sample_run E B Q _ ..)
  rw [same]
  exact dist_sample_exact E r s refines hl ht hl' ht'

lemma sample_eq (r : Rate P p) (s : Rate Q p) (h : Nested P Q)
    (hl : b ≤ l) (ht : l ≤ t) :
    sample E P b l t = sample E Q b l t := by
  simpa using dist_sample E r s h hl ht hl ht

variable {A C : Type} {f : X → A} {g : X → C}

lemma dist_code (u : Recipe P f) (v : Recipe Q g) (h : Refines f g)
    (hl : b ≤ l) (ht : l ≤ t) (hl' : b ≤ l') (ht' : l' ≤ t') :
    dist (sample E P b l t) (sample E Q b l' t') ^ 2 =
      B.v / 2 * ((t - t') ^ 2 * shannon g + (t - l') ^ 2 * (shannon f - shannon g) +
      (l - l') ^ 2 * (width X - shannon f)) := by
  obtain ⟨D, r, s, k⟩ := compatible u v h
  rw [← sample_eq E r u.rate s hl ht]
  exact dist_sample E r v.rate k hl ht hl' ht'

/-! ## Canonical reading -/

def book (B : Sites w) (f : X → A) : Cuts B.scale X :=
  (exists_code B.scale f).choose

lemma code_book (B : Sites w) (f : X → A) : Code (book B f) f :=
  (exists_code B.scale f).choose_spec

lemma canonical (u : Recipe P f) (hl : b ≤ l) (ht : l ≤ t) :
    sample E P b l t = sample E (book B f) b l t := by
  simpa using dist_code E u (code_book B f).recipe (.refl f) hl ht hl ht

end TemperatureCalibration

end OAI.NumberTheory.Transcendence.PeriodBounds
