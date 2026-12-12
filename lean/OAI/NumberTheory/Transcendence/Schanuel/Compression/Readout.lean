module

public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Readout
import OAI.NumberTheory.Transcendence.Schanuel.Compression.BlockCode
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Permutation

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

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel
namespace Compression
namespace Heat

open Filter Topology Presentation Circuit
open scoped Alphabet

variable {ι : Type} {w : ThermalScale ι}

def post (w : ThermalScale ι) (Y : ι → Type) [∀ i, Alphabet (Y i)] : ThermalReg w :=
  letI : ∀ i, Fintype (Y i) := fun _ => Fintype.ofFinite _
  letI : ∀ i, DecidableEq (Y i) := fun _ => Classical.typeDecidableEq _
  ThermalReg.mkOf w Y

lemma dyadic (w : ThermalScale ι) (Y : ι → Type) [∀ i, Alphabet (Y i)] :
    (post w Y).Dyadic := by
  intro i
  rw [← Nat.card_eq_fintype_card]
  exact Alphabet.card (X := Y i)

variable (B : Pattern w)

def scale : Scale ι where
  base := w.U
  length i := 2 ^ B.bits i
  large := (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).comp B.tendsto_bits

structure Calibration (X : ThermalReg w) (r : ℝ) : Prop where
  dyadic : X.Dyadic
  rate : X.HasRate (2 / (B.k ^ 2 * Real.log B.k) * r)

lemma cal_block (X : Type) [Alphabet X] : Calibration B (B.block X) (width X) :=
  ⟨B.dyadic_block _, B.hasRate_block _⟩

variable {B}

lemma Calibration.warm {X : ThermalReg w} {r : ℝ} (h : Calibration B X r) : X.Warm := h.rate.warm h.dyadic

lemma Calibration.tail {T K : ThermalReg w} {r k : ℝ} (t : Calibration B T r) (s : Calibration B K k)
    {Y : ι → Type} [∀ i, Alphabet (Y i)] (e : ∀ i, T i ≃ K i × Y i) :
    Calibration B (post w Y) (r - k) := by
  refine ⟨Heat.dyadic w Y, ?_⟩
  have h := t.rate.equiv (Y := K ◇ post w Y) e
  rw [mul_sub]
  refine (Tendsto.sub h s.rate).congr fun i => ?_
  rw [show (K ◇ post w Y).dim i = _ from Frame.dim_prod K.toFrame (post w Y).toFrame i,
    Real.log_mul (K.dim_pos i).ne' ((post w Y).dim_pos i).ne']
  ring

variable (E : ThermalSystem w)

def heat (B : Pattern w) (X : ThermalReg w) (b t : ℝ) : E X :=
  E.ghz X (B.k * b) (B.k * t)

variable {b l t l' t' : ℝ}

lemma heat_merge (B : Pattern w) {T X Y : ThermalReg w} (hx : X.Warm) (hy : Y.Warm)
    (e : ∀ i, X i × Y i ≃ T i) (ht : b ≤ t) :
    heat E B T b t = run (MatrixIso.perm e) (heat E B X b t ⊠ heat E B Y b t) := by
  unfold heat
  rw [E.pack_ghz hx hy (B.kmul ht), E.run_ghz _ (hx.pair hy) (B.kmul ht)]

lemma dist_heat_sq {X : ThermalReg w} {r : ℝ} (c : Calibration B X r) (ht : b ≤ t) (ht' : b ≤ t') :
    dist (heat E B X b t) (heat E B X b t') ^ 2 * Real.log B.k =
      (t - t') ^ 2 * r := by
  unfold heat
  rw [E.dist_ghz_sq c.warm (B.kmul ht) (B.kmul ht'), c.rate.rate]
  have := B.pos
  have := B.log_pos
  field_simp
  ring

/-- A relabeling that preserves the hotter key is free; here with
heterogeneous tails. -/
lemma heat_change (B : Pattern w) {K Y Z : ThermalReg w} (hk : K.Warm) (hy : Y.Warm)
    (e : ∀ i, K i × Y i ≃ K i × Z i)
    (he : ∀ i p, (e i p).1 = p.1)
    (hl : b ≤ l) (ht : l ≤ t) :
    run (MatrixIso.perm e) (heat E B K b t ⊠ heat E B Y b l) =
      heat E B K b t ⊠ heat E B Z b l := by
  choose f d split using fun i => byKey_tail (e i) (he i)
  have gate : (MatrixIso.perm e : K ◇ Y ⇝ K ◇ Z) =
      ((MatrixIso.perm (fun i => byKey (f i)) : K ◇ Y ⇝ K ◇ Y) ⨟
      (idG ⨷ MatrixIso.perm d) : K ◇ Y ⇝ K ◇ Z) := by
    door!
    intro i x
    exact DFunLike.congr_fun (split i) x
  unfold heat
  rw [gate, run_seq, E.ghz_ctrl _ (fun _ _ => rfl) hk hy le_rfl (B.kmul hl) (B.kmul ht),
    run_par, run_id, E.run_ghz _ hy (B.kmul hl)]

/-! ## Reading a cut -/

variable {X Y : Type} {p q : ℝ}

def Key (P : Cuts (scale B) X) : ThermalReg w :=
  post w fun i => (P i).K

def Tail (P : Cuts (scale B) X) : ThermalReg w :=
  post w fun i => (P i).C

variable [Alphabet X] [Alphabet Y] {P Q : Cuts (scale B) X}

def out (P : Cuts (scale B) X) (i : ι) : Key P i × Tail P i ≃ B.block X i :=
  (P i).chart.symm

omit [Alphabet X] in
lemma key_cal (r : Rate P p) : Calibration B (Key P) p := by
  refine ⟨dyadic w _, ?_⟩
  refine (B.law.mul r).congr fun i => ?_
  rw [Frame.dim, ← Nat.card_eq_fintype_card]
  change _ * (width (Key P i) / (↑(2 ^ B.bits i : ℕ) : ℝ)) = _ * width (Key P i)
  rw [Nat.cast_pow, Nat.cast_ofNat, mul_assoc, mul_div_cancel₀ _ (by positivity)]

lemma tail_cal (r : Rate P p) : Calibration B (Tail P) (width X - p) :=
  (cal_block B X).tail (key_cal r) (fun i => (P i).chart)

def sample (P : Cuts (scale B) X) (b l t : ℝ) : E (B.block X) :=
  run (MatrixIso.perm (out P)) (heat E B (Key P) b t ⊠ heat E B (Tail P) b l)

lemma sample_diag (r : Rate P p) (ht : b ≤ t) :
    sample E P b t t = B.ghz E X b t :=
  (heat_merge E B (key_cal r).warm (tail_cal r).warm (out P) ht).symm

/-- Compute through any alternate chart that preserves the key. -/
lemma sample_via (r : Rate P p) {Z : ThermalReg w} (hz : Z.Warm)
    (e : ∀ i, Key P i × Z i ≃ B.block X i) (he : ∀ i a, (P i).key (e i a) = a.1)
    (hl : b ≤ l) (ht : l ≤ t) :
    sample E P b l t = run (MatrixIso.perm e) (heat E B (Key P) b t ⊠ heat E B Z b l) := by
  let g (i) := (e i).trans (out P i).symm
  rw [sample, ← heat_change E B (key_cal r).warm hz (Z := Tail P) g he hl ht, ← run_seq]
  apply congrArg (fun gate => run gate _)
  door!
  intro i a
  exact (out P i).apply_symm_apply (e i a)

lemma sample_run (P : Cuts (scale B) X) (e : ∀ i, B.block X i ≃ B.block Y i)
    (b l t : ℝ) :
    run (MatrixIso.perm e) (sample E P b l t) =
      sample E (fun i => (P i).pre (e i).symm) b l t := by
  rw [sample, ← run_seq, MatrixIso.perm_seq, sample]
  rfl

lemma sample_prod {R : Cuts (scale B) Y}
    (r : Rate P p) (s : Rate R q) (hl : b ≤ l) (ht : l ≤ t) :
    sample E (P.prod R) b l t = run (B.zip X Y) (sample E P b l t ⊠ sample E R b l t) := by
  -- The label types agree definitionally (posts need not).
  let k (i) : Key P i × Key R i ≃ Key (P.prod R) i := Equiv.refl _
  let c (i) : Tail P i × Tail R i ≃ Tail (P.prod R) i := Equiv.refl _
  unfold sample
  rw [heat_merge E B (key_cal r).warm (key_cal s).warm (T := Key (P.prod R)) k (hl.trans ht),
    heat_merge E B (tail_cal r).warm (tail_cal s).warm (T := Tail (P.prod R)) c hl]
  change _ = _
  state_circuit
  door!
  intros
  rfl

/-! ## Nested cuts -/

lemma dist_sample_exact (r : Rate P p) (s : Rate Q q)
    (h : ∀ i, Refines (P i).key (Q i).key)
    (hl : b ≤ l) (ht : l ≤ t) (hl' : b ≤ l') (ht' : l' ≤ t') :
    dist (sample E P b l t) (sample E Q b l' t') ^ 2 * Real.log B.k =
      (t - t') ^ 2 * q + (t - l') ^ 2 * (p - q) + (l - l') ^ 2 * (width X - p) := by
  choose D split alpha relates using fun i => (P i).split (Q i) (h i)
  let M := post w D
  have cm : Calibration B M (p - q) := (key_cal r).tail (key_cal s) split
  -- Shared chart, three registers:
  -- Q-key / rest of P-key / rest of P.
  let e (i) : Key Q i × (M i × Tail P i) ≃ B.block X i :=
    (Equiv.prodAssoc ..).symm.trans (((split i).symm.prodCongr (Equiv.refl _)).trans (out P i))
  have he (i) (a) : (Q i).key (e i a) = a.1 := by
    rw [← relates i (e i a)]
    exact congrArg Prod.fst ((congrArg (split i)
      ((P i).key_join ((split i).symm (a.1, a.2.1)) a.2.2)).trans
        ((split i).apply_symm_apply _))

  let gate : Key Q ◇ (M ◇ Tail P) ⇝ B.block X := MatrixIso.perm e
  have fst : sample E P b l t = run gate
      (heat E B (Key Q) b t ⊠ (heat E B M b t ⊠ heat E B (Tail P) b l)) := by
    unfold gate
    rw [sample, heat_merge E B (key_cal s).warm cm.warm
      (T := Key P) (fun i => (split i).symm) (hl.trans ht)]
    state_circuit
    door!
    intros
    rfl
  have snd : sample E Q b l' t' = run gate
      (heat E B (Key Q) b t' ⊠ (heat E B M b l' ⊠ heat E B (Tail P) b l')) := by
    unfold heat
    rw [E.pack_ghz cm.warm (tail_cal r).warm (B.kmul hl')]
    exact sample_via E s (cm.warm.pair (tail_cal r).warm) e he hl' ht'
  rw [fst, snd, dist_run, sq_pack, sq_pack, add_mul, add_mul,
      dist_heat_sq E (key_cal s) (hl.trans ht) (hl'.trans ht'),
      dist_heat_sq E cm (hl.trans ht) hl', dist_heat_sq E (tail_cal r) hl hl', add_assoc]

lemma dist_sample (r : Rate P p) (s : Rate Q q) (h : Nested P Q)
    (hl : b ≤ l) (ht : l ≤ t) (hl' : b ≤ l') (ht' : l' ≤ t') :
    dist (sample E P b l t) (sample E Q b l' t') ^ 2 * Real.log B.k =
      (t - t') ^ 2 * q + (t - l') ^ 2 * (p - q) + (l - l') ^ 2 * (width X - p) := by
  obtain ⟨σ, refines, small⟩ := h
  let e (i) : B.block X i ≃ B.block X i := σ i
  let Q' : Cuts (scale B) X := fun i => (Q i).pre (e i)
  have cheap (x : E (B.block X)) : run (MatrixIso.perm e) x = x := by
    refine E.perm_small e ?_ x
    refine small.congr fun i => ?_
    rw [prob_unif, Frame.dim, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    rfl
  have cheap' (x : E (B.block X)) : run (MatrixIso.perm (fun i => (e i).symm)) x = x := by
    calc
      _ = run (invG (MatrixIso.perm e)) (run (MatrixIso.perm e) x) := by rw [cheap, MatrixIso.perm_invG]
      _ = x := run_inv ..
  have same : sample E Q b l' t' = sample E Q' b l' t' :=
    (cheap' _).symm.trans (sample_run E Q _ ..)
  rw [same]
  exact dist_sample_exact E r s refines hl ht hl' ht'

lemma sample_eq (r : Rate P p) (s : Rate Q p) (h : Nested P Q)
    (hl : b ≤ l) (ht : l ≤ t) :
    sample E P b l t = sample E Q b l t := by
  simpa [B.log_pos.ne'] using dist_sample E r s h hl ht hl ht

variable {A C : Type} {f : X → A} {g : X → C}

lemma dist_code (u : Code P f) (v : Code Q g) (h : Refines f g)
    (hl : b ≤ l) (ht : l ≤ t) (hl' : b ≤ l') (ht' : l' ≤ t') :
    dist (sample E P b l t) (sample E Q b l' t') ^ 2 * Real.log B.k =
      (t - t') ^ 2 * shannon g + (t - l') ^ 2 * (shannon f - shannon g) +
      (l - l') ^ 2 * (width X - shannon f) := by
  obtain ⟨D, r, s, k⟩ := compatible u v h
  rw [← sample_eq E r u.rate s hl ht]
  exact dist_sample E r v.rate k hl ht hl' ht'

/-! ## Canonical reading -/

def book (B : Pattern w) (f : X → A) : Cuts (scale B) X :=
  (exists_code (scale B) f).choose

lemma code_book (B : Pattern w) (f : X → A) : Code (book B f) f :=
  (exists_code (scale B) f).choose_spec

lemma canonical (u : Code P f) (hl : b ≤ l) (ht : l ≤ t) :
    sample E P b l t = sample E (book B f) b l t := by
  simpa [B.log_pos.ne'] using dist_code E u (code_book B f) (.refl f) hl ht hl ht

def readout (B : Pattern w) : Readout E B where
  read f := sample E (book B f)
  dist_read_read_sq h := dist_code E (code_book B _) (code_book B _) h
  read_diag f := sample_diag E (code_book B f).rate
  read_pair f g := fun hl ht =>
    (canonical E ((code_book B f).prod (code_book B g)) hl ht).symm.trans
      (sample_prod E (code_book B f).rate (code_book B g).rate hl ht)
  run_read e f := fun hl ht =>
    (sample_run E (book B f) (B.embedEquiv e) ..).trans
      (canonical E ((code_book B f).pre e.symm) hl ht)
  invariant f e he := fun hl ht =>
    (sample_run E (book B f) e ..).trans
      (canonical E ((code_book B f).renamed e (fun i x y h =>
        funext (he i x y (congrFun h)))) hl ht)

end Heat
end Compression

public theorem ReadoutLaw.of_estimates : ReadoutLaw :=
  fun E B => ⟨Compression.Heat.readout E B⟩

end OAI.NumberTheory.Transcendence.Schanuel
