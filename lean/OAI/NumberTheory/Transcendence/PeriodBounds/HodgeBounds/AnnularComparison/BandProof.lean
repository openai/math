module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Band
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.CenteredTemplates
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.ConeRobustnessProof
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.RowStatistics
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Geodesic

/-!
# RetainedCoordinates geometry

Solution. Packets (`song`): tensorial reading of two
nested statistics with amplitudes l,t. ShearRoutes of two
single-statistic readings.
Refinements at both amplitudes control the cost of discarding.
Independence gives exact orthogonality by rewriting via charts.

Credits *Arithmetic estimates* and *p-adic Schanuel*; uses D.Readout and adapts computations
from there and AnnularComparison.Light.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.RetainedCoordinates

open DigitWindows Real Equiv Bins OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped Alphabet unitInterval

variable {ι : Type} [Digit]

section Packets
variable {w : ValuedScale ι} {E : Safe w → Type*} [Wires E] [∀ X, MetricSpace (E X)]
  [IsometricGates E] [Nice E] (R : TemperatureCalibration E) (P : Sites w)
  {X Y U V : Type} [Alphabet X] [Alphabet Y] {t : ℝ}

def cold (X : Type) [Alphabet X] := R.heat (P.row X) 0 0

lemma run_cold (e : X ≃ Y) :
    run (P.embed e) (cold R P X) = cold R P Y :=
  R.run_heat (P.neat_row X) _ le_rfl

variable (X Y) in
lemma cold_pair :
    cold R P (X × Y) = run (P.zip X Y) (cold R P X ⊠ cold R P Y) := by
  rw [cold, cold, cold, R.pack_heat (P.neat_row _) (P.neat_row _) le_rfl]
  exact (R.run_heat ((P.neat_row _).pair (P.neat_row _)) _ le_rfl).symm

variable (ht : 0 ≤ t)
include ht

lemma read_left (f : X → U) :
    R.read P (f ∘ Prod.fst) 0 0 t =
      run (P.zip X Y) (R.read P f 0 0 t ⊠ cold R P Y) := by
  rw [cold, ← R.read_const _ _ () le_rfl ht, ← R.read_pair _ _ _ le_rfl ht]
  exact R.read_eq P (fun _ _ h => Prod.ext h rfl) (fun _ _ h => congrArg Prod.fst h)
    le_rfl ht

lemma read_right (f : Y → U) :
    R.read P (f ∘ Prod.snd) 0 0 t =
      run (P.zip X Y) (cold R P X ⊠ R.read P f 0 0 t) := by
  rw [cold, ← R.read_const _ _ () le_rfl ht, ← R.read_pair _ _ _ le_rfl ht]
  exact R.read_eq P (fun _ _ h => Prod.ext rfl h) (fun _ _ h => congrArg Prod.snd h)
    le_rfl ht

lemma read_fixed (f : X → U)
    (g : ∀ i, Perm (P.row X i)) (he : ∀ i x j, f (g i x j) = f (x j)) :
    run (AdmissibleGate.perm g) (R.read P f 0 0 t) = R.read P f 0 0 t :=
  R.invariant _ _ _ (fun _ _ _ h j => by rw [he, he, h j]) le_rfl ht

variable [∀ X, Space (E X)] (p : I)

/-- Packet of two nested readings. Addresses f and hi∘f. -/
def song (t : ℝ) (f : X → U) (hi : U → V) :=
  chord (R.read P (hi ∘ f) 0 0 t) (R.read P f 0 0 t) p

lemma song_left (f : X → U) (hi : U → V) :
    song R P p t (f ∘ Prod.fst) hi =
      run (P.zip X Y) (song R P p t f hi ⊠ cold R P Y) := by
  rw [song, song, ← Function.comp_assoc, read_left R P ht, read_left R P ht,
    ← run_chord, chord_pack, chord_same]

lemma song_right (f : Y → U) (hi : U → V) :
    song R P p t (f ∘ Prod.snd) hi =
      run (P.zip X Y) (cold R P X ⊠ song R P p t f hi) := by
  rw [song, song, ← Function.comp_assoc, read_right R P ht, read_right R P ht,
    ← run_chord, chord_pack, chord_same]

lemma song_fixed (f : X → U) (hi : U → V)
    (g : ∀ i, Perm (P.row X i)) (he : ∀ i x j, f (g i x j) = f (x j)) :
    run (AdmissibleGate.perm g) (song R P p t f hi) = song R P p t f hi := by
  rw [song, run_chord, read_fixed R P ht _ _ he,
    read_fixed R P ht (hi ∘ f) g (fun i x j => congrArg hi (he i x j))]

lemma run_song (e : X ≃ Y) (f : X → U) (hi : U → V) :
    run (P.embed e) (song R P p t f hi) = song R P p t (f ∘ e.symm) hi := by
  rw [song, song, run_chord, R.run_read _ _ _ le_rfl ht, R.run_read _ _ _ le_rfl ht]
  rfl

lemma song_id (hi : X → V) :
    song R P p t id hi = R.read P hi 0 (p*t) t := by
  have a := unitInterval.nonneg p
  have b := unitInterval.one_minus_nonneg p
  have c := mul_nonneg a ht
  have d := mul_le_of_le_one_left ht p.2.2
  have z : (0 : ℝ) ≤ 0 := le_rfl
  have r := Refines.refl hi
  rw [song, Function.comp_id, R.read_id _ _ le_rfl ht]
  symm
  apply eq_chord
  · apply le_of_sq_le_sq _ (mul_nonneg a dist_nonneg)
    rw [R.dist_read_read_sq _ r c d z ht, mul_pow, R.dist_read_ghz_sq _ hi z ht ht]
    apply le_of_eq; ring
  · apply le_of_sq_le_sq _ (mul_nonneg b dist_nonneg)
    rw [R.dist_read_ghz_sq _ hi c d ht, mul_pow, R.dist_read_ghz_sq _ hi z ht ht]
    apply le_of_eq; ring

lemma song_equiv (e : X ≃ Y) (hi : Y → V) :
    song R P p t e hi = R.read P (hi ∘ e) 0 (p*t) t := by
  have c := mul_nonneg (unitInterval.nonneg p) ht
  have d := mul_le_of_le_one_left ht p.2.2
  change song R P p t (id ∘ e.symm.symm) hi = _
  rw [← run_song R P ht, song_id R P ht, R.run_read _ _ _ c d]
  rfl

lemma song_chart [Alphabet U] (d : X ≃ Y × U) (hi : U → V) :
    song R P p t (Prod.snd ∘ d) hi =
      run (P.embed d.symm) (run (P.zip Y U) (cold R P Y ⊠ song R P p t id hi)) := by
  rw [← song_right R P ht, run_song R P ht]
  rfl

/-- Pair independence. -/
lemma song_orthogonal [Alphabet U] (f g : X → U) (hi : U → V)
    (hf : Fair (fun x => (f x, g x))) (r : I) :
    dist (chord (cold R P X) (song R P p t f hi) r)
      (chord (cold R P X) (song R P p t g hi) r) ^ 2 =
    r ^ 2 * (dist (cold R P X) (song R P p t f hi) ^ 2 +
      dist (cold R P X) (song R P p t g hi) ^ 2) := by
  obtain ⟨A,e,i,h⟩ := hf.split
  let d : X ≃ U × U × A := e.trans (prodAssoc ..)
  have ha : f ∘ d.symm = id ∘ Prod.fst := by
    ext y
    obtain ⟨x,rfl⟩ := d.surjective y
    rw [Function.comp_apply, symm_apply_apply]
    exact congrArg Prod.fst (h x).symm
  have hb : g ∘ d.symm = Prod.fst ∘ Prod.snd := by
    ext y
    obtain ⟨x,rfl⟩ := d.surjective y
    rw [Function.comp_apply, symm_apply_apply]
    exact congrArg Prod.snd (h x).symm
  simp only [← dist_run (P.embed d), run_chord, run_cold, run_song R P ht, ha, hb]
  rw [song_left R P ht, song_right R P ht, cold_pair R P U (U × A)]
  simp only [← run_chord, chord_pack, chord_same, dist_run, dist_pack_right, dist_pack_left]
  rw [sq_pack, dist_chord_left, dist_comm _ (chord ..), dist_chord_left]
  ring
lemma song_independent [Alphabet U] (f : Y → U) (hi : U → V)
    (s : Perm (X × Y))
    (hf : Fair (fun z => (f z.2, f (s.symm z).2))) (r : I) :
    let o := cold R P (X × Y)
    let z := song R P p t (f ∘ Prod.snd) hi (X := X × Y)
    dist (chord o z r) (chord o (run (P.embed s) z) r) ^ 2 =
    r ^ 2 * (2 * dist (cold R P Y) (song R P p t f hi) ^ 2) := by
  dsimp only
  have h := (isometry_run (P.embed s.symm)).dist_eq
    (cold R P (X × Y)) (song R P p t ((f ∘ Prod.snd) ∘ s.symm) hi)
  rw [run_cold, run_song R P ht, symm_symm, Function.comp_assoc (f ∘ Prod.snd),
    symm_comp_self, Function.comp_id] at h
  rw [run_song R P ht, song_orthogonal R P ht _ _ _ _ (by exact hf), ← h, ← two_mul,
    song_right R P ht, cold_pair R P X Y, dist_run, dist_pack_left]

lemma song_loss (K : Region) {ιw : Type} [Fintype ιw]
    (e : Y ≃ Columns ιw K) (c : ℤ) (h : ℕ) :
    dist (song R P p t e (high K c))
       (song R P p t (keep K h ∘ e) (high (rest K h) c)) ≤
      √(P.v / 2) * t * √(toll (Nat.card ιw) h) := by
  let b := √(P.v / 2) * t * √(toll (Nat.card ιw) h)
  have readLoss {A B : Type} [Alphabet A] [Alphabet B]
      {f : Y → A} {g : Y → B} (r : Refines f g) (hf : Fair f) (hg : Fair g)
      (hw : width A - width B ≤ toll (Nat.card ιw) h) :
      dist (R.read P f 0 0 t) (R.read P g 0 0 t) ≤ b := by
    apply le_of_sq_le_sq _ (by unfold b; positivity)
    have := P.v_nonneg
    unfold b
    rw [R.dist_read_of_refines _ r le_rfl ht, hf.shannon, hg.shannon, mul_pow,
      mul_pow, sq_sqrt (by positivity), sq_sqrt (toll_nonneg ..), sub_zero, ← mul_assoc]
    gcongr
  unfold song
  refine (dist_chord_le ..).trans ?_
  refine le_trans ?_ (show (1 - p) * b + p * b ≤ b by exact le_of_eq (by ring))
  have he := fair_equiv e
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (unitInterval.one_minus_nonneg p))
    (mul_le_mul_of_nonneg_left ?_ (unitInterval.nonneg p))
  · refine readLoss ?_ ((fair_high ..).comp he) ((fair_keepHigh ..).comp he) (toll_high ..)
    intro x y hxy
    exact refines K h c hxy
  · exact readLoss (fun _ _ => congrArg _) he ((fair_keep ..).comp he) (toll_keep ..)

end Packets

omit [Digit] in
lemma of_split {W : Type*} [MetricSpace W] [Space W] (o x y : W) (a : ℝ)
    (h : ∀ r : I, dist (chord o x r) (chord o y r) ^ 2 = r ^ 2 * (2 * a ^ 2)) :
    Split o x y a := by
  have := time_neBot
  refine ⟨h, tendsto_nhds_unique ((limit_tangent o x y).pow 2)
    (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < (r : ℝ) := hr
  rw [div_pow, h]
  field_simp

section

variable [OperatorBounds] [NegligiblePermutation] (C : PriceSystem ι) (P : Sites C.mood)
  [Fact (FlagTests.FlagTemplateLaws C)] (ha : C.fire.Allows Digit.val)
  {Y U V : Type} [Alphabet Y] [Alphabet U] [Alphabet V]

local notation "R" => Hall.skein C ha

lemma origin (Y : Type) [Alphabet Y] :
    hallO C (P.row Y) = (cold R P Y).val :=
  (C.jarLeague.ghz_zero _).symm

lemma gridStep_eq (e : Y ≃ U × V) {l t : ℝ} (hl : 0 ≤ l) (ht : l ≤ t) :
    gridStep C P e l t = ((R).read P (Prod.snd ∘ e) 0 l t).val := by
  change _ = ((R).read P (Prod.snd ∘ e.symm.symm) 0 l t).val
  rw [← (R).run_read _ _ _ hl ht, (R).read_snd _ _ _ hl ht]
  rfl

variable (K : Region) {ιw : Type} [Fintype ιw] (e : Y ≃ Columns ιw K)
  (c : ℤ) (h : ℕ) {t : ℝ} (ht : 0 ≤ t) (p : I)
include ht

local notation "neo" => Columns ιw (rest K h)
local notation "hi" => high (rest K h) c

lemma full_eq :
    full C P K e c (p*t) t = (song R P p t e (high K c)).val := by
  rw [song_equiv _ _ ht]
  exact gridStep_eq C P ha _ (mul_nonneg (unitInterval.nonneg p) ht)
    (mul_le_of_le_one_left ht p.2.2)

lemma centerStep_eq :
    centerStep C P K ιw c h (p*t) t = (song R P p t id hi).val := by
  rw [song_id _ _ ht]
  exact gridStep_eq C P ha _ (mul_nonneg (unitInterval.nonneg p) ht)
    (mul_le_of_le_one_left ht p.2.2)

lemma factor_eq (d : Y ≃ U × neo) :
    factor C P d (hallO _ _) (centerStep C P K ιw c h (p*t) t) =
      (song R P p t (Prod.snd ∘ d) hi).val := by
  rw [song_chart _ _ ht, origin _ _ ha, centerStep_eq _ _ ha _ _ _ ht]
  rfl

lemma strip_eq :
    strip C P K e c h (p*t) t = (song R P p t (keep K h ∘ e) hi).val :=
  factor_eq C P ha K c h ht p _

lemma raised_eq (X : Type) [Alphabet X] :
    raised C P K X e c h (p*t) t =
      (song R P p t ((keep K h ∘ e) ∘ Prod.snd) hi).val := by
  rw [raised, song_right _ _ ht, origin _ _ ha, strip_eq _ _ ha _ _ _ _ ht]
  rfl

include ha in
lemma heating : Heating C P K e c h (p*t) t where
  loss := by
    rw [full_eq _ _ ha _ _ _ ht, strip_eq _ _ ha _ _ _ _ ht, CoreState.dist_val]
    exact song_loss _ _ ht ..
  chart X _ s A _ d hd := by
    rw [raised_eq _ _ ha _ _ _ _ ht, ← CoreState.val_run, run_song _ _ ht,
      factor_eq _ _ ha _ _ _ ht]
    rw [show Prod.snd ∘ d = ((keep K h ∘ e) ∘ Prod.snd) ∘ s.symm by exact funext hd]
  fixed X _ s g hg := by
    rw [raised_eq _ _ ha _ _ _ _ ht, ← CoreState.val_run, run_song _ _ ht,
      ← CoreState.val_run, song_fixed _ _ ht _ _ _ _ (by exact hg)]
  exact_split X _ s hs := by
    dsimp only
    rw [raised_eq _ _ ha _ _ _ _ ht, strip_eq _ _ ha _ _ _ _ ht]
    refine of_split _ _ _ _ fun r => ?_
    rw [origin _ _ ha, origin _ _ ha, ← CoreState.val_run, ← CoreState.val_chord,
      ← CoreState.val_chord, CoreState.dist_val, CoreState.dist_val]
    exact song_independent _ _ ht _ _ _ _ hs.bwd r

end

omit [Digit] in
public theorem Heats.of_prerequisites [OperatorBounds] [NegligiblePermutation] : Heats where
  heating C P _ ha hc K _ _ _ _ e c h l t hl ht := by
    have : Fact (FlagTests.FlagTemplateLaws C) := ⟨hc⟩
    have h0 := hl.trans ht
    obtain ⟨p, hp⟩ : ∃ p : I, p * t = l := by
      rcases h0.eq_or_lt with h|h
      · exact ⟨0, by simp [← hl.antisymm (ht.trans_eq h.symm)]⟩
      · exact ⟨⟨l/t, div_nonneg hl h.le, (div_le_one h).mpr ht⟩, div_mul_cancel₀ _ h.ne'⟩
    rw [← hp]
    exact RetainedCoordinates.heating _ _ ha _ _ _ _ h0 p

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.RetainedCoordinates
