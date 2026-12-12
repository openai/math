module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.GapTest
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.CyclicLifts
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Nesting
public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.SimpleTests
import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Dyadic.Test
import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.PositiveFormulas
import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Dyadic.MarkEstimates

/-!
# The colors cannot match

Set the parameters and interval to get a contradiction, drawing
on the tools in Glow. We actually only need the scores to supply
effective flags (and weight/flag bounds). Roof uses the endpoint
horizon bound only, no standard profile. See Probe docstring and
Seeds for strategy and credits.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.InsertionMatch

attribute [local instance] binary

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags LimitStates DigitWindows FlagInterpolation SchwarzBounds Filter Matrix
open scoped Alphabet

variable {S : Scale ℕ} {k : LogScale S.U} {I : Type} [Fintype I] [DecidableEq I]
variable {N p D e c T : ℕ} {r : ℕ → ℕ}

/-! ## Variant

The extra gap task is a variant of `ArithmeticOrbits.DyadicGapBound`:
it suffices to be able to ask pp questions acting
diagonally, for strictly increasing scales (ramps),
at sufficiently low color count relative to the scale
(low as specified by a chosen fixed positive exponent).
Even with one free ultrafilter on ℕ per ramp, provided
this is available for every subsequence from some
point on. And we don't need the profile clause of
`ArithmeticOrbits.Draw`.
-/

@[expose] public section

-- Adapted from ArithmeticOrbits.DyadicGapBound (including Draw and Paints).

-- Weakening of Draw.
structure Shade (N : ℕ)
    (G : ℕ → Subgroup (GL I ℤ_[2])) (x : ∀ n, ArithmeticOrbits.Ink (G n)) (want : ∀ n, G n)
    (s : Score S I) : Prop where
  wt : InScale N s.wt
  fits : Fits N s.F
  pure : s.G = s.F
  effective : s.F 0 = ⊤
  ink : ∀ᶠ n in S.U, (x n).has (want n) (s.g n)

-- Variant of Paints.
structure Dip [Arena.Facts] (p : ℕ)
    (G : ℕ → Subgroup (GL I ℤ_[2])) (floor : ℕ → ℝ) (N : ℕ)
    (test : (ℕ → ℝ) → Ultrafilter ℕ → Prop) : Prop where
  draw (S : Scale ℕ) (k : LogScale S.U) (scale : ArithmeticScale S k)
    (valid : test k.height S.U) (two : ∀ n, 2 ≤ k.height n)
    (high : ∀ n, floor n ≤ k.height n)
    (x : ∀ n, ArithmeticOrbits.Ink (G n)) (target : ∀ n, G n)
    (few : ∀ n, ((x n).count : ℝ) ^ p ≤ k.height n)
    (q : Table S (fun _ : Unit => I) → ℝ) (pan : PanelSet Unit)
    (fin : pan.Finite) (hq : DoubleMeasurement pan q) :
    ∃ (t t' : Tint S k N) (s s' : Score S I),
      Shade N G x (fun _ => 1) s ∧ Shade N G x target s' ∧
      q (t.table (fun _ => s)) = q (t'.table (fun _ => s'))

-- Suitable for strict sequences.
def Ladder [Arena.Facts] (p : ℕ)
    (G : ℕ → Subgroup (GL I ℤ_[2])) (floor : ℕ → ℝ) (N : ℕ) : Prop :=
  ∃ u : (ℕ → ℝ) → Ultrafilter ℕ, (∀ t, (u t : Filter ℕ) ≤ atTop) ∧
  ∃ P : ℕ → Prop, (∀ᶠ n in atTop, P n) ∧
    ∀ j : ℕ → ℕ, StrictMono j → (∀ n, P (j n)) →
      Dip p (G ∘ j) (floor ∘ j) N (fun h v => StrictMono h ∧ v = u h)

-- Variant of DyadicGapBound.
structure ThinDyadicGapBound : Prop where
  comb [Arena.Facts] {I : Type} [DecidableEq I] [Fintype I]
    (G : ℕ → Subgroup (GL I ℤ_[2])) (k : ℕ → ℝ) (hk : Tendsto k atTop atTop)
    (floor : ℕ → ℝ) (grow : Tendsto floor atTop atTop) (quiet : Quiet atTop k floor)
    (p N : ℕ) (paint : Ladder p G floor N) :
    Comb atTop k (fun n => table (onField (G n)))

end

structure Meter (S : Scale ℕ) (k : LogScale S.U) (r : ℕ → ℕ) (N D e c T : ℕ) : Prop where
  trace : S.Trace k
  speed : 0 < D
  height : ∀ n, k.height n = 2 ^ (2*D*r n)
  chill : FlagInterpolation.horizon N N ≤ e / (2 * (D : ℝ))
  cost : c = (e+1) + N*D
  budget : c ≤ T

def left (e : ℕ) : ℤ := -((e:ℤ)+1)
def pos (r : ℕ → ℕ) (b : ℤ) (n : ℕ) : ℤ := b * r n
def race (D : ℕ) (b : ℤ) : ℝ := b / (2 * (D:ℝ))

def band (r : ℕ → ℕ) (e T : ℕ) (n : ℕ) : Region :=
  ⟨pos r (left e) n, pos r (left e + (T+1)) n,
    mul_le_mul_of_nonneg_right (by omega) (by positivity)⟩

lemma len_band (n) : (band r e T n).len = T*r n + r n := by
  simp [Region.len, band, pos, add_mul]
  rw [← Int.natCast_mul, ← Int.natCast_add, Int.toNat_natCast]

lemma rlen (n) : (band r e 0 n).len = r n := by simp [len_band]

namespace Meter

variable (m : Meter S k r N D e c T)
include m

lemma exact_rate (b : ℤ) (n) :
    race D b = S.weight n * ((pos r b n : ℝ) * Real.log Digit.val) := by
  rw [← one_mul (race D b), ← m.trace.weight_log n, m.height, Real.log_pow]
  have posD : (0:ℝ) < D := by exact_mod_cast m.speed
  rw [pos, race, show Digit.val = 2 from rfl]
  push_cast
  field_simp

lemma rate (b : ℤ) : S.AtDigit (pos r b) (race D b) :=
  tendsto_const_nhds.congr (m.exact_rate b)

lemma gated (U : ℕ) : Gated S (band r e U) := by
  refine ⟨max |race D (left e)| |race D (left e + (U+1))|, fun n => ?_⟩
  simp only [band, ← m.exact_rate]
  exact ⟨le_max_left ..,le_max_right ..⟩

lemma box (U : ℕ) :
    S.Box (band r e U) (race D (left e)) (race D (left e + (U+1))) :=
  ⟨m.rate _, m.rate _⟩

lemma room : 0 < S.span (Key Unit (band r e 0)) := by
  have eq : S.span (Key Unit (band r e 0)) = _ := (m.box 0).span_all (Unit × Bool)
  rw [eq]
  have := m.speed
  refine mul_pos (by exact_mod_cast Nat.card_pos)
    (sub_pos.mpr ((div_lt_div_iff_of_pos_right (by positivity)).mpr ?_))
  exact_mod_cast (by omega : left e < _)

def cut (r : ℕ → ℕ) (e d : ℕ) := pos r (left e + d)

lemma cut_c : S.AtDigit (cut r e c) ((N:ℝ) / 2) := by
  have h : race D (left e + c) = (N:ℝ) / 2 := by
    have := m.speed
    rw [m.cost, race, left]
    push_cast
    field_simp
    ring
  rw [← h]
  exact m.rate _

omit m in
lemma cut_len (d : ℕ) (hd : d ≤ T) (n) :
    ((band r e T n).low (cut r e d n)).len = d * r n := by
  have hi : cut r e d n ≤ (band r e T n).hi :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have lo : (band r e T n).lo ≤ cut r e d n :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  rw [Region.len, Region.low_lo, Region.low_hi, min_eq_right hi, max_eq_right lo]
  simp [band, cut, pos, add_mul]
  rw [← Int.natCast_mul, Int.toNat_natCast]

omit m in
lemma tail_len (n) : ((band r e T n).high (cut r e T n)).len = r n := by
  have := ((band r e T n).cut (cut r e T n)).1
  rw [len_band, cut_len T le_rfl] at this
  exact Nat.add_left_cancel this.symm

variable [S.Brief (band r e T)] [S.Brief (band r e 0)]

omit [DecidableEq I] in
lemma torch [Arena.Facts] [CyclicCoordinates.Claims] (t : Tint S k N) {X : Pack S.U I}
    (hx : X.Valid N) (hw : InScale N X.wt) (he : ∀ j, X.flag j 0 = ⊤) :
    Torch (band r e 0) r c T t.C (t.obj (band r e T) X) := by
  let cpos (d : ℕ) (n : ℕ) {V : Type} (_ : V × Bool) := cut r e d n
  refine ⟨t.stripe _ m.trace (fun n => cpos T n), t.stripe_hot _ _ _ _ ?_, ?_⟩
  · exact .of_forall fun n _ => by rw [rlen]; exact (tail_len n).ge
  intro f hf
  refine (t.stripe_map _ m.trace (fun n => cpos c n) _ f ?_).mono_left ?_
  · refine .of_forall fun n j i b => ?_
    simp only [cpos, cut_len _ m.budget, cut_len _ le_rfl]
    rw [mul_comm]
    exact hf ..
  · rw [t.stripe_eq _ _ (fun _ => N) _ (fun _ => ?_)]
    · exact t.mark_le_obj _ hx he (fun _ => (hw _).2)
    · simpa using m.cut_c

lemma canopy [FullBand.Nesting] (t : Tint S k N) {X : Pack S.U I}
    (hx : X.Valid N) (hw : InScale N X.wt) :
    ThermalShift (band r e 0) t.C (t.obj (band r e T) X) := by
  refine ⟨t.obj _ (.one (fun _ => -(N:ℤ)) (roof N)), ?_,
    fun i => t.from_roof _ hx (fun i _ => (hw i).1) (pin i)⟩
  refine (t.forward_obj_low ?_ _).trans
    (t.obj_eq_bot_of_low _ (fun _ => fits_roof) (M := N) ?_ (m.box 0) ?_)
  · exact .of_forall fun n => ⟨⟨le_rfl,
      mul_le_mul_of_nonneg_right (by omega) (by positivity)⟩,rfl⟩
  · intro i; exact ⟨le_rfl, show -(N:ℤ) ≤ N by omega⟩
  · simpa [race, left, neg_div] using neg_le_neg m.chill

end Meter

variable {Γ : Subgroup (GL I ℤ_[2])}

def mix (A : Card Γ) : ArithmeticOrbits.Ink Γ where
  α := Ink I A.r
  color := A.color
  finite := Set.toFinite _
  locallyConstant := A.lc
  shift _ _ k h := A.stable h k

lemma count (A : Card Γ) : (mix A).count ≤ 2 ^ (A.r * Fintype.card (I × I)) :=
  (Set.ncard_le_card (Set.range A.color)).trans_eq (card_residueArrays _)

lemma table_eq (Γ : Subgroup (GL I ℤ_[2])) : table (onField Γ) = grain Γ := by
  ext v
  constructor
  · rintro ⟨_, ⟨g,hg,rfl⟩,rfl⟩
    exact ⟨⟨g,hg⟩,rfl⟩
  · rintro ⟨⟨g,hg⟩,rfl⟩
    exact ⟨_,⟨g,hg,rfl⟩,rfl⟩

variable {G : ℕ → Subgroup (GL I ℤ_[2])}

lemma thin [Arena.Facts] {base : ℕ → ℝ} (p : Paints G base N) :
    Dip 4 G base N (fun _ _ => True) := by
  constructor
  intro S k sc _ two high x tgt few q _ _ hq
  obtain ⟨t,t',s,s',⟨a,b,c,d,e,-⟩,⟨f,g,h,i,j,-⟩,w⟩ :=
    p.draw S k sc two (.of_forall high) x tgt (.of_forall few) (fun _ : Unit => q)
      (fun _ => (DoubleTestCriterion.of_prerequisites hq).1)
  exact ⟨t,t',s,s',⟨a,b,c,d,e⟩,⟨f,g,h,i,j⟩,w ()⟩

lemma ready {x : ∀ n, ArithmeticOrbits.Ink (G n)} {w : ∀ n, G n}
    {s : Score S I} (h : Shade N G x w s) :
    s.pack.Valid N ∧ ∀ j, s.pack.flag j 0 = ⊤ := by
  have eq (j) : s.pack.flag j = s.F := by
    fin_cases j
    · rfl
    · exact h.pure
    · exact h.pure
  exact ⟨fun j => eq j ▸ h.fits, fun j => eq j ▸ h.effective⟩

variable {base : ℕ → ℝ} [FullBand.Nesting] [CyclicCoordinates.Claims]

lemma block (A : ∀ n, Card (G n)) (m : Meter S k (fun n => (A n).r) N D e c T)
    (d : Fintype.card (I × I) * p ≤ 2*D)
    (two : ∀ n, 2 ≤ k.height n) (high : ∀ n, base n ≤ k.height n)
    {spell : (ℕ → ℝ) → Ultrafilter ℕ → Prop}
    (paint : Dip p G base N spell) (ok : spell k.height S.U)
    (win : ∀ᶠ n in S.U, Win c T (A n)) : False := by
  have scale : ArithmeticScale S k :=
    ⟨m.trace, fun n => ⟨2 ^ _, (m.height n).trans (by push_cast; rfl)⟩⟩
  have few (n) : ((mix (A n)).count : ℝ) ^ p ≤ k.height n := by
    rw [m.height]
    norm_cast
    refine (Nat.pow_le_pow_left (count (A n)) _).trans ?_
    rw [← pow_mul, mul_assoc, mul_comm (A n).r]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ d)

  have := (m.box T).narrow_word
  have := (m.box 0).narrow_word
  obtain ⟨q,query,full,deny⟩ :=
    test A len_band rlen m.room (m.box T) (m.gated T) (m.gated 0) win
  obtain ⟨t,t',s,s',a,b,h⟩ := paint.draw S k scale ok two high (fun n => mix (A n))
    (fun n => (A n).spot) few q _ (Set.finite_singleton _) query
  refine deny (t'.table fun _ => s') rfl b.ink
    (m.canopy t' (ready b).1 b.wt) (h.symm.trans ?_)
  exact full _ rfl a.ink (m.torch t (ready a).1 a.wt (ready a).2)

theorem braid
    (access : ∀ (h : ℕ → ℝ), Tendsto h atTop atTop →
      ∀ (u : Ultrafilter ℕ), (u : Filter ℕ) ≤ atTop →
      ∀ W : ℕ → Prop, (∀ᶠ n in u, W n) →
        ∃ v : Ultrafilter ℕ, (v : Filter ℕ) ≤ atTop ∧
        ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
        ∃ spell, Dip p (G ∘ j) (base ∘ j) N spell ∧ spell (h ∘ j) v ∧
          ∀ᶠ n in v, W (j n))
    (grow : Tendsto base atTop atTop)
    {height : ℕ → ℝ} (high : Tendsto height atTop atTop)
    (quiet : Quiet atTop height base) :
    Comb atTop height (fun n => table (onField (G n))) := by
  let D := Fintype.card (I × I) * p + 1
  have speed : 0 < D := Nat.succ_pos _
  obtain ⟨e, far⟩ := exists_nat_ge (FlagInterpolation.horizon N N * (2 * (D:ℝ)))
  let c := (e+1) + N*D
  let T := horizon I c
  simp_rw [table_eq]
  refine byCards high quiet (show 1 ≤ c by omega) le_rfl ?_
  intro u hu A pos lo win
  let h (n : ℕ) := (2:ℝ) ^ (2*D*(A n).r)
  have gain (n) : (2:ℝ) ^ (A n).r ≤ h n :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ (by omega))
  have two (n) : 2 ≤ h n := ((pow_one _).symm.trans_le
    (pow_le_pow_right₀ (by norm_num) (pos n))).trans (gain n)
  have high (n) : base n ≤ h n := (lo n).trans (gain n)
  -- We may freely reindex into the bad indices before applying Dip.
  have grows := tendsto_atTop_mono high grow
  obtain ⟨v,hv,j,hj,spell,paint,ok,matchWin⟩ := access _ grows u hu _ win
  let k : LogScale v := ⟨h ∘ j, (grows.comp hj).mono_left hv⟩
  have m : Meter (asScale k) k (fun n => (A (j n)).r) N D e c T :=
    ⟨trace_asScale k (fun n => two (j n)), speed, fun _ => rfl, (le_div_iff₀ (by positivity)).mpr far,
      rfl, Nat.le_add_left ..⟩
  exact block (fun n => A (j n)) m (by omega) (fun _ => two _)
    (fun _ => high _) paint ok matchWin

end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.InsertionMatch

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits

open Filter

public theorem InsertionMatch.ThinDyadicGapBound.of_prerequisites [CyclicCoordinates.Claims] [FullBand.Nesting] : InsertionMatch.ThinDyadicGapBound where
  comb _G _k hk _floor grow quiet p N paint := by
    refine InsertionMatch.braid (p := p) (N := N) ?_ grow hk quiet
    intro h grows u hu W win
    obtain ⟨v,hv,P,hP,b⟩ := paint
    obtain ⟨j,hj,m⟩ := extraction_of_frequently_atTop
      ((win.frequently.filter_mono hu).and_eventually hP)
    obtain ⟨i,hi,rise⟩ := strictMono_subseq_of_tendsto_atTop (grows.comp hj.tendsto_atTop)
    have ij := hj.comp hi
    exact ⟨v (h ∘ (j ∘ i)),hv _,j ∘ i,ij.tendsto_atTop,_,b _ ij (fun n => (m (i n)).2),
      ⟨rise,rfl⟩,.of_forall fun n => (m (i n)).1⟩

public theorem DyadicGapBound.of_prerequisites [CyclicCoordinates.Claims] [FullBand.Nesting] : DyadicGapBound where
  comb G k hk floor grow quiet paint := by
    obtain ⟨N, p⟩ := paint.exists
    refine InsertionMatch.braid (p := 4) (N := N) ?_ grow hk quiet
    intro _ _ u hu _ win
    exact ⟨u,hu,id,tendsto_id,_,InsertionMatch.thin p,trivial,win⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
