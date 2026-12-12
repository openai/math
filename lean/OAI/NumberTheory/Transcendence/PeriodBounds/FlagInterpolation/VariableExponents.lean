module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.InputData
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Decay

/-!
# Variable exponents

 Reuse and extend Firefly (Growth; Shade;
ApproxBridge.Growth; IntermediateScale). Compare also OAI.NumberTheory.Transcendence.PadicSchanuel.GrowthScale Rate.
Here we use a two-sided condition on ramps (see Wick).
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open scoped Topology

variable {Ω : Type*} {u : Ultrafilter Ω} {K S T : LogScale u} {a b : ℝ}

lemma Splits.pos_s (ξ : Splits) : 0 < ξ.s := ξ.pos.trans_le ξ.le
lemma Splits.lt_a (ξ : Splits) : ξ.a < 1 := ξ.le.trans_lt ξ.lt

def Splits.single (b : ℝ) (hp : 0 < b) (hlt : b < 1) : Splits := ⟨b, b, hp, le_rfl, hlt⟩

namespace Pitch

private lemma lower {β : Ω → ℝ} (h : Tendsto β u (𝓝 b)) {c : ℝ} (hc : c < b) :
    ∀ᶠ ω in u, K.height ω ^ c ≤ K.height ω ^ β ω := by
  filter_upwards [K.grows.eventually (eventually_ge_atTop 1),
    h.eventually_mem (Ici_mem_nhds hc)] with ω hp hb
  exact Real.rpow_le_rpow_of_exponent_le hp hb

lemma of_rpow {β : Ω → ℝ} (h : Tendsto β u (𝓝 b))
    (he : ∀ᶠ ω in u, S.height ω = K.height ω ^ β ω) :
    Pitch K b S where
  below c hc := by
    filter_upwards [lower (K := K) h hc, he] with ω hω he' using hω.trans_eq he'.symm
  above c hc := by
    filter_upwards [K.grows.eventually (eventually_ge_atTop 1), he,
      h.eventually_mem (Iic_mem_nhds hc)] with ω hp he' hb
    rw [he']
    exact Real.rpow_le_rpow_of_exponent_le hp hb

def varying (K : LogScale u) (β : Ω → ℝ) (h : Tendsto β u (𝓝 b)) (hb : 0 < b) : LogScale u where
  height ω := K.height ω ^ β ω
  grows := by
    obtain ⟨c, hc, hc'⟩ := exists_between hb
    exact tendsto_atTop_mono' _ (lower h hc') (K.pow c hc).grows

lemma of_varying (K : LogScale u) {β : Ω → ℝ} (h : Tendsto β u (𝓝 b)) (hb : 0 < b) :
    Pitch K b (varying K β h hb) := of_rpow h (.of_forall fun _ => rfl)

lemma pow (K : LogScale u) (hb : 0 < b) :
    Pitch K b (K.pow b hb) := of_varying K tendsto_const_nhds hb

lemma self (K : LogScale u) : Pitch K 1 K :=
  of_rpow tendsto_const_nhds (.of_forall fun _ => (Real.rpow_one _).symm)

lemma gap (hs : Pitch K a S) (ht : Pitch K b T) (h : a < b) (c : ℝ) :
    ∀ᶠ ω in u, c * S.height ω ≤ T.height ω := by
  obtain ⟨p, hp, hp'⟩ := exists_between h
  obtain ⟨q, hpq, hq⟩ := exists_between hp'
  filter_upwards [S.grows.eventually (eventually_ge_atTop 0),
    hs.above p hp, K.pow_gap hpq |c|, ht.below q hq] with ω h0 h1 h2 h3
  exact (mul_le_mul (le_abs_self c) h1 h0 (abs_nonneg c)).trans (h2.trans h3)

lemma over_log (hs : Pitch K a S) (hp : 0 < a) (c : ℝ) :
    ∀ᶠ ω in u, c * K.log.height ω ≤ S.height ω := by
  obtain ⟨p, hp0, hp'⟩ := exists_between (lt_min hp (show 0 < (1:ℝ) from one_pos))
  rw [lt_min_iff] at hp'
  filter_upwards [(IntermediateScale.pow K hp0 hp'.2).lower c, hs.below p hp'.1] with _ h h'
  exact h.trans h'

lemma midscale (hs : Pitch K a S) (hp : 0 < a) (hlt : a < 1) :
    IntermediateScale K S := ⟨hs.over_log hp, hs.gap (self K) hlt⟩

end Pitch

/-! ### Comparing ramps -/

/-- Weak growth comparison. -/
def Below (S T : LogScale u) : Prop := S.height ≤ᶠ[u] T.height

namespace Below

lemma refl (S : LogScale u) : Below S S := EventuallyLE.rfl

lemma total (S T : LogScale u) : Below S T ∨ Below T S :=
  le_total (seqGerm u S.height) (seqGerm u T.height)

variable {A I J : Type*} [Norm A] {x : UltraGerm u A} {c : ℝ}

lemma bound_up (h : Below S T) (hc : 0 ≤ c) (hx : S.Bound x c) : T.Bound x c :=
  le_trans hx (Germ.coe_le.mpr (h.mono fun _ hω =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hc)))

lemma bound_dn (h : Below S T) (hc : c ≤ 0) (hx : T.Bound x c) : S.Bound x c :=
  le_trans hx (Germ.coe_le.mpr (h.mono fun _ hω =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hω hc)))

lemma mild (h : Below S T) (hx : S.Mild x) : T.Mild x := by
  obtain ⟨c, hc, hx⟩ := hx
  exact ⟨c, hc, h.bound_up hc.le hx⟩

lemma low (h : Below S T) (hx : T.Low x) : S.Low x := by
  obtain ⟨c, hc, hx⟩ := hx
  exact ⟨c, hc, h.bound_dn (neg_nonpos.mpr hc.le) hx⟩

lemma mild_all (h : Below S T) {M : Matrix I J (UltraGerm u A)} (hx : S.All .mild M) : T.All .mild M :=
  fun _ _ => h.mild (hx _ _)

end Below

/-! ### Thin matrices -/

variable {ξ : Splits} {r : Fin 3} {I J L P : Type*} {M : Matrix I J (UltraGerm u ℂ)}

/-- The frame bound in slot `r` allows growth of this regime wrt this ramp. -/
def Allows (K : LogScale u) (ξ : Splits) (r : Fin 3) (S : LogScale u) (q : Regime) : Prop :=
  match r with
  | 0 => Pitch K ξ.s S ∧ q = .mild
  | 1 => Pitch K ξ.a S ∧ q = .mild
  | 2 => S = K.log ∧ q = .sub

namespace Thin

lemma of_all {q : Regime} (ha : Allows K ξ r S q) (h : S.All q M) :
    Thin K ξ r M := by
  fin_cases r <;> obtain ⟨ha, rfl⟩ := ha
  · exact ⟨_, ha, h⟩
  · exact ⟨_, ha, h⟩
  · subst S; exact h

private lemma together {N : Matrix L P (UltraGerm u ℂ)}
    (hM : ∃ S, Pitch K b S ∧ S.All .mild M)
    (hN : ∃ S, Pitch K b S ∧ S.All .mild N) :
    ∃ S, Pitch K b S ∧ S.All .mild M ∧ S.All .mild N := by
  obtain ⟨S,hS,hM⟩ := hM
  obtain ⟨T,hT,hN⟩ := hN
  obtain le|ge := Below.total S T
  · exact ⟨T,hT,le.mild_all hM,hN⟩
  · exact ⟨S,hS,hM,ge.mild_all hN⟩

lemma common {N : Matrix L P (UltraGerm u ℂ)}
    (hM : Thin K ξ r M) (hN : Thin K ξ r N) :
    ∃ S q, Allows K ξ r S q ∧ S.All q M ∧ S.All q N := by
  fin_cases r
  · obtain ⟨S,ha,h⟩ := together hM hN
    exact ⟨_,_,⟨ha,rfl⟩,h⟩
  · obtain ⟨S,ha,h⟩ := together hM hN
    exact ⟨_,_,⟨ha,rfl⟩,h⟩
  · exact ⟨_,_,⟨rfl,rfl⟩,hM,hN⟩

lemma get_all (hM : Thin K ξ r M) :
    ∃ S q, Allows K ξ r S q ∧ S.All q M := by
  obtain ⟨_,_,ha,h,_⟩ := hM.common hM
  exact ⟨_,_,ha,h⟩

lemma mul [Fintype J] {N : Matrix J L (UltraGerm u ℂ)} (hM : Thin K ξ r M) (hN : Thin K ξ r N) :
    Thin K ξ r (M * N) := by
  obtain ⟨_,_,ha,h,k⟩ := hM.common hN
  exact of_all ha (h.mul k)

lemma add {N : Matrix I J (UltraGerm u ℂ)} (hM : Thin K ξ r M) (hN : Thin K ξ r N) :
    Thin K ξ r (M + N) := by
  obtain ⟨_,_,ha,h,k⟩ := hM.common hN
  exact of_all ha (h.add k)

lemma neg (hM : Thin K ξ r M) : Thin K ξ r (-M) := by
  obtain ⟨_,_,ha,h⟩ := hM.get_all
  exact of_all ha h.neg

lemma submatrix (hM : Thin K ξ r M) (f : L → I) (g : P → J) :
    Thin K ξ r (M.submatrix f g) := by
  obtain ⟨_,_,ha,h⟩ := hM.get_all
  exact of_all ha fun _ _ => h _ _

lemma of_mild (hr : r ≠ 2) (h : K.log.All .mild M) : Thin K ξ r M := by
  have step {b : ℝ} (hb : 0 < b) : ∃ S, Pitch K b S ∧ S.All .mild M :=
    ⟨_, Pitch.pow K hb, (h.stepUp ((Pitch.pow K hb).over_log hb)).toMild⟩
  fin_cases r
  · exact step ξ.pos_s
  · exact step ξ.pos
  · exact (hr rfl).elim

lemma of_sub (h : K.log.All .sub M) : Thin K ξ r M := by
  by_cases hr : r = 2
  · subst r; exact h
  · exact of_mild hr h.toMild

lemma zero : Thin K ξ r (0 : Matrix I J (UltraGerm u ℂ)) := of_sub .zero

lemma one [DecidableEq I] : Thin K ξ r (1 : Matrix I I (UltraGerm u ℂ)) := of_sub .sub_one

lemma of_one (h : Thin K ξ 1 M) : Thin K ξ 0 M := by
  obtain ⟨S, hs, hS⟩ := h
  rcases ξ.le.lt_or_eq with lt | eq
  · exact ⟨_,Pitch.pow K ξ.pos_s,(hS.stepUp (hs.gap (Pitch.pow K ξ.pos_s) lt)).toMild⟩
  · exact ⟨_, eq ▸ hs, hS⟩

end Thin

/-! ### Ring description -/

def pitchRing (K : LogScale u) (b : ℝ) : Subring (UltraGerm u ℂ) :=
  ⨆ S : {S // Pitch K b S}, S.val.mildRing

lemma mem_pitchRing (hp : 0 < b) {x : UltraGerm u ℂ} :
    x ∈ pitchRing K b ↔ ∃ S, Pitch K b S ∧ S.Mild x := by
  have : Nonempty {S // Pitch K b S} := ⟨_,Pitch.pow K hp⟩
  rw [pitchRing, Subring.mem_iSup_of_directed]
  · exact ⟨fun ⟨⟨_,hs⟩,h⟩ => ⟨_,hs,h⟩, fun ⟨_,hs,h⟩ => ⟨⟨_,hs⟩,h⟩⟩
  · intro S T
    rcases Below.total S.val T.val with le|ge
    · exact ⟨T, fun _ => le.mild, le_rfl⟩
    · exact ⟨S, le_rfl, fun _ => ge.mild⟩

lemma all_mem_pitchRing (hp : 0 < b) [Finite I] {x : I → UltraGerm u ℂ} :
    (∀ i, x i ∈ pitchRing K b) ↔ ∃ S, Pitch K b S ∧ ∀ i, S.Mild (x i) := by
  simp only [mem_pitchRing hp]
  refine ⟨fun h => ?_, fun ⟨_,hs,h⟩ i => ⟨_,hs,h i⟩⟩
  cases isEmpty_or_nonempty I
  · exact ⟨_,Pitch.pow K hp, isEmptyElim⟩
  · choose S hs hS using h
    obtain ⟨i,hi⟩ := Finite.exists_max (fun i => seqGerm u (S i).height)
    exact ⟨_,hs i,fun j => Below.mild (hi j) (hS j)⟩

lemma all_mem_pitchRing_mat (hp : 0 < b) [Finite I] [Finite J] :
    (∀ i j, M i j ∈ pitchRing K b) ↔ ∃ S, Pitch K b S ∧ S.All .mild M := by
  simpa only [Prod.forall, LogScale.All] using
    (all_mem_pitchRing (K := K) (x := fun ij : I × J => M ij.1 ij.2) hp)

def thinRing (K : LogScale u) (ξ : Splits) (r : Fin 3) : Subring (UltraGerm u ℂ) :=
  match r with
  | 0 => pitchRing K ξ.s
  | 1 => pitchRing K ξ.a
  | 2 => K.log.subRing

lemma thin_iff [Finite I] [Finite J] :
    Thin K ξ r M ↔ ∀ i j, M i j ∈ thinRing K ξ r := by
  fin_cases r
  · exact (all_mem_pitchRing_mat ξ.pos_s).symm
  · exact (all_mem_pitchRing_mat ξ.pos).symm
  · rfl

lemma Thin.entry [Finite I] [Finite J] (h : Thin K ξ r M) (i j) :
    M i j ∈ thinRing K ξ r := thin_iff.mp h i j

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
