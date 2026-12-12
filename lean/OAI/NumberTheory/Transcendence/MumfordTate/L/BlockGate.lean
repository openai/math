module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Slot
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Block
import OAI.NumberTheory.Transcendence.Shared.PadicSpread

/-!
# The arithmetic gate per label

Basic lemmas for use with slot programs:
* program volume bound;
* labeling conventions;
* Galois compatibility;
* ordinary-mode archimedean specialization;
* finite-place program coefficient control.

We instantiate `Station.gate` given a block, label and rounding parameter,
in **any** algebra over qbar. Under a change of embedding by a Galois
element, the only changes are to the label and any arithmetic inputs
(including tape centers).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open Matrix Filter
open Fintype (card)
open PolyAction (Mon)

/-! ## Format -/

namespace Slot

lemma factor_pos (A : ℕ) : 0 < factor A := by unfold factor; positivity

instance (A : ℕ) : NeZero (factor A) := ⟨(factor_pos A).ne'⟩

lemma step_degree {A k i : ℕ} (hA : 2 ≤ A) (hk : 0 < k) (hi : i ≤ A^5) :
    width k i + 1 ≤ factor A * k := by
  have : 1 ≤ 2^i*k := Nat.succ_le_of_lt (by positivity)
  rw [width_eq]
  calc
    _ ≤ 2^i*k + 2^i*k := Nat.add_le_add_left this _
    _ = 2^(i+1)*k := by rw [← two_mul, ← mul_assoc, pow_succ']
    _ ≤ _ := by
      unfold factor
      have : i + 1 ≤ A^200 :=
        lt_of_le_of_lt hi (Nat.pow_lt_pow_right hA (by decide))
      gcongr

variable {T F Sh : Type} [Fintype T] [Fintype F] [Fintype Sh]

lemma vol_cap {A k len : ℕ} (hA : 2 ≤ A) (hk : 0 < k) (hlen : len ≤ A^5) :
    Cap (St F Sh k) (Mem T F k) len (vol T F Sh A k) := by
  intro i hi
  have hs := step_degree hA hk (hi.trans hlen)
  rw [Fintype.card_prod, Fintype.card_prod]
  unfold vol
  norm_cast
  calc
    _ ≤ card Sh * (width k i + 1)^card F * (width k i + 1)^card (T ⊕ F) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Mon.card_le ..)) (Mon.card_le ..)
    _ = card Sh * (width k i + 1)^(card T + 2 * card F) := by
      rw [mul_assoc, ← pow_add, Fintype.card_sum,
        show card F + (card T + card F) = card T + 2 * card F by omega]
    _ ≤ _ := by gcongr

lemma vol_nonneg (A k : ℕ) : 0 ≤ vol T F Sh A k := by unfold vol; positivity

end Slot

/-! ## Labels -/

variable {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]

section

variable (ρ : GQ →* GL T ZHat) {n : ℕ} [NeZero n]

lemma labAct_one (u : T → ZMod n) : labAct ρ 1 u = u := by
  simp [labAct]

lemma labAct_mul (σ τ : GQ) (u : T → ZMod n) :
    labAct ρ (σ * τ) u = labAct ρ σ (labAct ρ τ u) := by
  simp [labAct]

lemma map_labAct (σ : GQ) (u : T → ZMod n) :
    QZ.ofZMod n ∘ labAct ρ σ u = mv (ρ σ).val (QZ.ofZMod n ∘ u) :=
  (mv_ofZMod _ _).symm

end

section Sample
open scoped Matrix.Norms.Operator

lemma samplePt_bound (P : GL T ℂ) {d : T → ℚ} {A : ℝ}
    (hA : 0 ≤ A) (hd : ∀ j, ‖d j‖ ≤ A) (z : T → ℂ) :
    ‖samplePt P d z‖ ≤ A + ‖P⁻¹.val‖ * ‖z‖ := by
  refine (norm_add_le ..).trans (add_le_add ?_ (linfty_opNorm_mulVec ..))
  apply (pi_norm_le_iff_of_nonneg hA).mpr
  intro i
  rw [Complex.norm_ratCast, ← Real.norm_eq_abs, Rat.norm_cast_real]
  exact hd i

lemma samplePt_sub (P : GL T ℂ) (d : T → ℚ) (z z' : T → ℂ) :
    samplePt P d z - samplePt P d z' = P⁻¹.val *ᵥ (z - z') := by
  simp [samplePt, Matrix.mulVec_sub]

lemma samplePt_lipschitz (P : GL T ℂ) (d : T → ℚ) (z z' : T → ℂ) :
    ‖samplePt P d z - samplePt P d z'‖ ≤ ‖P⁻¹.val‖ * ‖z - z'‖ := by
  rw [samplePt_sub]
  exact linfty_opNorm_mulVec ..

/-- Sample size sufficient for resolving. -/
def ControlledSamples (P : GL T ℂ) (A k : ℝ) (N : ℝ) (m : ℕ) : Prop :=
  ∀ (d : T → ℚ), (∀ j, ‖d j‖ ≤ A) →
  ∀ z : T → ℂ, ‖z‖ ≤ Real.exp (m/N) →
    ‖samplePt P d z‖ ≤ Real.exp (m/k)

lemma eventually_controlledSamples (P : GL T ℂ) {A k : ℝ} (hA : 0 ≤ A) (hk : 0 < k) :
    ∀ᶠ N in atTop, ∀ᶠ m in atTop, ControlledSamples P A k N m := by
  filter_upwards [eventually_ge_atTop (2*k)] with N hN
  have hN₀ : 0 < N := by linarith
  have h : Tendsto (fun m : ℕ => Real.exp (m/N)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const hN₀)
  filter_upwards [h.eventually (eventually_ge_atTop (A + ‖P⁻¹.val‖))] with m hm
  intro d hd z hz
  have hnm : 1 ≤ Real.exp (m / N) := Real.one_le_exp (by positivity)
  calc
    _ ≤ A + ‖P⁻¹.val‖ * ‖z‖ := samplePt_bound _ hA hd z
    _ ≤ (A + ‖P⁻¹.val‖) * Real.exp (m/N) := by
      rw [add_mul]
      exact add_le_add (le_mul_of_one_le_right hA hnm) (by gcongr)
    _ ≤ Real.exp (m/N) * Real.exp (m/N) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      field_simp
      nlinarith

end Sample

/-! ## Gate algebra -/

private lemma change_change {T F Sh ι K K' K'' : Type}
    [CommRing K] [CommRing K'] [CommRing K'']
    (s : Station T F Sh ι (PowerSeries K)) (f : K →+* K') (g : K' →+* K'') :
    (s.change f).change g = s.change (g.comp f) := by
  ext <;> simp [Station.change, PowerSeries.coeff_map]

variable {C : Core T F} {ρ : GQ →* GL T ZHat} {n : ℕ} [NeZero n]

namespace Block

variable (B : Block C ρ n)

lemma stat_galois (σ : GQ) (u : T → ZMod n) (q : ℕ) :
    (B.stat u q).change σ.toRingHom = B.stat (labAct ρ σ u) q := by
  rw [stat, Core.station_change]
  simp_rw [B.galois]

lemma stat_arch (u : T → ZMod n) (q : ℕ) :
    (B.stat u q).change (algebraMap qbar ℂ) = (B.charts u).stat q := by
  rw [stat, Core.station_change]
  simp_rw [B.arch]

variable {K K' : Type} [CommRing K] [CommRing K']
  (φ : qbar →+* K) (u : T → ZMod n) (q : ℕ)
  (z : T → K) (sc : Script T F) (a : ℕ → K) (k : ℕ)

/-- Raw program for one label evaluated at z with instruction
coefficients a. -/
def program :=
  ((B.stat u q).change φ).program z sc a k

def gate (t : Tape K) (m : ℕ) : ScriptMat T F (Bott F n) k m sc.len K :=
  t.gate m sc.len (B.program φ u q z sc a k)

lemma gate_eq (t : Tape K) (m : ℕ) :
    B.gate φ u q z sc a k t m =
      ((B.stat u q).change φ).gate z sc a k t m := rfl

lemma map_program (f : K →+* K') (i : ℕ) :
    (B.program φ u q z sc a k i).map (PowerSeries.map f) =
      B.program (f.comp φ) u q (f ∘ z) sc (f ∘ a) k i := by
  rw [program, program, Station.map_program, change_change]

lemma map_gate (t : Tape K) (m : ℕ) (f : K →+* K') :
    (B.gate φ u q z sc a k t m).map f =
      B.gate (f.comp φ) u q (f ∘ z) sc (f ∘ a) k (t.map f) m := by
  rw [gate_eq, gate_eq, Station.map_gate, change_change]

lemma gate_galois (t : Tape K) (m : ℕ) (σ : GQ) :
    B.gate (φ.comp σ.toRingHom) u q z sc a k t m =
      B.gate φ (labAct ρ σ u) q z sc a k t m := by
  rw [gate_eq, gate_eq, ← change_change, B.stat_galois]

lemma gate_arch (u : T → ZMod n) (q : ℕ) (z : T → ℂ) (sc : Script T F) (a : ℕ → ℂ)
    (k : ℕ) (t : Tape ℂ) (m : ℕ) :
    B.gate (algebraMap qbar ℂ) u q z sc a k t m =
      (B.charts u).raw q z sc a k t m := by
  rw [gate_eq, Charts.raw, B.stat_arch]

lemma lifts {A : ℝ} {u : T → ZMod n} {q : ℕ} {d : T → ℚ}
    (hd : ∀ j, IsLift A q (QZ.ofZMod n (u j)) (d j)) :
    Slot.Lifts A q (B.charts u) (fun _ => d) :=
  ⟨fun _ _ => rfl, fun i j => by rw [B.label]; exact hd j⟩

end Block

/-! ## Finite places

The coefficient family of the *whole program*, all steps and all
coefficients of series, admits a common finite-place norm majorant
depending on input norms with fixed log-linear cost. We do not need
explicit control on this cost, as widths are fixed before jet growth
in ordinary-mode arguments.

We prove this without opening the polynomials for command matrices:
the entries depend polynomially by the universal-ring trick using
naturality. We first show the finite-place bound for a program with
general station series satisfying a coefficient bound; then verify
the input bound using denominators for the station entries of a block.
-/

open PowerSeries (coeff)

namespace Station

/-- Entries of the station. -/
abbrev Entry (T F Sh ι : Type) := (F ⊕ T) ⊕ F ⊕ ι ⊕ (ι × Sh × Sh)

variable {T F Sh ι : Type}

section
variable {K : Type}

def entry (s : Station T F Sh ι K) : Entry T F Sh ι → K :=
  Sum.elim s.rd (Sum.elim s.wd (Sum.elim s.lbl (fun i => s.D i.1 i.2.1 i.2.2)))

lemma entry_map {L : Type} (s : Station T F Sh ι K) (f : K → L) (i) :
    (s.map f).entry i = f (s.entry i) := by
  rcases i with _|(_|(_|_)) <;> rfl

end

section Universal

variable [Fintype T] [Fintype F] [Fintype ι]

open MvPolynomial hiding coeff

/-- For use with power series or polynomial rings. -/
lemma polynomial_steps (sc : Script T F) (k i : ℕ)
    (x : St F Sh k (i+1) × Mem T F k (i+1)) (y : St F Sh k i × Mem T F k i) :
    ∃ p : MvPolynomial (Entry T F Sh ι ⊕ T ⊕ ℕ) ℤ,
      ∀ {K : Type} [CommRing K] (s : Station T F Sh ι K) (z : T → K) (a : ℕ → K),
        s.steps z sc a k i x y =
          eval₂Hom (Int.castRingHom K) (Sum.elim s.entry (Sum.elim z a)) p := by
  let R := MvPolynomial (Entry T F Sh ι ⊕ T ⊕ ℕ) ℤ
  let e : Entry T F Sh ι → R := fun i => X (.inl i)
  let Z : T → R := fun j => X (.inr (.inl j))
  let A : ℕ → R := fun j => X (.inr (.inr j))
  let S : Station T F Sh ι R :=
    ⟨e ∘ Sum.inl, e ∘ Sum.inr ∘ Sum.inl, e ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl,
      fun i => of fun a b => e (.inr (.inr (.inr (i,a,b))))⟩
  refine ⟨S.steps Z sc A k i x y, ?_⟩
  intro K _ s z a
  let f := eval₂Hom (Int.castRingHom K) (Sum.elim s.entry (Sum.elim z a))
  have h : S.map f = s := by ext <;> simp [S, e, f, entry]
  change _ = ((S.steps Z sc A k i).map f) x y
  rw [map_steps, h, show f ∘ Z = z by ext; simp [Z, f],
      show f ∘ A = a by ext; simp [A, f]]

end Universal

private lemma bound_C {K : Type} [NormedField K] {x : K} {r : ℝ}
    (hx : ‖x‖ ≤ r) (j : ℕ) :
    ‖coeff j (PowerSeries.C x)‖ ≤ r := by
  rw [PowerSeries.coeff_C]
  split
  · exact hx
  · rw [norm_zero]
    exact (norm_nonneg _).trans hx

open MvPolynomial hiding coeff in
private lemma large_bound {σ : Type} (p : MvPolynomial σ ℤ) :
    ∀ᶠ U : ℝ in atTop, ∀ {K : Type} [NormedField K] [IsUltrametricDist K]
      {r : ℝ} (_ : 0 ≤ r) (x : σ → PowerSeries K)
      (_ : ∀ i j, ‖coeff j (x i)‖ ≤ Real.exp r) (j : ℕ),
      ‖coeff j (eval₂Hom (Int.castRingHom _) x p)‖ ≤ Real.exp (U*r) := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    filter_upwards [eventually_ge_atTop 0] with U hU K _ _ r hr x _ j
    rw [eval₂Hom_C, Int.coe_castRingHom]
    beta_reduce
    rw [← map_intCast (PowerSeries.C (R:=K))]
    exact bound_C ((norm_le_one_of_integral (isIntegral_intCast z)).trans
      (Real.one_le_exp (mul_nonneg hU hr))) _
  | add p q hp hq =>
    filter_upwards [hp, hq] with U hp hq K _ _ r hr x hx j
    rw [map_add, map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le (hp hr x hx j) (hq hr x hx j))
  | mul_X p i hp =>
    filter_upwards [(tendsto_atTop_add_const_right _ (-1) tendsto_id).eventually hp]
      with U hp K _ _ r hr x hx j
    rw [map_mul, eval₂Hom_X', PowerSeries.coeff_mul]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_nonneg _)
    intro k _
    dsimp at hp
    rw [norm_mul, show U*r = (U + -1)*r + r by ring, Real.exp_add]
    exact mul_le_mul (hp hr x hx _) (hx _ _) (norm_nonneg _) (Real.exp_nonneg _)

variable [Fintype T] [Fintype F] [Fintype Sh] [Fintype ι]

/-- A uniform local bound for all coefficients. -/
lemma coeff_bound_ultra (sc : Script T F) (k : ℕ) :
    ∀ᶠ U : ℝ in atTop,
      ∀ (i : Fin sc.len) (x : St F Sh k (i.val+1) × Mem T F k (i.val+1))
        (y : St F Sh k i.val × Mem T F k i.val)
        {K : Type} [NormedField K] [IsUltrametricDist K] {r : ℝ} (_ : 0 ≤ r)
        (s : Station T F Sh ι (PowerSeries K))
        (_ : ∀ e j, ‖coeff j (s.entry e)‖ ≤ Real.exp r)
        (z : T → K) (_ : ‖z‖ ≤ Real.exp r)
        (a : ℕ → K) (_ : ∀ l, ‖a l‖ ≤ Real.exp r) (j : ℕ),
        ‖coeff j (s.program z sc a k i x y)‖ ≤ Real.exp (U*r) := by
  refine eventually_all.2 fun i => eventually_all.2 fun x => eventually_all.2 fun y => ?_
  obtain ⟨p, hp⟩ := polynomial_steps (ι:=ι) sc k i x y
  filter_upwards [large_bound p] with U hU K _ _ r hr s hs z hz a ha j
  rw [program, hp]
  refine hU hr _ ?_ j
  rintro (e | (l | l))
  · exact hs e
  · exact bound_C ((norm_le_pi_norm z l).trans hz)
  · exact bound_C (ha l)

end Station

section

private lemma integral_map {K L : Type} [CommRing K] [CommRing L]
    (f : K →+* L) {d : ℕ} {x : K} (h : IsIntegral ℤ ((d:K) * x)) :
    IsIntegral ℤ ((d:L) * f x) := by
  simpa using h.map f.toIntAlgHom

private lemma entry_denom_map {K : Type} [CommRing K] (f : ℚ →+* K)
    {s : PowerSeries ℚ} (h : PSDenom s) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ j, IsIntegral ℤ
      ((d:K) * coeff j (PowerSeries.map f s)) := by
  obtain ⟨d, hd, h⟩ := h
  refine ⟨d, hd, fun j => ?_⟩
  rw [PowerSeries.coeff_map]
  exact integral_map f (h j)

private lemma entry_denom_C {K : Type} [CommRing K] (f : ℚ →+* K) (x : ℚ) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ j, IsIntegral ℤ
      ((d:K) * coeff j (PowerSeries.C (f x))) := by
  refine ⟨x.den, x.den_ne_zero, fun j => ?_⟩
  rw [PowerSeries.coeff_C]
  split
  · exact integral_map f (by rw [Rat.den_mul_eq_num]; exact isIntegral_intCast _)
  · rw [mul_zero]
    exact isIntegral_zero

end

namespace Block

variable (B : Block C ρ n)

private lemma entry_denom (q : ℕ) (u : T → ZMod n) (e) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ j, IsIntegral ℤ ((d:qbar) * coeff j ((B.stat u q).entry e)) := by
  rcases e with l|l|l|⟨i,s,t⟩
  · exact entry_denom_map (algebraMap ℚ qbar) (C.rd_denom l)
  · exact entry_denom_map (algebraMap ℚ qbar) (C.wd_denom l)
  · exact entry_denom_C (algebraMap ℚ qbar) (pick q (QZ.ofZMod n l))
  · obtain ⟨d, hd, h⟩ := B.denom
    exact ⟨d, hd, h u i s t⟩

lemma common_denom (q : ℕ) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ u e j, IsIntegral ℤ ((d:qbar) * coeff j ((B.stat u q).entry e)) := by
  let I := (T → ZMod n) × Station.Entry T F (Bott F n) (ZMod n)
  choose d hd h using fun i : I => B.entry_denom q i.1 i.2
  refine ⟨∏ i, d i, Finset.prod_ne_zero_iff.mpr (fun i _ => hd i), fun u e j => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ (u,e))
  rw [hc, mul_comm _ c, Nat.cast_mul, mul_assoc]
  exact (isIntegral_natCast _).mul (h (u,e) j)

end Block

section

/-- Log denominator cost (also defined in the archimedean case). -/
def denomCost (K : Type) [NormedField K] (d : ℕ) : ℝ :=
  Real.log (max 1 ‖(d:K)⁻¹‖)

lemma denomCost_nonneg (K : Type) [NormedField K] (d : ℕ) :
    0 ≤ denomCost K d := Real.log_nonneg (le_max_left ..)

lemma norm_le_denomCost {d : ℕ} (hd : d ≠ 0)
    {x : qbar} (hx : IsIntegral ℤ ((d:qbar)*x))
    {K : Type} [NormedField K] [IsUltrametricDist K] (φ : qbar →+* K) :
    ‖φ x‖ ≤ Real.exp (denomCost K d) := by
  have hne : (d:K) ≠ 0 := by
    rw [← map_natCast φ]
    exact (map_ne_zero φ).mpr (by exact_mod_cast hd)
  rw [denomCost, Real.exp_log (by positivity)]
  exact le_trans (calc
    _ = ‖(d:K)⁻¹‖ * ‖(d:K) * φ x‖ := by rw [← norm_mul, inv_mul_cancel_left₀ hne]
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _)
      (norm_le_one_of_integral (integral_map φ hx))) (le_max_right ..)

end

namespace Block
variable (B : Block C ρ n)

lemma program_cost (q : ℕ) (sc : Script T F) (k : ℕ) :
    ∃ (d : ℕ) (U : ℝ), d ≠ 0 ∧ 0 ≤ U ∧
      ∀ {K : Type} [NormedField K] [IsUltrametricDist K]
        (φ : qbar →+* K) (u : T → ZMod n) {r : ℝ} (_ : 0 ≤ r)
        {z : T → K} (_ : ‖z‖ ≤ Real.exp r)
        {a : ℕ → K} (_ : ∀ l, ‖a l‖ ≤ Real.exp r)
        (i : ℕ) (_ : i < sc.len) (j x y),
        ‖coeff j (B.program φ u q z sc a k i x y)‖ ≤
          Real.exp (U * (denomCost K d + r)) := by
  obtain ⟨d, hd, h⟩ := B.common_denom q
  obtain ⟨U, hU, hu⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (Station.coeff_bound_ultra (Sh:=Bott F n) (ι:=ZMod n) sc k)).exists
  refine ⟨d, U, hd, hU, ?_⟩
  intro K _ _ φ u r hr z hz a ha i hi j x y
  have hd0 := denomCost_nonneg K d
  have hr' : Real.exp r ≤ Real.exp (denomCost K d + r) := by gcongr; exact le_add_of_nonneg_left hd0
  refine hu ⟨i,hi⟩ x y (add_nonneg hd0 hr) _ ?_ z (hz.trans hr') a (fun l => (ha l).trans hr') _
  intro e j
  rw [Station.change, Station.entry_map, PowerSeries.coeff_map]
  exact (norm_le_denomCost hd (h u e j) φ).trans
    (Real.exp_le_exp.mpr (le_add_of_nonneg_right hr))

lemma program_bounded {K : Type} [NormedField K] [IsUltrametricDist K]
    (φ : qbar →+* K) (q : ℕ) (sc : Script T F) (k : ℕ) (R : ℝ) :
    ∃ M : ℝ, ∀ u (z : T → K) (a : ℕ → K), ‖z‖ ≤ R → (∀ l, ‖a l‖ ≤ R) →
      ∀ i < sc.len, ∀ j x y,
        ‖coeff j (B.program φ u q z sc a k i x y)‖ ≤ M := by
  obtain ⟨d, U, -, -, h⟩ := B.program_cost q sc k
  have hR : R ≤ Real.exp (max 0 R) := by
    linarith [le_max_right 0 R, Real.add_one_le_exp (max 0 R)]
  exact ⟨_, fun u _ _ hz ha =>
    h φ u (le_max_left 0 R) (hz.trans hR) (fun l => (ha l).trans hR)⟩

end Block
end OAI.NumberTheory.Transcendence.MumfordTate.L
