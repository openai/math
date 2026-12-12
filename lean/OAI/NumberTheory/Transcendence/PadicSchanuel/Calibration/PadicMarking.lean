module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.SpecializationData
import OAI.FieldTheory.RootsOfUnity

/-!
# Differences of p-adic root markings

The difference of two root choices varies only in the packet coordinates.
Reducing the difference to the packet modulus recovers its prescribed digit.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
open OAI.NumberTheory.Transcendence.Schanuel ThermalPrice UltrametricAbsoluteValue Filter

section Offset

variable {I : Type} {p n L : ℕ} [Fact p.Prime]
variable {C : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet C z t tc L} {B : Base P}
variable {A : Preset B} {i : I}

section
variable {N : ℕ} (M : Marks A i N)

/-- Local marking change. It is important to have a prescription depending
only on embedding and macro-index, since arc permutations will read it. -/
private def markingDifference (v : AbsoluteValue ℂ ℝ) (σ : ℂ →+* ℂ) : ThetaLimit n → ZMod N
  | .x j => OAI.FieldTheory.rootOffset N (σ M.ζ) (σ (M.r (.x j))) (Radicals.branchRoot N v (σ (P.b i j) - 1))
  | _ => 0

private lemma support (v) (σ) (q) (hq : ∀ j, q ≠ .x j) : markingDifference M v σ q = 0 := by
  cases q
  case x j => exact (hq j rfl).elim
  all_goals rfl

variable [NeZero N]

private lemma eq_markingDifference_pow_mul {S : Shot} {s}
    (h : Ready A i N S s) (hy : S.y = S.σ (M.r .t)) (q) :
    M.root true S q =
      S.σ M.ζ ^ (markingDifference M S.v.abv S.σ q).val * M.root false S q := by
  cases q with
  | x j =>
    have rise : B.rise i N S j = S.σ (P.b i j) - 1 := by
      rw [Base.rise, hy, ← map_pow, M.r_pow, Preset.raw, Polynomial.eval₂_at_apply, B.eval_tc]
    rw [markingDifference, ← rise]
    apply OAI.FieldTheory.eq_rootOffset_pow_mul (M.ζ_prim.map_of_injective S.σ.injective) ((h.good M false).ne (.x j))
    rw [h.root, h.root]
    simp [Preset.center, rise, Preset.raw]
  | t => simpa [markingDifference, Marks.root] using hy
  | _ => simp [markingDifference, Marks.root]

end

/-- Comparing two near representatives after shortening. -/
private lemma eq_mod_of_near_pow {v : AbsoluteValue ℂ ℝ} (hv : IsNonarchimedean v)
    {K N : ℕ} [NeZero N] (div : K ∣ N)
    (hvN : v N = 1)
    {ζ x : ℂ} (hζ : IsPrimitiveRoot ζ K) (d : ZMod N) (b : ℕ)
    (near : v (ζ ^ d.val * x - 1) < 1)
    (near' : v (x / ζ ^ b - 1) < 1) :
    ((-d).val : ZMod K) = (b : ZMod K) := by
  have neK := ne_zero_of_dvd_ne_zero (NeZero.ne N) div
  have rot := (hζ.pow_eq_one_iff_dvd _).mpr div
  have eq : ζ ^ d.val * x = x / ζ ^ b :=
    Radicals.near_pow_inj hv hvN near near' (by
      rw [mul_pow, div_pow, pow_right_comm ζ _ N, pow_right_comm ζ b N, rot]
      simp)
  have xn : x ≠ 0 := by rintro rfl; simp [v.map_neg] at near
  have pow : ζ ^ (d.val + b) = 1 := by
    apply mul_right_cancel₀ xn
    rw [pow_add, mul_right_comm, eq, div_mul_cancel₀ _ (pow_ne_zero _ (hζ.ne_zero neK)), one_mul]
  have zero : ((d.val + b : ℕ) : ZMod K) = 0 :=
    (ZMod.natCast_eq_zero_iff ..).mpr (hζ.dvd_of_pow_eq_one _ pow)
  rw [← ZMod.cast_eq_val, ZMod.cast_neg div, ZMod.cast_eq_val, neg_eq_iff_add_eq_zero]
  rwa [Nat.cast_add] at zero

private lemma markingDifference_mod_eq_digit [Fact L.Prime] {w : ℕ} (M : Marks A i (L ^ w)) (hm : Towers M)
    {S : Shot} {s} (h : Ready A i (L ^ w) S s) (hy : S.y = S.σ (M.r .t))
    (hv : IsNonarchimedean S.v.abv) (a : Fin P.h → ℕ)
    {σ : ProductFormula.PadicAlgEquiv p} (paid : σ ∈ P.bag i a) (place : S.place = ProductFormula.padicPlace σ) (j) :
    ((-(markingDifference M S.v.abv S.σ (.x (.inl (P.sel j))))).val : ZMod (L ^ P.m i)) =
      ((P.u i * a j : ℕ) : ZMod (L ^ P.m i)) := by
  have tame := (h.tame.resolve_left (Radicals.not_arch hv)).2
  apply eq_mod_of_near_pow hv (pow_dvd_pow L hm.le) tame
    ((P.ζ_prim i).map_of_injective S.σ.injective) (x := S.σ (P.r i j))
  · rw [← hm.r, ← hm.ζ, map_pow, map_pow, pow_right_comm, ← mul_pow]
    apply Radicals.near_pow hv
    have hnear := (h.branch M (.inl (P.sel j))).finite hv
    rw [eq_markingDifference_pow_mul M h hy] at hnear
    exact hnear
  · rw [← map_pow, ← map_div₀, ← map_one S.σ, ← map_sub, S.map_abv, place]
    change ‖σ _‖ < 1
    rw [map_sub, map_one, map_div₀, map_pow]
    exact paid.2.2 j

end Offset

variable {p n L : ℕ} [Fact p.Prime] [StateSpace.Facts] [HasFullValueGroup]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L} {B : Base P} {d : ℕ}
variable {A : Preset B} {s : MeasurementStage (P.job d)} {u : LocalPriceExtension p}
variable [Fact L.Prime] (b : MarkedCover A s u) (α : (P.job d).P)

public lemma MarkedCover.shifts :
    ∃ shift : ∀ i, ThetaLimit n → MatrixModels.R L (s.band i),
      (∀ i q, (∀ j, q ≠ .x j) → shift i q = 0) ∧
      (∀ᶠ i in s.f.V, ∀ᶠ k in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud, ∀ q, let m := s.f.n i
        let S := (b.charge α).shot true i k
        (b.mark m).root true S q =
          (S.σ (b.mark m).ζ) ^ (shift i q).val * (b.mark m).root false S q) ∧
      (∀ᶠ i in s.f.V, ∀ j, let m := s.f.n i
        ((-(shift i (.x (.inl (P.sel j))))).val : ZMod (L ^ P.m m)) =
          (P.u m : ZMod (L ^ P.m m)) * (MomentPacking.samplePoints _ _ α j : ZMod (L ^ P.m m))) ∧
      ∃ δ : ∀ m, ProductFormula.PadicAlgEquiv p → ThetaLimit n → MatrixModels.R L (s.bits m),
        ∀ᶠ i in s.f.V, ∀ᶠ k in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud,
          shift i = δ (s.f.n i) ((b.charge α).lamp.σ i k) := by
  let δ (m : ℕ) (σ : ProductFormula.PadicAlgEquiv p) := markingDifference (b.mark m) ν (u.emb σ)
  have ex (i : s.f.I) : ∃ d : ThetaLimit n → MatrixModels.R L (s.band i), ∀ᶠ k in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud,
      d = δ (s.f.n i) ((b.charge α).lamp.σ i k) :=
    Ultrafilter.eventually_exists_iff.mp (.of_forall fun _ => ⟨_, rfl⟩)
  choose shift adapts using ex
  refine ⟨shift, ?_, ?_, ?_, δ, .of_forall adapts⟩
  · intro i q hq
    obtain ⟨k, hk⟩ := (adapts i).exists
    rw [hk]
    exact support _ _ _ _ hq
  · filter_upwards [b.loc α] with i hi
    filter_upwards [adapts i] with k hk q
    rw [hk]
    exact eq_markingDifference_pow_mul _ (hi k true) (b.shifted α i k) q
  · filter_upwards [b.loc α, s.f.eventually b.towers] with i hi tw j
    obtain ⟨k, hk⟩ := (adapts i).exists
    dsimp only
    rw [hk]
    have sh := markingDifference_mod_eq_digit _ tw (hi k true) (b.shifted α i k) LocalWeights.valuationPlace.nonarch _ (b.paid α i k) rfl j
    rw [Nat.cast_mul, Packet.digit, ZMod.natCast_zmod_val] at sh
    exact sh

end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
