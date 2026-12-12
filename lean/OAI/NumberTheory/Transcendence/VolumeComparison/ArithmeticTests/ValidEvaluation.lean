module

public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.OperandPairs
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.Evaluation
public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Budget

/-!
# From coefficient budgets to valid evaluations and norm bounds

*p-adic Schanuel* §8; *Arithmetic estimates* §§H9,13.
A `Promise` is a bound for any series matrix within the given budget.
In particular it certifies `Rated` for **all** gates under that
budget simultaneously. We give both a version for `Full` and one
for `Holds`.

At archimedean evaluations there is no extra geometric cost
under `Full`. Essentially one has already absorbed that cost in
arranging `Full` (e.g. by paying the geometric cost explicitly
with `swell`). So the final formula can depend quite simply on
the budget parameters after any preprocessing.

Credits also `VolumeComparison.Puiseux.Growth`; adapting `Guard.op_le`, `Guard.term_le` and
`Guard.absolute` (including copying code)
(cf. `FourierGates` for nonarchimedean).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice PeriodBounds Arith Real

variable {J K X Y : Type} [Field K] [Fintype J] [Fintype X] [Fintype Y]

namespace Port
variable {f : ValuationType} {p : Port J K f}

/-- All absolutely converging evaluations land in the subfield for this ValuationType. -/
def Sheltered (p : Port J K f) : Prop :=
  ∀ u : Puiseux J K, Puiseux.Absolute p.σ p.z u → f.down (Puiseux.eval p.σ p.z u) ∈ f.K

theorem sheltered_top (h : f.K = ⊤) : p.Sheltered := fun _ _ => by simp [h]

theorem sheltered_arch (p : Port J K .arch) : p.Sheltered :=
  sheltered_top rfl

omit [Fintype X] [Fintype Y] in
theorem Sheltered.clear (hp : p.Sheltered) {M : Matrix X Y (Puiseux J K)} (h : p.Absolute M) :
    p.Clear M := ⟨h, fun x y => hp _ (h x y)⟩

end Port

namespace Puiseux

variable {e : J → ℕ+} {m : J → ℤ} {v : Option Nat.Primes} {σ : K →+* completedAt v}
  {b t c : ℝ} {h r : J → ℝ} {M : Matrix X Y (Puiseux J K)}

theorem termM_le_fiberCost_mul {z : J → completedAt v} (hp : Pole m M)
    (hi : Inside e m r z) (hg : h ≤ r) (i) :
    opNorm v (termM v σ z M i) ≤ fiberCost e m v σ h M i * exp (depth e r m) := by
  rw [termM, opNorm_smul, mul_comm, fiberCost, mul_assoc, ← exp_add]
  by_cases hi' : coeffM M i = 0
  · simp [hi']
  refine mul_le_mul_of_nonneg_left ?_ (opNorm_nonneg ..)
  apply (norm_mon_le e hi.le_rad (fun j hj =>
    hi.eq_rad j (by have := hp i hi' j; simp at this; omega))).trans
  apply exp_le_exp.mpr
  have := depth_mono_left e hg (hp i hi')
  rw [depth_add_right e r] at this
  linarith

theorem Bulk.term_sum_arch (hb : Bulk e m v σ b h M) (hv : v = none) {z : J → completedAt v}
    (hp : Pole m M) (hi : Inside e m r z) (hg : h ≤ r) (s : Finset (J → ℤ)) :
    ∑ i ∈ s, opNorm v (termM v σ z M i) ≤ exp (b + depth e r m) := by
  rw [exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right (hb.range hv s) (exp_pos _).le)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => termM_le_fiberCost_mul hp hi hg i

theorem Bulk.absolute_arch (hb : Bulk e m v σ b h M) (hv : v = none)
    {z : J → completedAt v} (hp : Pole m M) (hi : Inside e m r z) (hg : h ≤ r) :
    AbsoluteM σ z M := by
  intro x y
  constructor
  · intro i him j hj
    have hm := pole_iff.mp hp x y i him j
    by_contra! hn
    have he := hi.eq_rad j (by simp at hm; omega)
    rw [hj, norm_zero] at he
    exact (rad_pos e r j).ne he
  · exact summable_of_sum_le (fun _ => norm_nonneg _) fun s =>
      le_trans (Finset.sum_le_sum fun i _ =>
        by rw [← termM_apply]; exact entry_le_opNorm ..)
        (hb.term_sum_arch hv hp hi hg s)

theorem Bulk.op_le_arch (hb : Bulk e m v σ b h M) (hv : v = none)
    {z : J → completedAt v} (hp : Pole m M) (hi : Inside e m r z) (hg : h ≤ r) :
    opNorm v (evalM σ z M) ≤ exp (b + depth e r m) :=
  le_of_tendsto (((continuous_opNorm v).tendsto _).comp
    (hb.absolute_arch hv hp hi hg).hasSum) (Filter.Eventually.of_forall fun s =>
      (opNorm_sum_le ..).trans (hb.term_sum_arch hv hp hi hg s))

theorem Bulk.op_le (hb : Bulk e m v σ b h M) {z : J → completedAt v}
    (hp : Pole m M) (hi : Inside e m r z) (hg : ∀ j, h j < r j) :
    opNorm v (evalM σ z M) ≤ exp (b + depth e r m) := by
  by_cases hv : v = none
  · exact hb.op_le_arch hv hp hi fun j => (hg j).le
  simpa [hv] using hb.guard.op_le hp hi hg

theorem Bulk.metered_arch {p : Port J K .arch} (hb : Bulk e m none p.σ b h M) (hp : Pole m M)
    (hi : Inside e m r p.z) (hg : h ≤ r)
    (ht : 0 < t) (hc : t * (b + depth e r m) ≤ c) :
    p.Metered t c M := by
  classical
  refine ⟨p.sheltered_arch.clear (hb.absolute_arch rfl hp hi hg), ValuationType.on_arch.mpr ?_⟩
  exact (hb.op_le_arch rfl hp hi hg).trans
    (exp_le_exp.mpr ((le_div_iff₀' ht).mpr hc))

theorem Guard.metered_arch {p : Port J K .arch} (hb : Guard e m none p.σ b h M) (hp : Pole m M)
    (hi : Inside e m r p.z) (hg : ∀ j, h j < r j)
    (ht : 0 < t) (hc : t * (b + depth e r m + geo e (r-h)) ≤ c) :
    p.Metered t c M := by
  classical
  refine ⟨p.sheltered_arch.clear (hb.absolute hp hi hg), ValuationType.on_arch.mpr ?_⟩
  exact (hb.op_le hp hi hg).trans
    (exp_le_exp.mpr ((le_div_iff₀' ht).mpr hc))

theorem Guard.metered_frost [PadicSchanuel.LocalWeights.HasFullValueGroup] {box : DenseValueField} [CompleteSpace (ValuationType.frost box).Top]
    {p : Port J K (.frost box)} (hb : Guard e m v σ b h M) (hp : Pole m M)
    (cover : p.Sheltered) (compat : ∀ a, ‖p.σ a‖ = ‖σ a‖)
    (hi : Inside e m r p.z) (hg : ∀ j, h j < r j)
    (ht : 0 < t) (hc : t * (b + depth e r m) ≤ c) :
    p.Metered t c M := by
  let : IsUltrametricDist (ValuationType.frost box).Top :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (fun _ _ => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ultrametric (F := ℂ) _ _)
  refine ⟨cover.clear (hb.absolute_ext hp hi hg compat), (exp_pos _).le, fun x y => ?_⟩
  exact (hb.entry_le_ext hp hi hg compat x y).trans
    (exp_le_exp.mpr ((le_div_iff₀' ht).mpr hc))

namespace GrowthBudget
variable [NumberField K] {f : ValuationType} {p : Port J K f} {s : GrowthBudget K e}

/-- A uniform promise about evaluated costs of series within budget. -/
def Promise (s : GrowthBudget K e) (p : Port J K f) (t c : ℝ) : Prop :=
  ∀ ⦃X Y : Type⦄ [Fintype X] [Fintype Y] {M : Matrix X Y (Puiseux J K)},
    s.Full M → p.Metered t c M

def RawPromise (s : GrowthBudget K e) (p : Port J K f) (t c : ℝ) : Prop :=
  ∀ ⦃X Y : Type⦄ [Fintype X] [Fintype Y] {M : Matrix X Y (Puiseux J K)},
    s.Holds M → p.Metered t c M

lemma RawPromise.promise (h : s.RawPromise p t c) : s.Promise p t c :=
  fun _ _ _ _ _ u => h u.holds

lemma Promise.refund (h : s.swell.Promise p t c) : s.RawPromise p t c :=
  fun _ _ _ _ _ u => h u.swell

lemma Promise.mono (h : s.Promise p t c) (ht : 0 < t) {d : ℝ} (le : c ≤ d) :
    s.Promise p t d :=
  fun _ _ _ _ _ u => (h u).mono ht le

lemma Promise.restrict (h : s.Promise p t c) {s' : GrowthBudget K e} (le : s' ≤ s) :
    s'.Promise p t c :=
  fun _ _ _ _ _ u => h (u.up le)

lemma Promise.rated [DecidableEq X] (h : s.Promise p t c)
    {A : Air J K X} (u : s.Carries A) :
    p.Rated t c A := ⟨h u.1, h u.2⟩

lemma RawPromise.mono (h : s.RawPromise p t c) (ht : 0 < t) {d : ℝ} (le : c ≤ d) :
    s.RawPromise p t d :=
  fun _ _ _ _ _ u => (h u).mono ht le

lemma RawPromise.restrict (h : s.RawPromise p t c) {s' : GrowthBudget K e} (le : s' ≤ s) :
    s'.RawPromise p t c :=
  fun _ _ _ _ _ u => h (u.up le)

lemma RawPromise.rated [DecidableEq X] (h : s.RawPromise p t c)
    {A : Air J K X} (u : s.ProfileBounds A) :
    p.Rated t c A := ⟨h u.1, h u.2⟩

lemma Promise.arch {p : Port J K .arch} (hi : Inside e s.m r p.z)
    (hg : s.h none p.σ ≤ r) (ht : 0 < t)
    (hc : t * (s.b none p.σ + s.pit r) ≤ c) :
    s.Promise p t c :=
  fun _ _ _ _ _ u => (u.bulk _ _).metered_arch u.pole hi hg ht hc

lemma RawPromise.arch {p : Port J K .arch} (hi : Inside e s.m r p.z)
    (hg : ∀ j, s.h none p.σ j < r j) (ht : 0 < t)
    (hc : t * (s.b none p.σ + s.pit r + geo e (r - s.h none p.σ)) ≤ c) :
    s.RawPromise p t c :=
  fun _ _ _ _ _ u => (u.guard _ _).metered_arch u.pole hi hg ht hc

lemma RawPromise.frost [PadicSchanuel.LocalWeights.HasFullValueGroup] {box : DenseValueField} [CompleteSpace (ValuationType.frost box).Top]
    {p : Port J K (.frost box)} (cover : p.Sheltered)
    (compat : ∀ a, ‖p.σ a‖ = ‖σ a‖)
    (hi : Inside e s.m r p.z) (hg : ∀ j, s.h v σ j < r j)
    (ht : 0 < t) (hc : t * (s.b v σ + s.pit r) ≤ c) :
    s.RawPromise p t c :=
  fun _ _ _ _ _ u => (u.guard v σ).metered_frost u.pole cover compat hi hg ht hc

end GrowthBudget
end Puiseux

open Matrix

variable {I L : Type} [Fintype I] [Field L] {f : ValuationType} {t c : ℝ}

namespace Port

/-- Compatibility of evaluations under e.g., renaming. -/
structure Align (p : Port I L f) (q : Port J K f) (φ : Puiseux I L →+* Puiseux J K) : Prop where
  abs_iff (u) : Puiseux.Absolute q.σ q.z (φ u) ↔ Puiseux.Absolute p.σ p.z u
  eval (u) : Puiseux.eval q.σ q.z (φ u) = Puiseux.eval p.σ p.z u

namespace Align

variable {p : Port I L f} {q : Port J K f} {φ : Puiseux I L →+* Puiseux J K} (a : p.Align q φ)

lemma refl (p : Port I L f) : p.Align p (RingHom.id _) :=
  ⟨fun _ => Iff.rfl, fun _ => rfl⟩

include a

lemma trans {J' K' : Type} [Fintype J'] [Field K'] {q' : Port J' K' f}
    {ψ : Puiseux J K →+* Puiseux J' K'} (b : q.Align q' ψ) : p.Align q' (ψ.comp φ) :=
  ⟨fun u => (b.abs_iff _).trans (a.abs_iff u), fun u => (b.eval _).trans (a.eval u)⟩

lemma sheltered (h : q.Sheltered) : p.Sheltered :=
  fun u hu => by rw [← a.eval]; exact h _ ((a.abs_iff _).mpr hu)

variable (M : Matrix X Y (Puiseux I L))

section
omit [Fintype X] [Fintype Y]

lemma absolute : q.Absolute (M.map φ) ↔ p.Absolute M :=
  forall_congr' fun _ => forall_congr' fun _ => a.abs_iff _

lemma evalM : q.evalM (M.map φ) = p.evalM M :=
  Matrix.ext fun _ _ => congrArg _ (a.eval _)

lemma clear : q.Clear (M.map φ) ↔ p.Clear M := by
  constructor
  · exact fun h => ⟨(a.absolute M).mp h.abs, (a.evalM M) ▸ h.field⟩
  · exact fun h => ⟨(a.absolute M).mpr h.abs, by rw [a.evalM]; exact h.field⟩

end

lemma metered : q.Metered t c (M.map φ) ↔ p.Metered t c M := by
  constructor
  · exact fun h => ⟨(a.clear M).mp h.toClear, (a.evalM M) ▸ h.cost⟩
  · exact fun h => ⟨(a.clear M).mpr h.toClear, by rw [a.evalM]; exact h.cost⟩

variable [DecidableEq X] (A : Air I L X)

lemma qualified : q.Qualified (GeneralLinearGroup.map φ A) ↔ p.Qualified A :=
  and_congr (a.clear _) (a.clear _)

lemma rated : q.Rated t c (GeneralLinearGroup.map φ A) ↔ p.Rated t c A :=
  and_congr (a.metered _) (a.metered _)

lemma traces (B) : q.Traces (GeneralLinearGroup.map φ A) B ↔ p.Traces A B :=
  and_congr (a.qualified _) (and_congr (congrArg (Eq B.val) (a.evalM _)).to_iff
    (congrArg (Eq (B⁻¹).val) (a.evalM _)).to_iff)

end Align
end Port

lemma pilot_via {ι : Type} {m : ValuedScale ι} {p : ι → Port I L m.fire} {q : ι → Port J K m.fire}
    {φ : Puiseux I L →+* Puiseux J K} (a : ∀ i, (p i).Align (q i) φ)
    {W : OAI.NumberTheory.Transcendence.Schanuel.Presentation.Reg ι} (A : Fleet I L W) :
    pilot m q W (Fleet.via φ W A) = pilot m p W A :=
  pilot_congr (fun i => (a i).evalM _) (fun i => (a i).evalM _)

namespace Race

variable [NumberField K] {r : Race I J K} {φ : Puiseux I K →+* Puiseux J K} {b : ℕ}
  {e : J → ℕ+} {s : Puiseux.GrowthBudget K e} {p : Port I K f} {q : Port J K f}

lemma Carries.rated (h : r.Carries φ b s) (a : p.Align q φ) (g : s.Promise q t c) :
    r.Rated b p q t c :=
  ⟨h.1.imp (fun _ _ u => (a.rated _).mp (g.rated u)),
    AllFinal.imp h.2 (fun _ _ u => g.rated u)⟩

lemma ProfileBounds.rated (h : r.ProfileBounds φ b s) (a : p.Align q φ) (g : s.RawPromise q t c) :
    r.Rated b p q t c :=
  ⟨h.1.imp (fun _ _ u => (a.rated _).mp (g.rated u)),
    AllFinal.imp h.2 (fun _ _ u => g.rated u)⟩

end Race
end OAI.NumberTheory.Transcendence.VolumeComparison
