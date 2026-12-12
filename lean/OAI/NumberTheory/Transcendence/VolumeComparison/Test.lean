module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Port
public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Budget
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.GeneratorVolume

/-!
# Row tests

Following *p-adic Schanuel* §8. A modem M (based register with legs on
the wall), nonempty finite set Y of flag sites (need not contain
all modem sites), row blocks Q and column blocks C. Each pivot is
the identity wire with flags, leading to one row block.

* `bands`, `stitch` (also apply separately)
* `Test`: series blocks, scores, pivot property
* `Test.Format`: format constant for this level
* `Test.run`: evaluated matrix and
* `Test.vol`: thermal volume
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Puiseux PeriodBounds Tensor

@[implicit_reducible]
def bands (M : PortLayout) (Y : Finset ℝ) (C : Type) [Fintype C] [Nonempty C] : PortLayout where
  port := (Y → C) × M.port
  net := (Layout.shared (fun y : Y => (y : ℝ)) C).prod M.net

section Flags

variable (M : PortLayout) (Y : Finset ℝ) {Q C : Type}
variable [Fintype C] [Nonempty C] {R : Type} [Zero R]

/-- Extend by zero off synchronous flags. -/
def stitch (B : Q → C → Matrix M.port M.port R) :
    Matrix (Q × M.port) (bands M Y C).port R :=
  Matrix.of fun x y =>
    Function.extend (fun c (_ : Y) => c) (fun c => B x.1 c x.2 y.2) 0 y.1

theorem stitch_sync (B : Q → C → Matrix M.port M.port R) (hy : Y.Nonempty)
    (x : Q × M.port) (c : C) (z : M.port) :
    stitch M Y B x ((fun _ => c), z) = B x.1 c x.2 z := by
  obtain ⟨y,hy⟩ := hy
  exact (show Function.Injective (fun c : C => fun _ : Y => c) from
    fun _ _ h => congrFun h ⟨y,hy⟩).extend_apply (fun c => B x.1 c x.2 z) 0 c

theorem stitch_off (B : Q → C → Matrix M.port M.port R) (x : Q × M.port)
    (y : (bands M Y C).port) (hne : ∀ c, y.1 ≠ fun _ => c) :
    stitch M Y B x y = 0 :=
  Function.extend_apply' (fun c => B x.1 c x.2 y.2) (fun _ => 0) y.1 (fun ⟨c,eq⟩ => hne c eq.symm)

theorem bands_rad_le (r : ℝ) (hr : M.rad ≤ r) (hy : ∀ y ∈ Y, |y| ≤ r) :
    (bands M Y C).rad ≤ r := by
  refine (PortLayout.rad_le_iff ..).mpr (fun y hyn => ?_)
  rcases (PortLayout.mem_sites ..).mp hyn with rfl|h
  · simpa using M.rad_nonneg.trans hr
  rcases Layout.supp_prod _ _ h with hw|hw
  · obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (Layout.supp_pi _ hw)
    exact hy y (by rw [show y = (a:ℝ) from Layout.supp_atom _ _ ha]; exact a.2)
  · exact (M.rad_le_iff r).mp hr y ((M.mem_sites y).mpr (.inr hw))

end Flags

open scoped Classical in
/-- A test consists of matrices, pivot and scores. Dimensions and flag
sites are parameters; arithmetic bounds imposed separately. -/
structure Test (M : PortLayout) (Y : Finset ℝ) (Q C J K : Type) [Field K] where
  nonempty : Y.Nonempty
  block : Q → C → Matrix M.port M.port (Puiseux J K)
  pivot : Q ↪ C
  pivoted : ∀ i j, block i (pivot j) = if i = j then 1 else 0
  score : C → ℝ

namespace Test

variable {M : PortLayout} {Y : Finset ℝ} {Q C J K : Type} [Field K]
variable (T : Test M Y Q C J K)

theorem pivoted' [DecidableEq Q] [DecidableEq M.port] (i j : Q) :
    T.block i (T.pivot j) = if i = j then 1 else 0 := by
  rw [T.pivoted]
  congr!

variable [Fintype C] [Nonempty C] [Fintype J]
variable {f : ValuationType}

/-- Thermal incarnation with local scalars. -/
def run (p : Port J K f) (w : C → ℂ) :=
  stitch M Y fun i c => w c • p.evalM (T.block i c)

/-- Independent rows, even at specializations.
No convergence needed here: the claim even survives assigning
arbitrary entries outside the pivot columns. -/
theorem surj [Fintype Q] (p : Port J K f) (w : C → ℂ) (hn : ∀ c, w c ≠ 0) :
    Surj (T.run p w) := by
  classical
  let y (z : Q × M.port) : (bands M Y C).port := ((fun _ => T.pivot z.1), z.2)
  have hz (x z : Q × M.port) :
      T.run p w x (y z) = if x = z then w (T.pivot z.1) else 0 := by
    unfold y
    rw [run, stitch_sync _ _ _ T.nonempty, T.pivoted']
    rcases x with ⟨i,a⟩
    rcases z with ⟨j,b⟩
    by_cases h : i = j
    · by_cases h' : a = b <;> simp [h,h',Port.evalM]
    · simp [h,Port.evalM]
  intro v
  refine ⟨∑ z, Pi.single (y z) (v z / w (T.pivot z.1)), ?_⟩
  ext x
  simp [Matrix.mulVec_sum, hz]
  exact mul_div_cancel₀ _ (hn _)

/-- Quantitative bounds for comparison with multiplier N. -/
structure Format (d : Level) (N : ℝ) : Prop where
  one : 1 ≤ N
  vars : Fintype.card J ≤ N
  cols : Fintype.card C ≤ N
  flags : Y.card ≤ N
  rad : M.rad ≤ (d.lam * d.k) * N
  flag_rad : ∀ y ∈ Y, |y| ≤ (d.lam * d.k) * N
  dim : d.lam ^ 2 * Real.log (Fintype.card M.port) ≤ (d.R / d.k) ^ 2 * N
  scores : ∀ c, |T.score c| ≤ d.R * N

/-- Also format, arithmetic side: depths, pole budget, blockwise
coefficient bounds (Full, i.e. with summed cost at infinity;
cf. `Puiseux.GrowthBudget.Holds.swell`). -/
structure Ready [NumberField K] (d : Level) (N : ℝ) {e : J → ℕ+}
    (S : J → ℝ) (s : GrowthBudget K e) : Prop extends T.Format d N where
  depth : ∀ j, 0 < S j
  pit : d.lam * s.pit S ≤ d.R * N
  full : ∀ i c, s.Full (T.block i c)

/-- Allowed rounding discrepancy of column scalars here. -/
structure Scored (f : ValuationType) (t ε : ℝ) (w : C → ℂ) : Prop where
  nonzero : ∀ c, w c ≠ 0
  bound : ∀ c, |t * Real.log (f.v (w c)) - T.score c| ≤ ε

variable [Fintype Q]

abbrev gen (p : Port J K f) (w : C → ℂ) (hn : ∀ c, w c ≠ 0) : Gen (Q × M.port) :=
  ⟨_, _, T.surj p w hn⟩

end Test

/-- Archimedean half-charge. -/
abbrev splash : ValuationType → ℝ → ℝ
  | .arch => fun t => t / 2
  | @ValuationType.frost _ _ => fun _ => 0

open scoped Classical in
/-- `Gen.fee`, `Gen.feeₚ` without surjectivity data. East side. -/
def water {X : Type} [Fintype X] (f : ValuationType) {t : ℝ} (P : f.Price t)
    (M : PortLayout) (T : Matrix X M.port ℂ) (h : ℝ) : ℝ :=
  Real.log (if _ : Nonempty X then f.cost P (M.scene (Side.east.hub h) X) (vec T)
    else 0)
    - (h + splash f t) * Real.log (Fintype.card X)

namespace Test

variable {M : PortLayout} {Y : Finset ℝ} {Q C J K : Type} [Field K]
variable [Fintype Q] [Fintype C] [Nonempty C] [Fintype J]
variable (T : Test M Y Q C J K) {t : ℝ} {f : ValuationType}

def fee (p : Port J K f) (w : C → ℂ) (P : f.Price t) :=
  water f P _ (T.run p w)

def vol (p : Port J K f) (w : C → ℂ) (P : f.Price t) : ℝ :=
  ⨅ h, T.fee p w P h

theorem fee_arch (p : Port J K .arch) (w : C → ℂ) (P : Thermal t) (hn) :
    T.fee p w P = (T.gen p w hn).fee ⟨t, P, .east⟩ := rfl

theorem vol_arch (p : Port J K .arch) (w : C → ℂ) (P : Thermal t) (hn) :
    T.vol p w P = (T.gen p w hn).vol ⟨t, P, .east⟩ := rfl

variable [PadicSchanuel.LocalWeights.HasFullValueGroup] {b : DenseValueField}

theorem fee_frost (p : Port J K (.frost b)) (w : C → ℂ) (P : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice ℂ t) (hn) :
    T.fee p w P = (T.gen p w hn).feeₚ ⟨t, P, .east⟩ := by
  funext h
  unfold fee water
  rw [splash, add_zero]
  rfl

theorem vol_frost (p : Port J K (.frost b)) (w : C → ℂ) (P : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice ℂ t) (hn) :
    T.vol p w P = (T.gen p w hn).volₚ ⟨t, P, .east⟩ := by
  simp only [vol, fee_frost T p w P hn]
  rfl

end Test

end OAI.NumberTheory.Transcendence.VolumeComparison
