/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Cabinet.Box
public import OAI.NumberTheory.RankCircuits.MW.Stage.Tariff
public import OAI.NumberTheory.RankCircuits.Spectral.Price

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Cabinet

open Square NSA Growth
open scoped Igneous

set_option synthInstance.maxSize 4096

variable (C : Cabinet)

open Tariff

def Quiet (g : Scale) (x : C.Line) := ∀ i, g.Mod (logHt (x i) / C.n)

abbrev Soft := C.Quiet C.u

/-- A common adelic price bound. -/
@[internal] def Sign (D : Tariff C.k) (x : C.Line) := ∀ i, D.Cost (x i)

@[trop_unfold] def Clear (x : C.Line) := C.u.Mod (C.z.price (C.mat x))

variable {C} {g g' : Scale} {x y : C.Line}

theorem Quiet.bound (hx : C.Quiet g x) :
    ∃ H : ℝˢ, g.Mod (H / C.n) ∧ ∀ i, logHt (x i) ≤ H := by
  obtain ⟨i,h⟩ : ∃ i, ∀ j, logHt (x j) ≤ logHt (x i) := by
    have a := C.seats; have b := C.stock
    standardize with a b
    exact Finite.exists_max _
  exact ⟨_,hx i,h⟩

theorem quiet_of_bound {H : ℝˢ} (m : g.Mod (H / C.n)) (h : ∀ i, logHt (x i) ≤ H) :
    C.Quiet g x := by intro i; trop [logHt_nn (x i), h i]

theorem Sign.quiet {D} (s : C.Sign D x) (m : g.Mod (D.posD.deg / C.n)) : C.Quiet g x :=
  quiet_of_bound m (fun i => (s i).ht)

theorem Quiet.mono (hx : C.Quiet g x) (e : g ≤ g') : C.Quiet g' x := by intro i; trop [hx i]


theorem Quiet.mul (hx : C.Quiet g x) (hy : C.Quiet g y) : C.Quiet g (x*y) := by
  intro i
  rw [show (x*y) i = x i * y i by standardize; rfl]
  trop [logHt_mul (x i) (y i), logHt_nn (x i * y i),hx i,hy i]

theorem Quiet.inv (hx : C.Quiet g x) : C.Quiet g x⁻¹ := by
  intro i
  rw [show (x⁻¹) i = (x i)⁻¹ by standardize; rfl,logHt_inv]
  exact hx i

theorem Quiet.div (hx : C.Quiet g x) (hy : C.Quiet g y) : C.Quiet g (x/y) := by
  rw [show x/y = x*y⁻¹ by standardize; rw [div_eq_mul_inv]]
  exact hx.mul hy.inv

theorem Quiet.neg (hx : C.Quiet g x) : C.Quiet g (-x) := by
  intro i; rw [show logHt ((-x) i) = logHt (x i) by standardize; simp]; exact hx i

theorem Quiet.add (hx : C.Quiet g x) (hy : C.Quiet g y) : C.Quiet g (x+y) := by
  intro i
  have h : logHt ((x+y) i) ≤ logHt (x i) + logHt (y i) + std (Real.log 2) := by
    standardize; exact ht_add_le ..
  trop [hx i,hy i,logHt_nn ((x+y) i)]

theorem Quiet.sub (hx : C.Quiet g x) (hy : C.Quiet g y) : C.Quiet g (x-y) := by
  rw [show x-y = x + -y by standardize; rw [sub_eq_add_neg]]
  exact hx.add hy.neg


theorem Quiet.pow (hx : C.Quiet g x) {n : ℕˢ} (hn : g.Mod n) : C.Quiet g (x^n) := by
  intro i
  rw [show logHt ((x^n) i) = n * logHt (x i) by standardize; simp]
  trop [hx i]

variable (C)

theorem quiet_zero : C.Quiet g 0 := by
  intro i; rw [show logHt ((0 : C.Line) i) = 0 by standardize; simp]; trop

theorem quiet_one : C.Quiet g 1 := by
  intro i; rw [show logHt ((1 : C.Line) i) = 0 by standardize; simp]; trop

theorem quiet_const {a} (h : g.Mod (logHt a / C.n)) : C.Quiet g (C.const a) := by
  intro i; rw [show C.const a i = a by standardize; rfl]; exact h

theorem hurdle_tiny : C.G.Tiny (hurdle C.k / C.n) := by
  rw [show hurdle C.k = 100*(1+hlog C.z.k.dg)^2 + C.z.k.rd by standardize; rfl]
  trop [C.z.fits.log_dg,C.z.fits.rd]

theorem clear_one : C.Clear 1 := by unfold Clear; rw [mat_one]; trop

variable {C}

theorem Clear.mul (hx : C.Clear x) (hy : C.Clear y) : C.Clear (x*y) := by
  unfold Clear at *
  rw [mat_mul]; trop

theorem Clear.add (hx : C.Clear x) (hy : C.Clear y) : C.Clear (x+y) := by
  unfold Clear at *
  rw [mat_add]; trop


attribute [local instance] Fintype.ofFinite

variable {D : Tariff C.k}

/-- Spectral clearing bound in station units. -/
theorem Sign.price (h : C.Sign D x) (n : 0 ≤ D) :
    C.z.price (C.mat x) ≤ₐ[C.G.v] D.deg / C.n := by
  have b : NF.price (C.mat x) ≤ D.deg + hurdle C.k + 2*hlog (den C.rack) := by
    standardize with h n
    classical
    exact Spectral.Spectrum.price_bound _ _ _ n h
  replace b := div_le_div_of_nonneg_right b (by trop : (0:ℝˢ) ≤ C.n)
  rw [add_div, add_div, mul_div_assoc] at b
  unfold Params.price
  trop [C.hurdle_tiny,C.loss]

theorem Sign.clear (h : C.Sign D x) (m : C.u.Mod (D.posD.deg / C.n)) : C.Clear x := by
  have : C.Sign D.posD x := fun i => (h i).mono D.le_posD
  unfold Clear
  trop [this.price D.posD_nn]

theorem clear_const (C : Cabinet) {a} (h : C.u.Mod (logHt a / C.n)) :
    C.Clear (C.const a) := by
  apply Sign.clear (D:=prin a)
  · standardize; exact fun _ => Divisor.cost_prin _
  rw [show (prin a).posD.deg = logHt a by standardize; exact (Divisor.ht_eq _).symm]
  exact h

section
variable {K : Type} [Field K] [NumberField K]

open Classical Divisor in
def parts (x : K) : K := Classical.epsilon fun a =>
  a ≠ 0 ∧ (Divisor.arch (ht x + adelicCost K) - bill x).Cost a

open Divisor in
private theorem parts_spec [PlaceAPI] (x : K) {t : ℝ} (h : ht x ≤ t) :
    let d := Divisor.arch (t + adelicCost K)
    parts x ≠ 0 ∧ d.Cost (parts x) ∧ d.Cost (parts x * x) := by
  have p : parts x ≠ 0 ∧ (Divisor.arch (ht x + adelicCost K) - bill x).Cost (parts x) :=
    Classical.epsilon_spec (Divisor.small _ (by simp [← Divisor.ht_eq]))
  have m := Divisor.arch_mono (K:=K) (show ht x + adelicCost K ≤ _ from add_le_add_left h _)
  exact ⟨p.1,p.2.mono ((sub_le_self _ (bill_nonneg x)).trans m),
    (p.2.mul (cost_bill x)).mono (by simpa using m)⟩
end

@[internal] def mask (C : Cabinet) (x : C.Line) : C.Line := ★(fun i => parts (x i))

structure Reads (C : Cabinet) (x a : C.Line) : Prop where
  bright : C.Bright a
  den : C.Clear a
  num : C.Clear (a*x)

theorem Quiet.reads [PlaceAPI] (s : C.Soft x) : C.Reads x (C.mask x) := by
  obtain ⟨H,m,h⟩ := s.bound
  let D : Tariff C.k := arch (H + hurdle C.k)
  have p : C.Bright (C.mask x) ∧ C.Sign D (C.mask x) ∧ C.Sign D (C.mask x * x) := by
    unfold D
    standardize with h
    exact ⟨fun i => (parts_spec _ (h i)).1,fun i => (parts_spec _ (h i)).2.1,
      fun i => (parts_spec _ (h i)).2.2⟩
  have r : D.posD.deg = max (H+hurdle C.k) 0 := by
    rcases le_total 0 (H+hurdle C.k) with n|n
    · rw [max_eq_left n,posD_eq (arch_nn n),deg_arch]
    · have : D ≤ 0 := by rw [← arch_zero]; exact arch_mono n
      rw [max_eq_right n, (posD_le this le_rfl).antisymm D.posD_nn, deg_zero]
  have : C.u.Mod (D.posD.deg / C.n) := by rw [r]; trop [C.hurdle_tiny]
  exact ⟨p.1,p.2.1.clear this,p.2.2.clear this⟩
