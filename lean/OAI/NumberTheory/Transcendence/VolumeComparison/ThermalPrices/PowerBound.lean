module

public import OAI.NumberTheory.Transcendence.VolumeComparison.ThermalPrices.Stretch
public import OAI.NumberTheory.Transcendence.VolumeComparison.ThermalPrices.Cost
public import OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker

/-!
# Powered berth

Repeated modem, space and support. For homogeneous families.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor PeriodBounds PeriodBounds.ExactCosts

open MatrixApprox

variable (I : Type) [Fintype I] [DecidableEq I]

@[implicit_reducible]
def amp (M : PortLayout) : PortLayout where
  port := I → M.port
  net := Layout.pi (fun _ => M.net)

theorem breadth_pi (X : Type) [Fintype X] :
    breadth (I → X) = Fintype.card I * breadth X := by
  simp [breadth]

theorem breadth_amp (M : PortLayout) : breadth (amp I M).port =
    Fintype.card I * breadth M.port := breadth_pi ..

variable (M : PortLayout)

theorem amp_sites : (amp I M).sites ⊆ M.sites := by
  intro y hy
  apply (M.mem_sites _).mpr
  rcases ((amp I M).mem_sites _).mp hy with h|h
  · exact .inl h
  obtain ⟨_,hi⟩ := Set.mem_iUnion.mp (Layout.supp_pi _ h)
  exact .inr hi

theorem amp_rad : (amp I M).rad ≤ M.rad :=
  ((amp I M).rad_le_iff _).mpr fun _ hy => M.le_rad (amp_sites I M hy)

theorem swell_amp {R : ℝ} (hR : 0 < R) : swell (amp I M) R ≤ swell M R := by
  unfold swell
  have := (amp I M).rad_nonneg
  gcongr
  exact amp_rad ..

abbrev shuffle (X : Type) : (I → X) × (amp I M).port ≃ (I → X × M.port) :=
  (Equiv.arrowProdEquivProdArrow ..).symm

theorem amp_local (X : Type) (h : ℝ) :
    (berth (amp I M) (I → X) h).Local
      (Layout.pi (fun _ => berth M X h)) (shuffle I M X) := by
  rintro s a b ⟨hr,hc⟩ i
  rw [show (amp I M).bank = Layout.pi (fun _ => M.bank) from Layout.map_pi ..] at hc
  exact ⟨fun e => congrFun (hr e) i, hc i⟩

variable {I} {X : Type}

open scoped Classical in
def docks (h : ℝ) : Finset Plane :=
  insert (Side.east.hub h) (M.sites.image wall)

theorem docks_nonempty (h : ℝ) : (docks M h).Nonempty := Finset.insert_nonempty ..

theorem docks_amp (h : ℝ) :
    (berth (amp I M) (I → X) h).supp ⊆ docks M h := by
  refine (PortLayout.scene_supp ..).trans (Finset.coe_subset.mpr ?_)
  exact Finset.insert_subset_insert _ (Finset.image_subset_image (amp_sites I M))

variable [Fintype X] [Nonempty X]

theorem amp_cold {F : Type} [Field F] (B : ConicProfile F) (h : ℝ)
    (x : (I → X × M.port) → F) :
    B.log (berth (amp I M) (I → X) h) (x ∘ shuffle I M X) =
      B.log (Layout.pi (fun _ => berth M X h)) x :=
  congrArg Real.log (B.z.equiv _ (amp_local I M X h) (fun _ => rfl))

theorem water_amp (f : ValuationType) {t} (P : f.Price t) (h : ℝ)
    (T : I → Matrix X M.port ℂ) (hne : ∀ i, vec (T i) ≠ 0) :
    water f P (amp I M) (piKronecker T) h = ∑ i, water f P M (T i) h := by
  simp only [water_eq, Finset.sum_sub_distrib]
  rw [show vec (piKronecker T) = tpi (fun i => vec (T i)) ∘ shuffle I M X from rfl,
    cost_equiv f P (amp_local I M X h),
    cost_log_prod f P _ hne, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, breadth_pi]
  ring

omit [Fintype X] [Nonempty X] [DecidableEq I] in
theorem amp_vec_ne {Y : Type} {T : I → Matrix X Y ℂ} (hne : ∀ i, vec (T i) ≠ 0) :
    vec (piKronecker T) ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.mp (hne i)
  exact Function.ne_iff.mpr ⟨(fun i => (x i).1, fun i => (x i).2),
    Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)⟩

end OAI.NumberTheory.Transcendence.VolumeComparison
