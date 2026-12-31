module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oath
public import OAI.NumberTheory.Langlands.LatticeModifications.Throne

/-! Privilege of any approved crown to offer a worthy table. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

open Supply AG

section

variable {l : S.Scope p} {I : Type}
variable [Fintype I] [DecidableEq I]
variable {g : Rise l I} {D : Diadem g} (k : Crown D)

namespace Rise.Dye.Valid

variable {O : Layer (g.shape g.base)} {Y : Farm O} {d : g.Dye Y}
  {σ : Type}

/-- Turn a bright painting into a healthy counter, when access holds.
The unary application has `σ` a face. -/
theorem healthy (h : d.Valid) (day : Y.Day (g.shape g.base).dim)
    (access : ∀ ⦃x⦄, g.Bright x → ∃ v, d.price x - Y.cl v ∈ Y.special.gd.positive)
    (paint : (σ → ℝ) →ₗ[ℝ] g.Palette)
    (hn : Nonempty σ) (hp : ∀ w, 0 < w → g.Bright (paint w)) :
    (Counter.mk O Y (d.price.comp paint)).Healthy where
  nonempty := hn
  good := day.good
  rows := day.rows
  weak {w} hw := by
    rcases hw.eq_or_lt with rfl|hw
    · rw [map_zero]; exact zero_mem _
    · exact h.weak (hp _ hw)
  access := access (hp 1 zero_lt_one)

end Rise.Dye.Valid

namespace Crown

variable {σ : Type}

theorem healthy (paint : (σ → ℝ) →ₗ[ℝ] g.Palette)
    (hn : Nonempty σ) (hp : ∀ w, 0 < w → g.Bright (paint w))
    (X) (h : k.on X) :
    ((k.chart paint).q X).Healthy := by
  change (Counter.mk _ X.farm ((k.rate X).comp paint)).Healthy
  rw [k.rate_on X h]
  exact (k.valid X h).healthy (k.day X) (fun _ => k.access X h) paint hn hp

variable {τ : Type} (w : g.Wheel σ) (paint : (τ → ℝ) →ₗ[ℝ] σ → ℝ)

abbrev charts := k.chart (g.split.comp (w.toLinearMap.comp paint))

abbrev prices (X) : (k.O w).Prices ((k.charts w paint).q X) where
  pigment := paint
  read := k.bill X
  depth := D.A.depth

open Pillar.Orchard in
theorem tiler [Bunker.EstateAPI l.ground] [Finite σ] [Finite τ]
    (X) (h : k.on X) : (k.prices w paint X).Tiler := by
  change Prices.Tiler (O := k.O w)
    (Q := Counter.mk _ X.farm
      ((k.rate X).comp (g.split.comp (w.toLinearMap.comp paint))))
    ⟨paint,k.bill X,D.A.depth⟩
  rw [k.rate_on X h, k.bill_on X h]
  exact (k.estate_sound w).tiler k.paid (k.row X h) paint

end Crown

end

variable {l : S.Scope p} {g : Rise l Unit} {D : Diadem g} (k : Crown D)

theorem Rise.bright_brackets (g : Rise l Unit) (z)
    {f : Face} {paint} (h : (g.solo z).Brackets f paint)
    (w) (hw : 0 < w) :
    g.Bright ((g.solo z).dyer (g.solo_sound z) f paint w) :=
  g.bright_split _ fun _ => h w hw

namespace Crown

variable [Bunker.EstateAPI l.ground]

theorem casts (z) {f : Face} {paint}
    (hn : f.Nonempty) (hp : (g.solo z).Brackets f paint) :
    ((k.table z).joint f paint).Casts where
  healthy {X} h :=
    k.healthy _ hn.coe_sort (g.bright_brackets z hp) X h
  tiler {X} h := k.tiler g.one _ X h
  run {X} h x v := by
    change (D.call z (fun _ => x)).run X v = k.bill X v (k.province.site (g.solo z) x)
    rw [k.bill_on X h, province_site]
    rfl

/-- Any fitted unary approved crown is worthy of hosting geometry. -/
theorem worthy {c : Census} (a : c.accept k) {z} (hz : D.Fits z) :
    (k.table z).Worthy (c.emblem l) :=
  worthy_of_casts a k.province_honest hz (fun hn hp => k.casts z hn hp)

end Crown

end OAI.NumberTheory.Langlands.LatticeModifications
