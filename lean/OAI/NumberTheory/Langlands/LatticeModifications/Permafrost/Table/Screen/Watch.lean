module

public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Profile
import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Lead
import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Rates.Bands

import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width

/-! # Bare-window dues in this geography -/

@[expose] public section

noncomputable section
open Set

namespace OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Screen

open scoped Ac
open DG Emission Exchange Borealis Pair
open Supply PIT Stereo Pair.Illum
variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p₀ : Nat.Primes} {l : S.Scope p₀} {g : Rise l Unit}
  {I : Type} {U : UFrame I} {f : Starlight}
  [Serre.Available.{0}] [Db.Law]
  {T : Table g f U} {H : T.Sky} {e : Spool f U}

omit [Db.Law] in
lemma price_mass (p : T.Pulse) (x y : Qty) (z : ℚ) (ω) :
    T.price p (y+x) z ω = T.area ω * (T.rates.peak (T.w (x+y)) -
      p.v.mass * T.rates.debit 1 (T.w (x+y)) z) := by
  rw [add_comm]
  unfold Table.price
  rw [T.rates.debit_mass p.v.mass]

variable (C : Screen H e)

private lemma yaw {w} (h : C.x.allows w) : C.u.allows w 0 := by
  have hw : T.R.Wide w := h.sel
  have s := (Cuisine.strait_avenue C.issued.sound).side
  have p := C.issued.aperture
  have a := Cuisine.Aim.free hw s p hw.1.nonneg hw.2
  exact ⟨a.live s p, a⟩

theorem watch [TundraLaw] : Watch C.x C.u C.y C.d C.game (region H.x) T.area T.s where
  lengths := e.toEcho.lengths_step
  left := ⟨_,C.issued.sound.left⟩
  right := ⟨_,C.issued.sound.right⟩
  aperture := C.issued.aperture
  dayX := C.issued.dayX
  dayY := C.issued.dayY
  night := C.issued.nightX
  yaw := C.yaw
  reach_add := T.rates.reach_add _
  reach_smul a w := T.rates.reach_smul _ w a
  total := C.issued.rates.lead
  exc := C.issued.rates.exc 1
  kappa := C.issued.rates.positive.le
  bare := ⟨_,C.issued.plays _ _⟩
  game := ⟨_,C.issued.playsX _ _⟩
  χ := rfl
  i := rfl
  axis := by ext x : 1; cases x <;> rfl
  charge := C.charge
  direct := C.direct
  sponsor := C.sponsor
  whole := by
    obtain ⟨_,hp⟩ := C.issued.someY
    exact (C.tundra hp).bare C.y C.issued.calories
  mass j i ω := by rw [add_comm]; rfl
  paid j k ω := price_mass H.x k.w j.w (C.u.rate k) ω
  pull j {i k} σ ω := C.issued.pullX _ _ _ j σ ω
  flames := C.issued.flames _ _

include C in
lemma hom (r : ℝ) (_ : 0 < r) (z) :
    T.rates.unary (r • z) = r^(T.m+T.m) * T.rates.unary z := by
  rw [Rates.unary,Rates.unary,S.clock.volume_smul, C.issued.rates.total,mul_left_comm]

end OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Screen
