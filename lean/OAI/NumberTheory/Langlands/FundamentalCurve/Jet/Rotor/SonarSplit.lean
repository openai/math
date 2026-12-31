module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Rotor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TanRect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericLaws.GenericMore
import OAI.NumberTheory.Langlands.PrimeBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Period

/-!
# Subadditivity on splitting a period
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {l : t.Label G} {m : Sample P G}
variable {port : Port L}

namespace Rotor

variable [Ambient R] (h : Rotor l m)
include h
variable {C : R.Bundle} {Y Z : C.Cut} {a b f g : Profile G}
variable {p : Nat.Primes} {w x y c : ℝ}

local notation:max "s" => P.spec p
local notation:max "v" => P.place p
local notation:max "B" w:arg => C.tensor (t.T w)
local notation:max "P₀" => Port.tape (L := L)
local notation:max "J" w:arg f:arg => jet l m Port.tape w f C
local notation:max "D" w:arg f:arg => Port.D Port.tape l w f C
local notation:max "Γ" w:arg => KernelSource.sections (jetSource l) m w C


open Profile

variable {u : P.Eval p → G} (valid : l.ValidAt p u) (e : P.Eval p)
variable (hc : 0 ≤ c) (wide : c * logPrime p ≤ w)
variable (le : a ⊔ b ≤ slab 0 (logPrime p) c) (disj : a ⊓ b = 0)

local notation:max "sp" => P.sp p x y (C.tensor (t.T w))

include valid hc wide le disj

omit h in
theorem complement :
    sp (D w a) ⊔ sp (D w b) = ⊤ := by
  have := valid.tape.places.spec valid.mem
  have left : logPrime p - 0 ≤ logPrime p := by simp
  have hw := (mul_nonneg hc (logPrime_pos p).le).trans wide
  have ker := valid.actual_laws hw x y
  have sep := ker.inf_of_rank (valid.actual_rank_slab left hc wide le x y)
  rw [disj,ker.zero, ← valid.sp_slab left hc wide (le_sup_left.trans le),
    ← valid.sp_slab left hc wide (le_sup_right.trans le)] at sep
  have cyl (f) : sp (D w f) =
      (v).rgt x y C (t.T w) (l.spKernel p w x y f) := by
    rw [Port.D,← Sb.top_tensor]
    exact (s).sp_rgt ..
  rw [cyl,cyl, ← (v).rgt_sup, ← sep,(v).rgt_top]


omit h valid le disj [Ambient R] in
theorem slab_fits (hf : f ≤ slab 0 (logPrime p) c) : (P₀).Fits w f := by
  apply Port.Fits.mono _ hf
  show Profile.mass (Profile.slab (G := G) 0 (logPrime p) c) ≤ w
  simpa [mass_slab, hc,(logPrime_pos p).le,mul_comm] using wide

omit valid hc wide le disj in
theorem smaller (hy : m.Core C Y) (fit : (P₀).Fits w (a ⊔ b)) :
    J w (a ⊔ b) Y ≤ J w a Y ⊓ J w b Y :=
  le_inf (le_sup_left.trans_eq ((h.laws.lift fit).restrict hy le_sup_left))
    (le_sup_left.trans_eq ((h.laws.lift fit).restrict hy le_sup_right))

theorem submerge (hy : m.Core C Y) :
    sp (J w (a ⊔ b) Y) = sp (J w a Y) ⊓ sp (J w b Y) := by
  have fit := slab_fits (L := L) hc wide le
  have mono := valid.tape.places.sp_mono valid.mem x y (B w)
  apply eq_of_le_of_rk_ge (le_inf
    (mono ((h.smaller hy fit).trans inf_le_left))
    (mono ((h.smaller hy fit).trans inf_le_right)))
  have top : sp (J w a Y) ⊔ sp (J w b Y) = ⊤ :=
    top_unique ((complement valid hc wide le disj).ge.trans (sup_le_sup
      (mono ((h.laws.lift (fit.mono le_sup_left)).den_le hy))
      (mono ((h.laws.lift (fit.mono le_sup_right)).den_le hy))))
  have fit0 : (P₀).Fits w (0 : Profile G) := fit.mono bot_le
  have z : J w 0 Y = ⊤ := top_unique ((h.laws.D_zero fit.valid _).ge.trans
    ((h.laws.lift fit0).den_le hy))
  apply le_of_eq
  apply add_left_cancel (a := rk (sp (J w a Y) ⊔ sp (J w b Y)))
  have mass := mass_sup_add_mass_inf a b
  rw [disj,mass_zero,add_zero] at mass
  rw [rk_sup_add_rk_inf,top, ← valid.tape.places.sp_top valid.mem x y (B w), ← z]
  simp only [valid.tape.places.rk_sp valid.mem]
  rw [h.laws.rank_jet fit hy,h.laws.rank_jet (fit.mono le_sup_left) hy,
    h.laws.rank_jet (fit.mono le_sup_right) hy,h.laws.rank_jet fit0 hy,
    mass_zero,mass]
  ring

theorem subadd [TangentAPI] (hy : m.Core C Y) (hz : m.Core C Z) :
    e.tanGap s (B w) (J w (a ⊔ b) Y) (J w (a ⊔ b) Z) ≤
      e.tanGap s (B w) (J w a Y) (J w a Z) + e.tanGap s (B w) (J w b Y) (J w b Z) := by
  have := h.good valid.mem
  exact e.tanGap_meets_le s _ (h.smaller hy (slab_fits hc wide le))
    (fun _ _ => h.submerge valid hc wide le disj hz)

end Rotor
end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
