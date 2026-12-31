module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Wire
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochAmplification.Amplification
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.IsSlots.SlotLattice
import OAI.NumberTheory.Langlands.Port.PortRedLen

/-!
# Equal-width aperture comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open scoped Ac

open ArithmeticIntersections Arith Price

namespace Compare

variable {B : Base} {F : GField} {A : Palette B.R F}
  {X Y : B.R.Bundle} {P : Profile F.G → X.Cut} {Q : Profile F.G → Y.Cut}

private theorem cross_zero (h : IsSlots X 1 0 P) (hg : A.Good) (v H f g) :
    crossLen A X P v H f g = 0 := by
  have := hg.spec v
  have e : P f = ⊥ := by
    symm
    refine eq_of_le_of_rk_ge bot_le ?_
    rw [h.rk_slot, min_eq_left f.mass_nonneg, mul_zero, Sb.rk_bot]
  rw [crossLen, e, Palette.sp, Specialization.sp_bot, bot_inf_eq,
    Place.len, B.R.deg_bot, zero_div]

theorem cross_port (p : BPort X Y) (hg : A.Good) (hx : 0 < X.rank) (v H f g) :
    crossLen A Y (p.cut ∘ P) v H f g = Y.rank / X.rank * crossLen A X P v H f g := by
  have := hg.spec v
  simp only [crossLen, Function.comp_apply, Palette.sp]
  rw [p.sp_cut, p.sp_cut, ← TensorPP.port_inf]
  exact p.redLen_port hx _ _ _

variable [B.Valid] [B.R.Grouping] [B.R.GroupingEval] [EpochAmplification]
  {π : PrimePlaces B.R}
  (hp : A.PrimeGrouping π) (hv : (A.artin π).Valid) (hh : (A.artin π).Horizon)

include hp hv hh

/-- The full aperture tests can be imported via a wire comparison. -/
theorem active {w} (h : Preliminary A X 1 w P) (hc : Cheap F X 1 w P)
    (k : IsActive A Y 1 w Q) :
    IsActive A X 1 w P := by
  suffices e : crossLen A X P = crossLen A Y Q from
    ⟨h.toIsSlots, hc, by rw [e]; exact k.apex, by rw [e]; exact k.blocks⟩
  funext v H f g
  rcases h.width_nonneg.eq_or_lt with rfl|hw
  · rw [cross_zero h.toIsSlots hp.good, cross_zero k.toIsSlots hp.good]
  obtain ⟨Z, p, q, _, hz, e⟩ := EpochAmplification.match_slots hv hh
    (h.goodWire_of_grouping hp one_pos hw)
    (k.goodWire one_pos hw hp.good hp.valid hp.groups)
  have hx : X.rank = w := h.rank.trans (one_mul _)
  have hy : Y.rank = w := k.rank.trans (one_mul _)
  change BPort X Z at p
  change BPort Y Z at q
  have eq := cross_port (P := P) p hp.good (by rwa [hx]) v H f g
  have ee : p.cut ∘ P = q.cut ∘ Q := funext e
  rw [ee, cross_port q hp.good (by rwa [hy]), hx, hy, hz] at eq
  exact mul_left_cancel₀ (one_div_ne_zero hw.ne') eq.symm

end Compare

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
