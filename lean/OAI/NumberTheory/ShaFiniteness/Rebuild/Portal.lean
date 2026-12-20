module

public import OAI.NumberTheory.ShaFiniteness.Rebuild.Rack
public import OAI.NumberTheory.ShaFiniteness.Rebuild.Grade
public import OAI.NumberTheory.ShaFiniteness.Bin.Fee
public import OAI.NumberTheory.ShaFiniteness.Via.Theory

/-!
# Horizontal reconstruction

We enter the cabinet portal with our bin cabinets. Affordability for the
ordinary fees holds thanks to the credit bounds; other fees need not be
bounded to pass the upper estimate needed in the output.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} [TapeTheory]

namespace Pack

variable (P : Pack D)

abbrev cabinets (i : P.I) := (P.resp i).rack.cabinet

abbrev Portal (S : Square D) := CabinetPortal P.scale P.cabinets S

theorem bounded_fee {f C} (h : ∀ᶠ n in ultra, P.credits f n ≤ C) :
    P.scale.Bound (fun i => (P.cabinets i).fee f) := by
  refine P.bound_of_upper (P.reads_mesh.bound.neg.const_mul f.slot.nu) ?_
    (h.mono fun n hn => le_trans (Finset.sum_le_sum fun j _ =>
      (P.resp ⟨n,j⟩).rack.fee_le_credit f) hn)
  intro i
  refine le_trans ?_ ((P.resp i).rack.fee_lb f)
  exact le_of_eq (by ring)

variable {P} {M : Menu} {S : Square D}

theorem Fits.cabinets (h : P.Fits M) : P.scale.FitsCabinet P.cabinets M where
  sub i := h.sub i.1
  reads_V w := by
    rw [← P.count_nil w]
    exact (P.valid_nil.reads_hi w).congr fun i => ((P.b i).vol_stock w).symm
  reads_slot t := by
    refine mul_one t.val.width ▸ (P.reads_mass.const_mul t.val.width).congr ?_
    exact fun i => ((P.b i).span_vol ⟨_, h.sub i.1 t.prop⟩).symm

  fee_bound t := by
    obtain ⟨_,k⟩ := h.bound t
    refine (P.bounded_fee k).congr fun i => ?_
    exact (P.cabinets i).fee_ordinary ⟨_, h.sub i.1 t.prop⟩
  surj t :=
    ⟨t.val.width + 1, (P.fine_mesh one_pos).mono fun i hi =>
      (P.b i).surj _ (add_le_add le_rfl hi)⟩

theorem Portal.budget (T : P.Portal S) {f : Fee D} (h : f.Valid S.menu) (ε) (hε : 0 < ε) :
    ∀ᶠ n in ultra, P.m * S.fee f ≤ P.credits f n + ε := by
  by_contra h'
  have k : ∀ᶠ n in ultra, P.credits f n ≤ P.m * S.fee f - ε := by
    have he : ∀ᶠ n in ultra, ¬ P.m * S.fee f ≤ P.credits f n + ε :=
      (hyperfilter ℕ).compl_mem_iff_notMem.mpr h'
    refine he.mono fun n hn => ?_
    exact le_sub_iff_add_le.mpr (not_le.mp hn).le
  have b := (P.bounded_fee k).reads
  have it := le_of_tendsto ((P.reads ..).mp b)
    (k.mono fun n hn => le_trans (Finset.sum_le_sum fun j _ =>
      (P.resp ⟨n,j⟩).rack.fee_le_credit f) hn)
  exact (sub_lt_self _ hε).not_ge ((mul_le_mul_of_nonneg_left (T.fee_le h b) P.pos.le).trans it)

end Pack
end OAI.NumberTheory.ShaFiniteness
