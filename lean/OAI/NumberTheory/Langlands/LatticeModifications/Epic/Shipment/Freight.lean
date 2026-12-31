module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment.Rebate
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment.Sight
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment.Sees
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment.SageRaw

/-!
# Quantitative shipment receipts through viewport
-/

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment

open CategoryTheory.Langlands
open Mirror Filter
open scoped Ac Topology

variable [GenericKit.{0}] {I : Type} {C : I → Ac.{0}}
    [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
    [∀ i, LengthComplete (C i)] {sites : I → Type}
    {S : Type*} {U : UFrame I} [Serre.Available.{0}]
    {g : I → Gear} {B : ∀ i, (g i).N} {c : Capsule C sites}
    {s : Store sites S} {v : Viewport U}
    {m : Shipment g B c} {a : S → ℝ} {f : U.Sky sites → ℝ}
    {X : Pic c v} {E : Plate g B}

theorem receipt (fit : s.Fits g v) (hv : c.Valid U)
    (hp : (m.crate s U).Healthy) (room : (m.crate s U).Room a)
    (charge : s.Charges a f) (full : (m.crate s U).Full a E)
    (Y : ∀ i, Sb (gen _ (c.bundle i))) {δ ε : ℝ}
    (owed : (elen _).eGap ((c.book hv v).book.surface.env (s.dom U) f).val
      ((c.sound v).sub (fun i => genRed (v.W i) (Y i))) ≤ ENNReal.ofReal δ)
    (hd : 0 ≤ δ) (he : δ < ε) :
    ∀ᶠ i in U.f, gap (m.ker Y i) (E i) / (m.crate s U).cash i < ε := by
  obtain ⟨X,F,forms,hF,A,hA,capt⟩ := sees fit hv hp room charge
  rw [forms.env, ← hA.val] at owed
  let T := fun i => genRed (v.W i) (Y i)
  obtain ⟨e,he',he⟩ := exists_between he
  have ae := ((c.sound v).tendsto_eGap _ _).eventually
    (gt_mem_nhds (owed.trans_lt (ENNReal.ofReal_lt_ofReal_iff (hd.trans_lt he') |>.mpr he')))
  have ae' := (show Tendsto _ _ _ from full.spans _ hF.pays).eventually
    (gt_mem_nhds (sub_pos.mpr he))
  filter_upwards [ae, ae', capt, fit, m.gap_enlarge fit A T] with i r s cap fit eq
  have r' : gap (enlarge v A i) (T i) / (c.sound v).scale i < e :=
    (ENNReal.ofReal_lt_ofReal_iff (hd.trans_lt he')).mp r
  rw [eq,cap,sp,crop,slit,dite_eq_left fit.1,genRed_up] at r'


  apply (div_le_div_of_nonneg_right (gap_triangle _ (F i) _) (Crate.cash_pos ..).le).trans_lt
  rw [add_div]
  exact (add_lt_add r' s).trans_eq (add_sub_cancel ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment
