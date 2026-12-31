module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment.Sight
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment.Rebate
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment.Sees
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment.SageRaw
import OAI.CategoryTheory.Langlands.Reduction

/-!
# Testing authority of one reserve
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic
open Mirror

variable [GenericKit.{0}] {I : Type} {C : I → Ac.{0}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LengthComplete (C i)]
variable {sites : I → Type}


open Filter
open scoped Ac Topology

variable {S : Type*} {U : UFrame I}

namespace Shipment

open CategoryTheory.Langlands

variable [Serre.Available.{0}]

variable {g : I → Gear} {B : ∀ i, (g i).N} {c : Capsule C sites}
variable {s : Store sites S} {v : Viewport U}

variable {m : Shipment g B c} {a : S → ℝ} {f : U.Sky sites → ℝ}
variable {X : Pic c v} {E : Plate g B}

lemma Captures.le_iff (h : m.Captures v X E) (fit : s.Fits g v)
    (Y : Long c v) (J : Plate g B)
    (ae : ∀ᶠ i in U.f, m.sp (crop g Y) i = J i) :
    X.val ≤ (c.sound v).sub Y ↔ (m.crate s U).Below J E := by
  obtain ⟨A,hA,a⟩ := h
  rw [← hA.val, Sound.sub_le_tendsto, Crate.Below, Crate.Limit]
  apply tendsto_congr'
  filter_upwards [a,ae,m.gap_enlarge fit A Y] with i ai yi eq
  rw [eq,ai,yi]

lemma full_le_iff (fit : s.Fits g v) (hv : c.Valid U)
    (hp : (m.crate s U).Healthy) (room : (m.crate s U).Room a)
    (charge : s.Charges a f) (full : (m.crate s U).Full a E)
    (Y : Long c v) (J : Plate g B)
    (ae : ∀ᶠ i in U.f, m.sp (crop g Y) i = J i) :
    ((c.book hv v).book.surface.env (s.dom U) f).val ≤ (c.sound v).sub Y ↔
    (m.crate s U).Below J E := by
  obtain ⟨X,F,forms,hF,capt⟩ := sees fit hv hp room charge
  rw [forms.env, capt.le_iff fit Y J ae]
  exact ⟨fun h => h.trans (full.spans _ hF.pays), fun h => h.trans (hF.spans _ full.pays)⟩

lemma full_ker_iff (fit : s.Fits g v) (hv : c.Valid U)
    (hp : (m.crate s U).Healthy) (room : (m.crate s U).Room a)
    (charge : s.Charges a f) (full : (m.crate s U).Full a E)
    (Y : ∀ i, Sb (gen _ (c.bundle i))) :
    ((c.book hv v).book.surface.env (s.dom U) f).val ≤
      (c.sound v).sub (fun i => genRed (v.W i) (Y i)) ↔
    (m.crate s U).Below (m.ker Y) E := by
  apply full_le_iff fit hv hp room charge full
  filter_upwards [fit] with i hi
  rw [sp,crop,slit,dite_eq_left hi.1,genRed_up]; rfl

end Shipment
end OAI.NumberTheory.Langlands.LatticeModifications.Epic
