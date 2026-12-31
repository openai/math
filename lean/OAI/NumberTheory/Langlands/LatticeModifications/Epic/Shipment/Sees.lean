module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment.Sight
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shift
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment.SageRaw
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.StampCost
import OAI.NumberTheory.Langlands.DepthCuts

/-!
# Mint viewport pictures into Era plates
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

variable [Serre.Available.{0}]

variable {g : I → Gear} {B : ∀ i, (g i).N} {c : Capsule C sites}
variable {s : Store sites S} {v : Viewport U}

variable {m : Shipment g B c}

namespace Captures

variable {X Y : Pic c v} {E F : Plate g B}

lemma gap (h : m.Captures v X E) (k : m.Captures v Y F) (fit : s.Fits g v) :
    (m.crate s U).Limit (fun i => Langlands.gap (F i) (E i)) (Langlands.gap X Y) := by
  obtain ⟨A,hA,a⟩ := h
  obtain ⟨D,hD,d⟩ := k
  apply (hA.gap hD).congr'
  filter_upwards [a,d,crop_enlarge fit D,m.gap_enlarge fit A (enlarge v D)]
    with i ai di cr eq
  rw [eq,← ai,← di,sp,cr]; rfl

lemma cost (h : m.Captures v X E) (fit : s.Fits g v) :
    Tendsto ((m.crate s U).cost E) U.f (𝓝 (rk X)) := by
  obtain ⟨A,hA,a⟩ := h
  apply hA.tendsto.congr'
  filter_upwards [a,m.rk_enlarge fit A] with i ai eq
  rw [eq,Crate.cost,Crate.cost,ai]

lemma bot : m.Captures v ⊥ ⊤ := by
  refine ⟨⊥,(c.sound v).shows_bot.congr ?_,?_⟩
  · exact Eventually.of_forall fun i => (slit c v g i).push_bot.symm
  · exact Eventually.of_forall fun i => (m.label i).sp_bot

lemma sup (h : m.Captures v X E) (k : m.Captures v Y F) :
    m.Captures v (X ⊔ Y) (E ⊓ F) := by
  obtain ⟨A,hA,a⟩ := h
  obtain ⟨D,hD,d⟩ := k
  refine ⟨A ⊔ D, (hA.sup hD).congr ?_,?_⟩
  · exact Eventually.of_forall fun i => ((slit c v g i).push_sup _ _).symm
  · filter_upwards [a,d] with i ai di
    rw [Pi.inf_apply, ← ai, ← di]; exact (m.label i).sp_sup _ _

lemma inf (h : m.Captures v X E) (k : m.Captures v Y F) (fit : s.Fits g v) :
    m.Captures v (X ⊓ Y) (E ⊔ F) := by
  obtain ⟨A,hA,a⟩ := h
  obtain ⟨D,hD,d⟩ := k
  refine ⟨A ⊓ D, (hA.inf hD).congr ?_,?_⟩
  · filter_upwards [slit_monic fit c] with i hi using (hi.push_inf _ _).symm
  · filter_upwards [a,d] with i ai di
    rw [Pi.sup_apply, ← ai, ← di]; exact (m.label i).sp_inf _ _

open Depths

lemma film (h : m.Captures v X E) (fit : s.Fits g v) (t : ℝ) :
    m.Captures v (X.film t) (E ⊔ (m.crate s U).slice t) := by
  obtain ⟨A,hA,a⟩ := h
  refine ⟨fun i => A i ⊓ K (v.width i * t) _,(hA.film t).congr ?_,?_⟩
  · filter_upwards [slit_monic fit c] with i hi
    rw [enlarge, ← pull_K _ hi, Mor.push_inf_pull, Pi.inf_apply, tau_ker]; rfl
  · filter_upwards [a,fit] with i ai hi
    rw [sp,Stamp.sp_inf, Stamp.sp_ker, Pi.sup_apply, ← ai, hi.2]; rfl

lemma lower (h : m.Captures v X E) (fit : s.Fits g v)
    (shift : ∀ᶠ i in U.f, (m.label i).Shifts) (t : ℝ) :
    m.Captures v (lower t X) ((m.crate s U).pull t E) := by
  obtain ⟨A,hA,a⟩ := h
  refine ⟨fun i => (tau (v.width i * t) _).push (A i),(hA.lower t).congr ?_,?_⟩
  · refine Eventually.of_forall fun i => ?_
    rw [enlarge,enlarge,← Mor.seq_push, ← Mor.seq_push, tau_nat]
  · filter_upwards [a,fit,shift] with i ai hi hs
    rw [sp,hs.tau,Crate.pull, ← ai,hi.2]; rfl

end Captures

variable {a : S → ℝ} {f : U.Sky sites → ℝ}

/-- A compatible ticket has an envelope; the viewport picture and a
full Era plate are captured by one short recipe. -/
theorem sees (fit : s.Fits g v) (hv : c.Valid U)
    (hp : (m.crate s U).Healthy)
    (room : (m.crate s U).Room a)
    (charge : s.Charges a f) :
    ∃ X E,
      (c.book hv v).book.surface.Forms X (s.dom U) f ∧
      (m.crate s U).Full a E ∧ m.Captures v X E := by
  let := hp.ci
  obtain ⟨A,full,lim,tight,least⟩ := m.exists_least fit hv hp room
  let X := (c.sound v).capture (enlarge v A)
  have shows : (c.sound v).Shows (enlarge v A) X := by
    refine (c.sound v).shows_capture _ ?_
    obtain ⟨b,hb⟩ := exists_gt ((m.crate s U).value a)
    exact ⟨b,(lim.eventually (gt_mem_nhds hb)).mono fun i hi =>
      (div_le_iff₀ ((c.sound v).scale_pos i)).mp (le_of_lt hi)⟩
  refine ⟨X,_,?_,full,A,shows,Eventually.of_forall fun _ => rfl⟩
  obtain ⟨ha,t,ht,le⟩ := room
  have covers : (c.book hv v).book.surface.Covers X (s.dom U) f :=
    (charge.covers_tight ha ht.1 le).mpr ⟨_,shows,tight⟩
  have forms := OrderSheet.forms_of_covers (charge.soft le) covers
  have eq : (c.book hv v).book.surface.env (s.dom U) f = X := by
    apply le_antisymm (forms.le covers)
    obtain ⟨Y,hY,tY⟩ := (charge.covers_tight ha ht.1 le).mp forms.covers
    exact (shows.le_iff hY).mpr (((c.sound v).sub_le_tendsto ..).mpr (least Y tY))
  exact eq ▸ forms

theorem sees_value (fit : s.Fits g v) (hv : c.Valid U)
    (hp : (m.crate s U).Healthy) (room : (m.crate s U).Room a)
    (charge : s.Charges a f) :
    rk ((c.book hv v).book.surface.env (s.dom U) f) = (m.crate s U).value a := by
  obtain ⟨X,E,forms,full,capt⟩ := sees fit hv hp room charge
  rw [forms.env]
  exact tendsto_nhds_unique (capt.cost fit) (full.limit hp room)

end Shipment
end OAI.NumberTheory.Langlands.LatticeModifications.Epic
