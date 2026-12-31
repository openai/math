module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

/-!
# Woven panels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  (r : Reed A) {X : B.R.N}

open Arith.Bundle.Panel

variable {p : Profile T.K} {x y : r.Pan X}

variable {r}

open Filter
open scoped Topology

theorem Woven.approx (h : r.Woven x) :
    ∃ u : ℕ → Motif T X, Tendsto (fun n => r.pan (u n)) atTop (𝓝 x) := by
  obtain ⟨v,hv,lim⟩ := mem_closure_iff_seq_limit.mp h
  choose u hu using hv
  exact ⟨u, (funext hu).symm ▸ lim⟩

theorem Woven.sup (h : r.Woven x) (k : r.Woven y) : r.Woven (x ⊔ y) := by
  obtain ⟨s,hs⟩ := h.approx
  obtain ⟨t,ht⟩ := k.approx
  exact r.isClosed_woven.mem_of_tendsto (hs.sup_nhds ht)
    (.of_forall fun n => r.woven_pan ((s n).join (t n)))

theorem Woven.inf (h : r.Woven x) (k : r.Woven y) : r.Woven (x ⊓ y) := by
  obtain ⟨s,hs⟩ := h.approx
  obtain ⟨t,ht⟩ := k.approx
  exact r.isClosed_woven.mem_of_tendsto (hs.inf_nhds ht)
    (.of_forall fun n => r.woven_pan ((s n).meet (t n)))

theorem Fits.sup (h : r.Fits p x) (k : r.Woven y) : r.Fits p (x ⊔ y) :=
  ⟨h.woven.sup k,h.le.trans le_sup_left⟩

theorem Fits.inf (h : r.Fits p x) (k : r.Fits p y) : r.Fits p (x ⊓ y) :=
  ⟨h.woven.inf k.woven,le_inf h.le k.le⟩

theorem Fits.bound (h : r.Fits p x) : x.Bound := (r.L.bound_slot _ _).mono h.le

theorem Fits.mono (h : r.Fits p x) {q : Profile T.K} (hp : p ≤ q) : r.Fits q x :=
  ⟨h.woven,(r.L.slot_anti _ hp).trans h.le⟩

variable (r)

theorem woven_red (p : Profile T.K) (d : (duo T).pred X) : r.Woven (r.red p d) :=
  r.woven_pan (.red p d)

variable [r.M.R.IsDense]

theorem red_bot (p : Profile T.K) (X) : r.red p (⊥ : (duo T).pred X) = r.slot p X := by
  have e : r.M.cut (⊥ : (duo T).pred X) = ⊥ := r.M.emb.app_bot
  rw [red, e]
  exact (r.L.bound_slot _ _).widen_bot

theorem red_top (p : Profile T.K) (X) : r.red p (⊤ : (duo T).pred X) = ⊤ := by
  have e : r.M.cut (⊤ : (duo T).pred X) = ⊤ := r.M.emb.app_top
  rw [red, e]
  exact (r.L.bound_slot _ _).widen_top

theorem woven_slot (p : Profile T.K) (X) : r.Woven (r.slot p X) := by
  rw [← red_bot]
  exact r.woven_red _ _

theorem woven_top (X) : r.Woven (⊤ : r.Pan X) := by
  rw [← r.red_top 0]
  exact r.woven_red _ _

theorem fits_slot (p : Profile T.K) (X) : r.Fits p (r.slot p X) :=
  ⟨r.woven_slot _ _,le_rfl⟩

theorem fits_top (p : Profile T.K) (X) : r.Fits p (⊤ : r.Pan X) :=
  ⟨r.woven_top _,le_top⟩

variable {r} in
theorem Fits.approx (h : r.Fits p x) :
    ∃ u : ℕ → Motif T X, (∀ n, r.Fits p (r.pan (u n))) ∧
      Tendsto (fun n => r.pan (u n)) atTop (𝓝 x) := by
  obtain ⟨s,hs⟩ := h.woven.approx
  refine ⟨fun n => .join (.red p ⊥) (s n), fun n => ?_, ?_⟩
  · rw [pan_join, pan_red, red_bot]
    exact (r.fits_slot p X).sup (r.woven_pan _)
  · simpa only [pan_join, pan_red, red_bot, sup_eq_right.mpr h.le] using
      (tendsto_const_nhds (x := r.red p (⊥ : (duo T).pred X))).sup_nhds hs

variable [r.M.R.FormComplete]

theorem fits_red (p : Profile T.K) (d : (duo T).pred X) : r.Fits p (r.red p d) :=
  ⟨r.woven_red _ _, r.L.slot_le_redSlot ..⟩

theorem fits_pan (s : Motif T X) : r.Fits s.extent (r.pan s) := by
  induction s with
  | red => exact r.fits_red ..
  | join _ _ h k => exact (h.mono le_sup_left).sup k.woven
  | meet _ _ h k => exact (h.mono le_sup_left).inf (k.mono le_sup_right)

variable {r}

theorem Fits.widen_eq (h : r.Fits p x) (d : (duo T).pred X) :
    x.widen (r.M.cut d) = r.red p d ⊔ x :=
  (r.L.bound_slot _ _).widen_eq h.le _

theorem Fits.widen (h : r.Fits p x) (d : (duo T).pred X) : r.Fits p (x.widen (r.M.cut d)) := by
  rw [h.widen_eq]
  exact (r.fits_red p d).sup h.woven

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
