module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Pad.Slot
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Packed
public import OAI.NumberTheory.Langlands.PackOn.Stitch

import OAI.NumberTheory.Langlands.Slots.SlotsPack

/-!
# Earning slot placements via tagged battery copies

In a target pack, designate charts for each source slot, so that charts
with different tags are disjoint. Demand that within any bank one can
find batteries of any available kind with any prescribed tag. Then,
given source batteries of length one and target passive matching
after batteries, we can place each slot in a
chart of its tag in any prescribed bank.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Pad
open scoped Ac
open Slots PackOn Expand

variable {N L : Ac.{0}} [Tensor N] [Tensor L]
  {T : Store.{0}} {C : ChartBook T} {α : Type}

structure HasCopies (J : PackOn C N) (tag : α → C.Chart → Prop) : Prop where
  find (s : α) (i : C.Chart) {b} (hb : T.Bank b) :
    ∃ k, tag s k ∧ C.loc k ≤ b ∧ Nonempty (IsoA (J.bat i) (J.bat k))
  disjoint {s t : α} {i j} : s ≠ t → tag s i → tag t j → Disjoint (C.loc i) (C.loc j)

namespace HasCopies

variable {J : PackOn C N}

theorem after {tag : α → C.Chart → Prop} (h : HasCopies J tag) (F : TFun N L) :
    HasCopies (J.after F) tag where
  disjoint := h.disjoint
  find s i _ hb := by
    obtain ⟨k, hk, le, ⟨e⟩⟩ := h.find s i hb
    exact ⟨k, hk, le, ⟨F.iso e⟩⟩

variable [Abel N] [Measured N] [TensorMeasured N]

/-- For any bank assigned per slot, place the slots using matching.
Even the ancilla can be taken to be the target battery itself. -/
theorem plan {κ : Type} {tag : Slot κ → C.Chart → Prop}
    {K : PackOn (book κ) N} (h : HasCopies J tag) (m : Matches J)
    (hk : K.Small (len N)) (b : Slot κ → T.Region) (hb : ∀ s, T.Bank (b s)) :
    ∃ p : Plan K J, p.DisjointSlots ∧
      ∀ s, tag s (p.chart s) ∧ C.loc (p.chart s) ≤ b s ∧
        (p.factor s).anc = J.bat (p.chart s) := by
  have per (s) :
      ∃ i, tag s i ∧ C.loc i ≤ b s ∧
        Nonempty (IsoA (J.bat i ⊗ₒ K.bat (single s)) (J.bat i)) := by
    obtain ⟨a, ⟨e⟩⟩ := m ((hk (single s)).trans (len_tUnit N).symm)
    obtain ⟨i, hi, le, ⟨r⟩⟩ := h.find s a (hb s)
    exact ⟨i, hi, le, ⟨(r.symm.tensor (.refl _)).trans (e.trans ((tRUnit _).trans r))⟩⟩
  choose c hc le e using per
  exact ⟨⟨c, fun s => ⟨_, (e s).some⟩⟩,
    fun _ _ hne => h.disjoint hne (hc _) (hc _),
    fun s => ⟨hc s, le s, rfl⟩⟩

/-- Place two disjoint regions in chosen banks. -/
theorem plan_into {κ : Type} {tag : Slot κ → C.Chart → Prop}
    {K : PackOn (book κ) N} (h : HasCopies J tag) (m : Matches J)
    (hk : K.Small (len N)) {r s : Set (Slot κ)} (d : Disjoint r s)
    {t u} (ht : T.Bank t) (hu : T.Bank u) :
    ∃ p : Plan K J, p.DisjointSlots ∧ p.Into r t ∧ p.Into s u ∧
      ∀ v, tag v (p.chart v) := by
  classical
  let b (v : Slot κ) := if v ∈ r then t else u
  have hb v : T.Bank (b v) := by unfold b; split <;> assumption
  obtain ⟨p, hp, hslot⟩ := h.plan m hk b hb
  refine ⟨p, hp, fun v h => ?_, fun v h => ?_, fun v => (hslot v).1⟩
  · exact (hslot v).2.1.trans_eq (ite_eq_left h)
  · exact (hslot v).2.1.trans_eq (ite_eq_right (Set.disjoint_right.mp d h))

end HasCopies

/-! ## Choosing packs with copies -/

variable (N) [Abel N] [Measured N]

abbrev Color (α : Type) := {X // len N X = 1} × Option α

/-- Single-slot charts at that tag. -/
def tagged (s : α) (i : (book (Color N α)).Chart) : Prop :=
  ∃ v : Slot (Color N α), v.1.2 = some s ∧ i = single v

private theorem find_slot {κ : Type} (c : κ) {b} (hb : (store κ).Bank b) :
    ∃ v : Slot κ, v.1 = c ∧ (book κ).loc (single v) ≤ b := by
  obtain ⟨m, hm⟩ := hb
  change Slots.Move κ at m
  refine ⟨m (c,0), m.color _, ?_⟩
  rw [show (book κ).loc (single (m (c,0))) = ({m (c,0)} : Set _) from Finset.coe_singleton _]
  exact Set.singleton_subset_iff.mpr (hm ⟨(c,0), Set.mem_univ _, rfl⟩)

theorem copies_pack [TensorMeasured N] (α : Type) :
    ∃ J : PackOn (book (Color N α)) N,
      (∀ v, Nonempty (IsoA (J.bat (single v)) v.1.1.1)) ∧
      J.Small (len N) ∧ J.Rich (len N) ∧ HasCopies J (tagged N) := by
  have := Slots.kit.{0,0}
  obtain ⟨J, h⟩ := Slots.Kit.exists_pack (fun c : Color N α => c.1.1)
  have sm := Slots.small J (len N).iso len_tObj (len_tUnit N)
    (fun v => ((len N).iso (h v).some).trans v.1.1.2)
  refine ⟨J, h, sm, fun X hx => ⟨_, ⟨(h ((⟨X,hx⟩, none),0)).some.symm⟩⟩, ⟨?_, ?_⟩⟩
  · intro s i b hb
    obtain ⟨v, hv, le⟩ :=
      find_slot (κ := Color N α) (⟨J.bat i,sm i⟩, some s) hb
    have e := h v
    rw [hv] at e
    exact ⟨single v, ⟨v, by rw [hv], rfl⟩, le, ⟨e.some.symm⟩⟩
  · rintro s t _ _ hne ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩
    change Disjoint (↑({v} : Finset _) : Set (Slot (Color N α)))
      (↑({w} : Finset _) : Set (Slot (Color N α)))
    rw [Finset.coe_singleton, Finset.coe_singleton]
    exact Set.disjoint_singleton.mpr (fun e => by subst w; exact hne (Option.some.inj (hv.symm.trans hw)))

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Pad
