module

public import OAI.NumberTheory.Langlands.Mark.Rename
public import OAI.NumberTheory.Langlands.Mark.Register
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Relocate

/-!
# Strong support on marker wires

In a nominal object (all points have strong supports on some small set of
wires), strong support on a small set is equivalent to nominal support:
we can relocate the given strong support away from each individual circuit
acting off that set, without changing the point.

Even without global nominality, we transport points with strong support
on finite marker registers along any circuit sending one register to
another. Strong support is needed for independence of transport.
-/

public section

namespace OAI.NumberTheory.Langlands.Mark

open ArithmeticIntersections.Packet
open scoped Pointwise

variable {s t : Set Wire} {A : Type} {p q : Place A}
variable {b c : Circuit}
variable {X : Type*} {x : X}

section

variable [SMul Sym X] [SMul Circuit X]

theorem Holds.mono (hx : Holds s x) (h : s ⊆ t) : Holds t x :=
  ⟨hx.1.mono h, fun c hc => hx.2 c (hc.mono (Set.compl_subset_compl.mpr h))⟩

theorem On.mono (hx : On s x) (ht : IsReg t) (h : s ⊆ t) : On t x :=
  ⟨ht, hx.2.mono h⟩

end

variable [MulAction Sym X] [MulAction Circuit X]

theorem Holds.eq_of_sends (hx : Holds p.wires x)
    (hb : p.Sends q b) (hc : p.Sends q c) : b • x = c • x := by
  rw [← inv_smul_eq_iff, ← mul_smul]
  exact hx.2 _ ((p.sends_self_iff).mp (hb.trans hc.symm))

variable [Compatible X]

theorem Holds.smul (hx : Holds s x) (g : Sym) : Holds (g • s) (g • x) := by
  refine ⟨hx.1.smul g, fun c hc => ?_⟩
  rw [← inv_smul_eq_iff, smul_circuit_smul, inv_smul_smul]
  apply hx.2
  simpa only [Set.smul_set_compl, inv_smul_smul] using hc.smul g⁻¹

theorem On.smul (hx : On s x) (g : Sym) : On (g • s) (g • x) :=
  ⟨hx.1.smul g, hx.2.smul g⟩

theorem Holds.circuit (hx : Holds s x) (hc : Moves s c) : Holds s (c • x) := by
  constructor
  · intro g hg
    rw [smul_circuit_smul, hx.1 g hg, hc.supports g hg]
  · intro b hb
    rw [← mul_smul, (hb.commute hc disjoint_compl_left).eq, mul_smul, hx.2 _ hb]

theorem On.circuit (hx : On s x) (hc : Moves s c) : On s (c • x) :=
  ⟨hx.1, hx.2.circuit hc⟩

theorem Holds.of_supports (hx : Holds s x) (hs : Local s) (ht : Local t)
    (h : Supports t x) : Holds t x := by
  refine ⟨h, fun c hc => ?_⟩
  obtain ⟨u, hu, r, k⟩ := hc.exists_reg
  obtain ⟨g, d, hg⟩ := hs.relocate_fix r.local' ht
    (Set.disjoint_left.mpr (fun _ hw => hu hw.2))
  have e := hx.smul g
  rw [h g hg] at e
  exact e.2 _ (k.mono (Set.subset_compl_iff_disjoint_left.mpr d))

theorem Nominal.holds_iff (h : Nominal X) (hs : Local s) : Holds s x ↔ Supports s x :=
  let ⟨_, ht, hx⟩ := h x
  ⟨fun h => h.1, hx.of_supports ht hs⟩

/-- A permutation fixing t can be simulated by a circuit off t,
on any marker register s. -/
theorem exists_simulates (X : Type*) [MulAction Sym X] [MulAction Circuit X] [Compatible X]
    (hs : IsReg s) (g : Sym) (hg : ∀ w ∈ t, g • w = w) :
    ∃ c : Circuit, Moves tᶜ c ∧ Moves (s ∪ g • s) c ∧
      (∀ x : X, Supports s x → g • x = c • x) ∧
      (∀ (A : Type) (p : Place A), p.wires ⊆ s → p.Sends (g • p) c) := by
  let u := s \ t
  have us : u ⊆ s := Set.sdiff_subset
  have hu := hs.subset us
  have r := hu.union (hu.smul g)
  obtain ⟨k, hk, hk'⟩ := exists_finitary hu.finite g
  have d : u ∪ g • u ⊆ tᶜ := by
    rintro _ (hw | ⟨w, hw, rfl⟩)
    · exact hw.2
    · intro h
      rw [MulAction.injective g (hg _ h)] at h
      exact hw.2 h
  have e w (hw : w ∈ s) : g • w = k • w := by
    by_cases h : w ∈ t
    · rw [hg w h, hk' w (fun a => d a h)]
    · exact (hk _ ⟨hw, h⟩).symm
  have hc := moves_renameCircuit r.finite hk'
  refine ⟨_, hc.mono d, hc.mono (Set.union_subset_union us (Set.image_mono us)),
    fun x hx => ?_, fun A p hp => ?_⟩
  · rw [hx.smul_eq e]
    exact Compatible.rename _ r.finite r.marker k hk' _ (fun _ => rfl) x
  · rw [(p.supports.mono hp).smul_eq e]
    exact p.sends_rename _ _

theorem Holds.smul_perm (hx : Holds p.wires x) {g : Sym} (h : p.Sends (g • p) c) :
    g • x = c • x := by
  obtain ⟨_, _, _, e, k⟩ := exists_simulates (t := ∅) X p.isReg g (fun _ hw => hw.elim)
  exact (e x hx.1).trans (hx.eq_of_sends (k _ p Set.Subset.rfl) h)

theorem holds_of_fixed (hs : IsReg s) (hx : Supports s x)
    (h : ∀ c : Circuit, Moves tᶜ c → c • x = x) : Holds t x := by
  refine ⟨fun g hg => ?_, h⟩
  obtain ⟨_, hc, _, e, _⟩ := exists_simulates X hs g hg
  exact (e x hx).trans (h _ hc)

theorem Holds.carries (hx : Holds s x) (hs : IsReg s)
    (h : Carries s t c) (h' : Carries sᶜ tᶜ c) : Holds t (c • x) := by
  obtain ⟨u, hu, hc⟩ := c.exists_reg
  apply holds_of_fixed (hs.union hu)
    ((hx.mono Set.subset_union_left).circuit (hc.mono Set.subset_union_right)).1
  intro b hb
  rw [← inv_smul_eq_iff, ← mul_smul, ← mul_smul]
  apply hx.2
  simpa only [inv_inv] using hb.conjugate h'.symm (by rw [compl_compl, compl_compl]; exact h.symm)

theorem Holds.sends (hx : Holds p.wires x) (h : p.Sends q c) : Holds q.wires (c • x) :=
  hx.carries p.isReg h.carries h.carries_compl

theorem On.sends (hx : On p.wires x) (h : p.Sends q c) : On q.wires (c • x) :=
  ⟨q.isReg, hx.2.sends h⟩

end OAI.NumberTheory.Langlands.Mark
