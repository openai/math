module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dendrite.Spur
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pulse
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Guard
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Launch
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# The sprig

An exterior authorized pulse. Its sole edge must read into
units. Soundness argument as in P4 Tester PIT Upper Pulse,
but here using launch in possibly arbitrary roles.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dendrite

open Cube Supply
open scoped Ac

variable {I D ι : Type} {M : Machine I}
variable [AddCommGroup D] {e : Edict M D ι} {r : Reader M D}

variable {Y : I → Tokens} (fee : Entry I D) (g : Pulse M Y)

private theorem sprigSound (i : I) : (Pulse.motion g i).Sound := by
  have id (j v) : (Pulse.motion g i).walk j (le_refl v) = Ent.id _ _ _ := by
    rcases edgeBit v with rfl|rfl <;> rfl
  refine ⟨?_, rfl, id, ?_⟩
  · change (M.bench i).rank (tUnit _) = _
    simp
  intro j v w u h k
  rcases edgeBit w with rfl|rfl
  · obtain rfl := le_bot_iff.mp h
    rw [id, Ent.id_seq]
  · obtain rfl := top_le_iff.mp k
    rw [id, Ent.seq_id]

private theorem sprigWidth (i : I) : (Pulse.motion g i).HasWidth (Y i).width := by
  intro v
  rcases edgeBit v with rfl|rfl
  · rw [show (Pulse.motion g i).gain ⊥ = 0 from rfl,
      show level (⊥ : Vtx 1) = 0 by simp [level], zero_smul, undeg_zero]
    exact ⟨deg_empty, Tokens.width_empty⟩
  · rw [show (Pulse.motion g i).gain ⊤ = deg (Y i) from rfl,
      show level (⊤ : Vtx 1) = 1 by simp [level], one_smul, undeg_deg]
    exact ⟨rfl, rfl⟩

private abbrev sprig : Launch M D := ⟨1, fee, Pulse.motion g⟩

omit [AddCommGroup D] in
private theorem sprigUse (i) : (sprig fee g).all i ⊆ Y i := by
  intro t ht
  obtain ⟨v, _, m⟩ := Finset.mem_biUnion.mp ht
  rcases edgeBit v with rfl|rfl
  · change _ ∈ undeg 0 at m
    simp at m
  · change _ ∈ undeg (deg (Y i)) at m
    rwa [undeg_deg] at m

private theorem sprigGuard (h : e.Basic) (k : e.guard.OK e.st.U (Pulse.shot g))
    {v w} (d : v ≤ w) :
    e.guard.OK e.st.U ((sprig fee g).board.map d) := by
  by_cases z : v = w
  · subst w
    have p : (sprig fee g).board.map d = MX.id _ _ := by
      refine MX.ext fun i j => Mat.ext ?_
      rintro ⟨⟩ ⟨⟩
      rw [MX.id_val, Mat.id_same]
      exact (sprigSound g i).id ..
    rw [p]
    exact Guard.Good.id (h.guard.mono fun _ => And.left) _
  have vw : v = ⊥ ∧ w = ⊤ := by
    constructor
    · rcases edgeBit v with h|rfl
      · exact h
      exact False.elim (z (top_le_iff.mp d).symm)
    · rcases edgeBit w with rfl|h
      · exact False.elim (z (le_bot_iff.mp d))
      exact h
  obtain ⟨rfl, rfl⟩ := vw
  exact k

theorem sprouted (z : Record e r) (ok : WordTag e.st Y fee)
    {s} (us : Usage e.st.U e.st.K e.st.F s Y)
    (k : e.guard.OK e.st.U (Pulse.shot g))
    (m : e.toOrders.Pulses e.st.U fee g)
    (x : Context M D) (hx : x.OK e.st) (fit : x.Use e.st Y)
    (l : e.head.Live (x.sheet.tag + 0))
    (u : e.head.Live (x.sheet.tag + fee)) :
    UnitEdge z (x.sheet * 1) (x.sheet * ⟨Batch.text M Y, fee⟩)
      ((Pulse.shot g).wl x.sheet.box) := by
  let y := sprig fee g
  have a : y.OK e s (fun _ => ⊤) := {
    sound := ok.width.mono fun i w =>
      ⟨sprigSound g i, (show _ = y.fee.year i from w) ▸ sprigWidth g i⟩
    width := ok.approaches
    usage := us.mono (.of_forall (sprigUse fee g))
    support _ := .of_forall fun i _ _ _ => (M.bench i).s.supports_top _
    guard d := sprigGuard fee g z.basic k d
    motion := m }
  have fits := fit.mono (B := Y) (A := y.all) (.of_forall (sprigUse fee g))
  have b : level (⊥ : Vtx y.n) • fee = 0 := by simp [level]
  have t : level (⊤ : Vtx y.n) • fee = fee := by
    change level (⊤ : Vtx 1) • fee = fee
    simp [level]
  have live : (y.board.wl x.sheet).Live e.head := by
    intro v
    change e.head.Live (x.sheet.tag + level v • fee)
    rcases edgeBit v with rfl|rfl
    · rwa [b]
    · rwa [t]
  have lit (v) : Lit e.st e.head ((y.board.wl x.sheet).obj v) :=
    hx.lit (a.parcel v) (fits.mono (.of_forall (y.use_subset_all v))) (live v)
  have d : UnitEdge z ((y.board.wl x.sheet).obj ⊥) ((y.board.wl x.sheet).obj ⊤)
      ((y.board.wl x.sheet).map bot_le) :=
    ⟨lit _, lit _, z.valid.launch y x ⟨_, _, a⟩ hx fits live _ _ _,
      oneArrow (z.checks.launch y x ⟨_, _, a⟩ hx fits live)⟩
  change UnitEdge z (x.sheet * ⟨.unit _, level (⊥ : Vtx y.n) • fee⟩)
    (x.sheet * ⟨Batch.text M Y, level (⊤ : Vtx y.n) • fee⟩)
    ((Pulse.shot g).wl x.sheet.box) at d
  rw [b, t] at d
  exact d

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dendrite
