module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastVenue
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Drawer

/-!
# Taking displacement samples from a shared reserve

Build a stair of stamped samples incident to the same warehousing
lane and sharing the same marker. Ready and fresh for any cash wage.
Consequently one can take a moving diagonal of requested displacements
without losing spare inventory.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable {I : Type} {M : Machine I}
variable {s : Station I} {r : Roles I}
variable {A : I → Tokens}

namespace Stair

/-- A normalized stamp on a marker stream. -/
theorem stamped (M : Machine I)
    (m : I → Marker) (h : Usage s.U s.K s.F r (fun i => (m i).word))
    (e : ∀ᶠ i in s.U.f, (m i).For s.F ∧ s.Gate (m i)) :
    ∃ b : Stamp M, b.Normal s ∧ b.mark = m := by
  choose E hE using fun i => (M.bench i).has_rank ((s.unit m i)⁻¹)
    (inv_nonneg.mpr (s.unit_pos _ _).le)
  refine ⟨⟨m,E⟩, ⟨h.toAllowed,e,h.spare.2,?_⟩, rfl⟩
  change Tendsto (fun i => s.unit m i * (M.bench i).rank (E i)) _ _
  simp_rw [hE, mul_inv_cancel₀ (s.unit_pos _ _).ne']
  exact tendsto_const_nhds

theorem manufactured (M : Machine I)
    {l : I → Lane}
    (h : Supply.Heading s.U s.K s.F l) (hr : HasRole s.U r)
    (sp : BatchSpare s.U A)
    (ok : ∀ᶠ i in s.U.f, A i ⊆ (s.K i).tokens) :
    ∃ a : Stair M, a.lane = l ∧ a.Ready s r A := by
  have ldg := h.leading
  let b i := (A i).nextBatch + s.batch
  have bc : Supply.Pocket s.U l b := (ldg.nextBatch sp ok).add_const h.1 _
  obtain ⟨j, jc, je⟩ := hr.supply h.1
  have draw := ldg.drawer bc jc je
  have late := ldg.later ok (bc.le.mono fun _ x => ⟨Nat.le_add_right ..,x⟩) jc.le
  let m i := (l i).marker s.F (b i) (j i)
  have hm := draw.marker h.1
  have me : ∀ᶠ i in s.U.f, (m i).For s.F ∧ s.Gate (m i) :=
    .of_forall fun i => ⟨Lane.marker_for ..,fun _ => Nat.le_add_left ..⟩
  obtain ⟨⟨m',X⟩,stamp,eq⟩ := stamped M m hm.1 me
  change m' = m at eq
  subst m'
  let a : Stair M := ⟨⟨m,X⟩,fun i => (l i).ammo (b i) (j i) s.F,l⟩
  refine ⟨a,rfl,h,?_,?_⟩
  · intro D w cash
    have am := draw.ammo (l := l) cash.2
    refine ⟨stamp,hm.1,⟨⟨cash.1,am.2.mono fun _ ai => ai.2.2⟩,am.1⟩,?_⟩
    exact am.2.mono fun i ai => Lane.unmarked_before ai.1 ai.2.1 _ _ 0
  · intro D w cash
    have am := draw.ammo (l := l) cash.2
    constructor
    · have e : (a.sample w).ctx.pre.box.use = (a.sample w).pre.text := Term.sheet_use _
      rw [e]
      exact (late.and am.2).mono fun _ ⟨li,ai⟩ => (li.mono (by rfl) ai.1).disjoint.symm
    · exact (late.and hm.2).mono fun _ ⟨li,mi⟩ => li.mono (by rfl) mi

theorem Ready.mono {a : Stair M} {B} (h : a.Ready s r B)
    (k : ∀ᶠ i in s.U.f, A i ⊆ B i) : a.Ready s r A :=
  ⟨h.lane,h.trial,fun w c => (h.start w c).mono k⟩

end Stair

variable {D ι : Type} [AddCommGroup D]

theorem Edict.Basic.stair {e : Edict M D ι} (b : e.Basic)
    (ha : Usage e.st.U e.st.K e.st.F r A) :
    ∃ a : Stair M, a.Ready e.st e.roles A := by
  obtain ⟨l,h⟩ := b.stock.has_heading
  obtain ⟨a,_,ha⟩ := Stair.manufactured M (s := e.st) h b.roles.has ha.spare.batchSpare ha.valid
  exact ⟨a,ha⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
