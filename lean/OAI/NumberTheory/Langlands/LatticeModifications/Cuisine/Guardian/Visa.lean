module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Guardian
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Eddy
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Verify
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Prow
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Candidate

/-!
# Neutral operating point

A zero-label pulse clears the full unary meal. Indeed it has no movement
in yaw, so the context may be tested with accumulated yaw set to zero.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open Supply PIT Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I} [AddCommGroup D] [Serre.Available.{0}]
variable {e : Edict M D ι} {o : Office M D} {x : Context M D} {p : Sheet M.N D}

namespace Guardian
variable (g : Guardian e o)
include g

variable [OpenWater] [HarborCore]

private lemma clearWindow (u : Lit e.st e.head p) (z : p.tag.yaw = 0) :
    o.FullWindow e.st p := by
  have a := g.valuable u
  have r := HarborCore.reckon g.key.aboard.sail.anchor a.swarm
    (g.laws.rules a).auth
  constructor
  · change ((o.duo.hi p.tag.yaw).airClaim _ _) = _
    rw [z,g.zero]
    exact top_unique (le_trans (Fuse.cut_top ..).ge ((subtle_iff_air ..).mp r.top.2))
  · change ((o.duo.lo p.tag.yaw).airClaim _ _) = _
    rw [g.low]
    exact bot_unique (le_trans ((subtle_iff_air ..).mp r.bot.1) (Fuse.cut_bot ..).le)

private lemma neutralExact {n} {B : Board M D n}
    (r : e.program.Runs B) (b : e.program.cube B)
    (X : x.OK e.st) (u : ∀ v, PierPoint e x (B.obj v))
    (z : ∀ v, (x.sheet * B.obj v).tag.yaw = 0) :
    (o.toViewer.reader e.st.U).Exact (B.wl x.sheet) := by
  intro k
  let m := o.glassMonitor e.st ⟨g.dock.depth,g.dock.factor⟩
    (P := fun p => Lit e.st e.head p ∧ p.tag.yaw = 0)
    (fun h => g.laws.rules (g.valuable h.1)) (fun h => g.clearWindow h.1 h.2)
  refine (m.clear _ (fun v => ⟨(u v).lit,z v⟩) ?_ _).mpr
    (g.laws.toChecks.screen.primitive _ _ r b X (fun v => (u v).use)
      (fun v => (u v).live) k)
  intro v w h
  exact g.laws.valid.go x X (u v).use (u w).use (r.ok v) (r.ok w) (u v).live
    (u w).live (r.go h)

private def retag (x : Context M D) (b : D) : Context M D :=
  { x with pre := { x.pre with tag := { x.pre.tag with yaw := b } } }

omit [AddCommGroup D] [Serre.Available] g [OpenWater] [HarborCore] in
private lemma re_ok (X : x.OK e.st) (b) : (retag x b).OK e.st :=
  { X with parcel := { X.parcel with } }

variable {c : Convoy M D 1}

omit [OpenWater] [HarborCore] in
public lemma lock (z : e.head.lab c.fee = 0) (L : (c.board.wl x.sheet).Live e.head)
    (v w) :
    (x.sheet * c.board.obj v).tag.width = (x.sheet * c.board.obj w).tag.width ∧
    (x.sheet * c.board.obj v).tag.yaw = (x.sheet * c.board.obj w).tag.yaw := by
  have h := g.key.basic.heading
  have s v := (h.bright (L v)).1.supports
  apply g.key.inj _ _ _ _ (s v) (s w)
  change e.head.lab (_ + (_ + level v • _)) = e.head.lab (_ + (_ + level w • _))
  simp only [h.lab_add,h.lab_nsmul,z,smul_zero]

public lemma pulse_iso (a : e.loom.Candidate c) (z : e.head.lab c.fee = 0)
    (u : ∀ v, PierPoint e x (c.board.obj v)) :
    (mealMap e.st.U o.lamp (((c.board.map (bot_le (a := ⊤))).wl x.sheet.box).tape o.mask)).IsIso := by
  let y := retag x (-(c.board.obj ⊥).tag.yaw)
  have H v : (y.sheet * c.board.obj v).tag.yaw = 0 := by
    have h := (g.lock z (x := x) (fun w => (u w).live) v ⊥).2
    change _ + _ = _ + _ at h
    change 0 + -_ + (c.board.obj v).tag.yaw = 0
    rw [add_left_cancel h, zero_add, neg_add_cancel]
  have Y : y.OK e.st := re_ok (u ⊥).ok _
  refine Eddy.exact_iff.mp (g.neutralExact a.runs (.inr (.inl ⟨_,a,rfl⟩)) Y (fun v =>
    ⟨Y,(u v).use,(u v).packet,?_⟩) H)
  unfold Heading.Live
  rw [H]
  exact g.neutral (u v).live

end Guardian
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
