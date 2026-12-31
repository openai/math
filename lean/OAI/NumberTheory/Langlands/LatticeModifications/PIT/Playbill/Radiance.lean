module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.Glint
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Viewport
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.LatticeModifications.Portrait.Clean.Profile

/-! # Lease through public edges -/

@[expose] public section

noncomputable section


-- Control reduction cost through PIT projection stacks
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill

open _root_.CategoryTheory

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  [CastLaw] {B : Playbill M D ι} {o : Office M D} {b : ℕ}
  (s : B.Stocked b)
  {x y : B.seeds.Obj}

include s

theorem across_leases {k}
    (w : Ward B.edict.st o.duo B.edict.head k)
    (f : B.Multiplier x y) (a : B.Across x y) : B.Leases o f := by
  intro t hx hy i
  have u := ((s.lit hx).valuable w.pad s.basic.heading).swarm
  have v := ((s.lit hy).valuable w.pad s.basic.heading).swarm
  have e : (B.plate x t.val).tag.yaw = (B.plate y t.val).tag.yaw := by
    rw [plate_yaw,plate_yaw,a.1]
  have l : (B.plate x t.val).tag.width ≤ (B.plate y t.val).tag.width := by
    rw [plate_width,plate_width]
    exact add_le_add_left a.2 _
  rw [Office.rate,Office.rate,← e,Bool.or_false]
  exact (w.holds _ _ (w.rates.zone hx) _ v.white l).2 _ u v _


theorem pays_natural
    (v : (o.lease B.edict.st).Admits B.edict)
    (r : (o.lease B.edict.st).Reads B.reader B.edict.st B.edict.head)
    {f : B.Multiplier x y} (d : B.Within f) (l : B.Leases o f)
    {t u : B.edict.Packet} (g : t ⟶ u)
    (h : B.roll.live x t) (i : B.roll.live x u)
    (j : B.roll.live y t) (k : B.roll.live y u) :
    B.roll.map x g ≫ B.pays f u = B.pays f t ≫ B.roll.map y g := by
  have a := B.edict.program.go_rep g
  obtain ⟨b,e⟩ := r.seq (s.lit h) (s.lit j) (s.lit k)
    (l _ h j) (s.toSetup.pass_packet v j k a)
  have n := (r.seq (s.lit h) (s.lit i) (s.lit k)
    (s.toSetup.pass_packet v h i a) (l _ i k)).2
  refine n.symm.trans (((r.same (s.lit h) (s.lit k) b ?_).2.symm).trans e)
  unfold Within at d
  exact (d.wl B.stamp.batch).interchange (Loom.uses a) s.regions


theorem glint_of [CanvasLaw] [Serre.Available.{0}] {k}
    (w : Ward B.edict.st o.duo B.edict.head k)
    (laws : o.Laws B.edict) (read : B.reader = o.reader B.edict.st.U)
    {Y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint B.reader.heart} {r}
    (h : Y.Good r) (c : Bright.Compass B.test Y.metal b) :
    B.Glint o Y b := by
  have t := s.correct
  have d := t.shadow h
  have v := laws.valid.toAdmits
  refine ⟨c,d,t.tail,fun _ g => (Test.clean s.rich.resolves).unique t.positive g d,
    across_leases s w, s.cast.pass v, ?_, ?_⟩
  · intro x _ _ g i j
    exact s.toSetup.pass_packet v i j (B.edict.program.go_rep g)
  · have m : (o.lease B.edict.st).Reads B.reader B.edict.st B.edict.head := by
      rw [read]
      exact (o.monitor _ laws.rules).reads (fun x => x.valuable w.pad s.basic.heading)
    intro x y p f a l
    apply (Test.clean s.rich.resolves).action t.positive (p.vertex _) (p.vertex _)
    intro _ _ g i j z z'
    exact (Y.up.map_comp ..).symm.trans
      ((congrArg Y.up.map (pays_natural s v m a l g i j z z')).trans (Y.up.map_comp ..))

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill
