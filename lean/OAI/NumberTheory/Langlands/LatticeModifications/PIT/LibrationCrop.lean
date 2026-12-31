module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Chroma
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.LibrationHaze
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GreenThumb
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Prismatic

/-!
Green crop from vacant sowing and Moonlight.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace PIT
open scoped Ac
open Supply
variable {I D ι : Type} {M : Machine I} {s : Station I} {p : Lamps M}

namespace Libration.Phase
variable {a b : Sheet M.N D} {m : I → Marker} {f : Tape M a.box b.box} {Y}
 {g : Coins M Y} (q : Phase s m a b) (ink : ∀ᶠ i in s.U.f, Chroma (g i) (f.val i))

include q ink

private theorem lit : LitInk s g f := by
  obtain ⟨c, h, _⟩ := q.mass
  obtain ⟨d, hd⟩ := exists_gt c
  refine ⟨d, ?_⟩
  filter_upwards [ink, h.eventually (ge_mem_nhds hd), q.left.badge, q.right.badge]
    with i ⟨A, B, X, l, r, z⟩ e a b
  refine ⟨_, inferInstance, A, B, fun _ => m i, X, l, r, fun _ => (), z, fun j => ?_, ?_⟩
  · rw [← l.wd, ← r.wd]
    exact ⟨trivial, a.1 _, b.1 _, a.2.1.1, a.2.2⟩
  · rw [← Finset.sum_mul]
    apply le_trans _ e
    refine le_of_eq (congrArg (· * s.unit m i) ?_)
    exact Fintype.sum_equiv l.idx _ _
      (fun j => (M.bench i).rank_eq ((M.bench i).F.iso (l.pos j).aux))

theorem chroma [OpenWater] (hp : Aboard s p)
    (al : Allowed s.U s.K s.F Y) (sp : RoleSpare s.U Y) (asym : HasWidth s.U s.F Y 0)
    (vac : Patrol s (RoleSpare s.U) p g) :
    f.Neutral s p ∧ ∀ P : Plate p, Squeeze s a.tag.width a.tag.width P P → f.Fills s P P := by
  have t := q.lit ink
  have l := q.left.swarm hp.pad q.white
  have r := q.right.swarm hp.pad (q.width.symm ▸ q.white)
  exact ⟨t.neutral hp.toAdjusted hp.full l r vac, fun P h =>
    t.fills hp.toAdjusted hp.full l r (hp.sail.coversPatrol _ al sp asym vac _ _ h)⟩

end Libration.Phase

namespace Playbill
variable [OpenWater] [AddCommGroup D] {B : Playbill M D ι} {T : Turnip M}

theorem sown_neutral (setup : B.Setup) (valid : B.edict.head.Valid B.edict.st.F)
    (hp : Aboard B.edict.st p)
    (vac : ∀ x g, T.Nice B.grove.hedge x g → Patrol B.edict.st (RoleSpare B.edict.st.U) p g)
    {a b} (f : B.grove.edge a b) (u : T.Sown B.grove.hedge f.shoot)
    (d : D) (k : B.edict.Packet) (ha : B.roll.live (a, d) k)
    (mask : ∀ i, M.Mask i) :
    let t := (B.edgeMX (.horizontal f d) k).tape mask
    let x := (B.plate (a, d) k.val).tag.width
    t.Neutral B.edict.st p ∧ ∀ P : Plate p, Squeeze B.edict.st x x P P → t.Fills B.edict.st P P := by
  obtain ⟨q, x, g, n, ink⟩ := horizontal_chroma setup valid f u d k ha mask
  have usage := n.usage
  have width := n.width
  unfold Hedge.Using at usage
  rw [setup.station] at usage width
  rw [n.blank] at width
  exact q.chroma ink hp usage.toAllowed usage.spare.roleSpare width (vac x g n)

theorem Moonlight.green {v : Viewer M} (h : B.Moonlight v)
    (setup : B.Setup) (valid : B.edict.head.Valid B.edict.st.F)
    (hp : Aboard B.edict.st v.lamp)
    (vac : ∀ x g, T.Nice B.grove.hedge x g → Vacant B.edict.st v.lamp g)
    (eye : ∀ {a b} (f g : Shoot M a b), T.agrees f g →
      ∀ᶠ i in B.edict.st.U.f, (v.lamp i).eye.map ((f.val i).arr - (g.val i).arr) = 0) :
    B.GreenThumb T where
  unit f u d p ha hb := by
    have t := sown_neutral setup valid hp (fun x g n => (vac x g n).patrolAt _) f u d p ha v.mask
    exact h.unit _ _ _ ha hb t.1 t.2
  agrees f g a := h.agree_of_eye f g (eye _ _ a)

end Playbill
end PIT

end OAI.NumberTheory.Langlands.LatticeModifications
