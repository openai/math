module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Bill.Valid.Slab
public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Kit
public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Recipe.Today
public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Team
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Band.TokenBand
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Applying the signed slab test
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bakery

open PIT Pillar Supply

variable {I σ : Type} {M : Machine I} {s : Station I} {p : Lamps M}
    {H : Type} [AddCommGroup H] {O : Orchard σ}
    {D ι : Type} [AddCommGroup D]

open Cube Wall Filter Orchard.Prices

namespace Bill.Valid

variable {R : Roster} {S : Wall.Shape R} {τ : Type}
    [Finite τ] {Q : Counter S τ} {v : Viewer M}
    {q : Annual s v.lamp O H} {r : Recipe q D}
    {h : Heading D ι} {c : Bill r Q}
    (b : c.Valid h) (g : r.Valid h)
include b

include g

lemma late [WageKit] (rdy : q.Ready) (t : Mild s)
    {n : ℕ} {w f} {Y : Fin n → I → Tokens} {E : Battery M}
    {op : ∀ j, StepOp (Y j) E}
    (cap : q.Capped) (team : Team s w Y) (spare : RoleSpare s.U (full Y))
    (ride : r.Rider O.native (r.native w f) w f op)
    (hot : c.Hot w f)
    (d x a) (safe : c.Safe d x a)
    (cover : Band.Covers h.live n (c.debit d) x a w f) :
    Band.Late s (RoleSpare s.U) r.duo (c.debit d) x a f (fun j => Op.ofStep (op j)) := by
  intro A m foot role fit Z receipt auth k hk
  let u := s.temper (fun i => (A i).width)
  let T := c.price.slab q.W n (c.label (u,a)) d (c.label (s.here w,f))
  have pair : T.Pairable := b.slab_pair rdy.window ride.ample hot
    (Station.variety_near foot.width) safe cover
  have fee (i) : T.a i = r.fee (Band.yaw (c.debit d) a f i) := by
    change c.price.fee (slabLabel Q _ _ _ i) = _
    rw [b.label_slab,b.fee]
  let aper (i : Vtx (n+1)) := r.aperture (Band.yaw (c.debit d) a f i)
  have hi : q.high T aper = _ :=
    funext fun i => show q.plate _ _ = r.duo.hi (Band.yaw (c.debit d) a f i) by rw [fee]; rfl
  have lo : q.low T aper = _ :=
    funext fun i => show q.plate _ _ = r.duo.lo (Band.yaw (c.debit d) a f i) by rw [fee]; rfl
  rw [←hi,←lo]
  let B i j := Z j i
  have block i : B i = fun j => A j ∪ fill Y (back i) j := by
    unfold B Z; rw [Band.fill_gains_drop]; rfl
  have ax (j : Fin n) : T.axis j.succ = some (r.native w f) := by
    change (if j.succ = 0 then none else some
      (c.price.note (c.label (s.here w,f)))) = _
    rw [ite_eq_right j.succ_ne_zero]
    exact congrArg some (Orchard.Note.ext (b.width _ _) (b.fee _ _))
  have walk := team.walks t
  obtain ⟨X,play,voucher⟩ := ride.play
  refine (WageKit.ledger rdy).slab O.native t.lax cap T pair rfl aper B m receipt
    ?_ ?_ op X team.plain play ?_ k (show 2 ≤ k-1 by omega)
  · intro i has
    have away := isAway (back_pos has).1
    have z := (g.live (cover i away)).1
    have wf := walk.fill t.union (team.trim_empty t) (back i)
    have i_fit := fit.fill (back i)
    have mile := foot.mile.merge t.union wf.toStride i_fit
    rw [← block] at mile
    have mark := mile.mark (g.white z)
    refine ⟨⟨g.current z mark, ⟨_, mark⟩, ?_, auth _ away⟩, ?_⟩
    · rw [block]
      exact role.union (spare.mono (Eventually.of_forall (fill_within Y _)))
    · rw [block]
      change c.price.width (slabLabel Q _ _ _ i) = _
      rw [b.label_slab, b.width, Annual.z, foot.width.temper_joined wf.width i_fit.disj,
        map_nsmul]
      rfl
  · intro i j e _
    unfold aper
    rw [b.aperture_slab g, b.aperture_slab g, block j, block i, back_eq e]
    exact ⟨rfl,rfl⟩
  · intro j
    refine ⟨_,_,ax j,voucher j, ?_⟩
    intro i z e _
    have h := back_step e
    rw [block i,block z]
    refine ⟨?_,fit.after_fill walk h.src,?_⟩
    · unfold aper
      rw [b.aperture_slab g,b.aperture_slab g,h.edge.level,succ_nsmul,add_assoc]
    · apply Eventually.of_forall
      intro i
      dsimp only
      rw [fill_after Y h, Finset.union_assoc]

end Bill.Valid

end OAI.NumberTheory.Langlands.LatticeModifications.Bakery
