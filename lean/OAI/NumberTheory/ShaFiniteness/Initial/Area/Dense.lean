module

public import OAI.NumberTheory.ShaFiniteness.Initial.Area.Restrict
public import OAI.NumberTheory.ShaFiniteness.Initial.Fuse.Picture

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Area

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Filter Topology
variable {D : Script} {S : Square D} [TapeTheory]

lemma Trial.final (T : Trial S) {t} (ht : 0 ≤ t) :
    len (S.pic T.test (T.leader t)) ≤ T.mu*len (T.leader t) := by
  refine le_of_tendsto' (S.tendsto_pic T.test (T.leader t)).len (fun w => ?_)
  obtain ⟨v,hv⟩ := exists_gt (max (w+T.B.cost) (t+T.mu))
  obtain ⟨hw,hv⟩ := max_lt_iff.mp hv
  exact (len_ev_sat_le T.B _ _ hw.le).trans (T.sec_final ht hv)

theorem dense (pnt : PNT.Basic) (h : S.Show)
    (c : S.Core (S.Frugal S.tape) S.pic) :
    S.Dense (S.Frugal S.tape) S.pic := by
  have ready (B : S.tape.Hist) (ha : B.Active) (hb : B.On (S.Frugal S.tape)) :
      S.Ready (S.Frugal S.tape) S.pic B :=
    ⟨⟨c,ha,hb⟩, hb.imp (fun _ hx => hx.1), hb.imp (fun _ _ s w => S.ev_le_pic s w _)⟩
  let T (B ha hb s) : Trial S := ⟨pnt,h,_,_,B,s,ready B ha hb⟩
  refine ⟨c, ⟨fun {B} ha hb s w => ?_⟩, (fun hx => hx.1), (fun {B} ha hb t ht => ?_)⟩
  · let z := T B ha hb s
    have k := z.translate (w-z.mu)
    rw [sub_add_cancel] at k
    exact k
  · have o := S.tape.opt_hn B t
    exact ⟨_, ⟨o.small, fun s => (T B ha hb s).final ht⟩, o, fun s =>
      ((S.ev s t).map_mono (o.sol_le_sat le_rfl)).trans (S.ev_le_pic s t _)⟩

end OAI.NumberTheory.ShaFiniteness.Area
