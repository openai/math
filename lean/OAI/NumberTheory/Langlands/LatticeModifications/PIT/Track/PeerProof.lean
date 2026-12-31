module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Track.Across
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Track.FindSteppe

/-!
Peer principle from switching
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace Track

open Supply Band Cube Tariff Filter

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
    {D ι : Type} [AddCommGroup D] {d : Duplex p D} {h : Heading D ι}

private theorem usage_open {A r} (u : Usage s.U s.K s.F r A) :
    s.Open A := ⟨u.spare.roleSpare,u.regular⟩

variable (k : s.Adjusted) (w : Wealth M) (g : Swaps s p)
    (r : d.Rates s h) (q : d.Strict s)

include r q in
private theorem invoice {x y a T X}
    (h : Plus s T y X) (z : d.zone (x+y) a) (c : Bool) :
    Inv s x T (d.cut a c) X :=
  ⟨y,h,r.white z,q _ _ z c⟩

variable {n : ℕ} {Y : Fin n → I → Tokens} {E : Battery M} {z : Entry I D}

include k w r in
private theorem peer_out (f : ∀ j, StepOp (Y j) E) (u : Schedule.SetUp s z Y E)
    (quiet : Quiet s Y)
    (l : RunsFee s s.Open d h z.width z.yaw (fun j => Op.ofStep (f j))) :
    Peer.One s d h z.width z.yaw f where
  raises := l.raises
  pay {x a} b j c := by
    obtain ⟨A,m,o,t,e⟩ := find_peer k w (u.slices j) (r.white b)
    exact ⟨A,m,o,t,e,(reach_plain ..).mp
      (l.pay b j c A m o.toMark t e _ _ (plainAuth M o.plain) (plain_add o.plain (quiet j)))⟩
  cube x a b j := by
    have low : h.live x a := by simpa [level_low] using b ⊥
    obtain ⟨A,m,o,t,e⟩ := find_peer k w u.usage (r.white (r.zone low))
    exact ⟨A,m,o,t,e,(read_plain ..).mp
      (l.cube x a b A m o.toMark t e _ (fun v => receives_plain o.plain quiet v trivial) j)⟩

include g r q in
private theorem peer_in (f : ∀ j, StepOp (Y j) E) (u : Schedule.SetUp s z Y E)
    (quiet : Quiet s Y)
    (l : Peer.One s d h z.width z.yaw f) :
    RunsFee s s.Open d h z.width z.yaw (fun j => Op.ofStep (f j)) where
  raises := l.raises
  pay {x a} b j c B m o t e _ _ := by
    obtain ⟨A,_,o',t',e',low⟩ := l.pay b j c
    have s₁ := steppe ⟨o'.toMark,t'⟩ e'
    have s₂ := steppe ⟨o,t⟩ e
    have cross := g (u.slices j).toAllowed (usage_open (u.slices j)) s₁ s₂
    intro v w
    exact cross.edge (Op.ofStep (f j)) u.rank
      (invoice r q plus_empty (by rw [add_zero]; exact b) c)
      (invoice r q (u.slice j).restrict (l.raises _ _ b) c)
      (plainAuth M o'.plain) (plain_add o'.plain (quiet j)) v w ((reach_plain s _ _ (f j) A (addenda A (Y j)) _).mpr low)
  cube x a b B m o t e r' h' j := by
    obtain ⟨A,_,o',t',e',low⟩ := l.cube x a b j
    have s₁ := steppe ⟨o'.toMark,t'⟩ e'
    have s₂ := steppe ⟨o,t⟩ e
    have cross := g u.usage.toAllowed (usage_open u.usage) s₁ s₂
    have bill v := invoice r q (u.vertex v) (r.zone (b v))
    exact cross.layer (fun j => Op.ofStep (f j)) (fun _ => True) j u.rank (patches_of u.disj)
      (fun v _ => bill v false) (fun v _ => bill v true) (fun _ _ _ => trivial)
      (receives_plain o'.plain quiet) (fun v _ => h' v)
      ((read_plain s _ _ f A _ j).mpr low)

private theorem away {v : Vtx (n+1)} (e : 2 ≤ level v) : Away v := by
  intro w
  rw [level,Fin.sum_univ_succ] at e
  change 2 ≤ _ + level (Fin.tail v) at e
  rw [w,level_low] at e
  split at e <;> omega

include k w in
private theorem issue {need : Vtx n → Prop} {A T : I → Tokens} {x} {m}
    (a : Steppe s x T A m)
    (lit : ∀ v, need v → ∃ y, Plus s T y (fill Y v) ∧ s.F.White (x+y)) :
    ∃ r : ∀ i, Vtx n → Slip M i, Receives s need A Y r := by
  have b (v) : ∃ r : ∀ i, Slip M i, need v → Auth s (addenda A (fill Y v)) r := by
    by_cases n : need v
    · obtain ⟨_,y,t⟩ := lit v n
      obtain ⟨_,u⟩ := (a.more k y t).auth w
      exact ⟨_,fun _ => u⟩
    · exact ⟨plainPaper M A,fun h => (n h).elim⟩
  choose r hr using b
  exact ⟨fun i v => r v i,hr⟩

include k w g r q

theorem peer : Duplex.Peer s d h where
  runs f u quiet :=
    ⟨peer_out k w r f u quiet, peer_in g r q f u quiet⟩
  late f u sx cover := by
    constructor
    · intro test j h
      obtain ⟨A,m,a,o,fit⟩ := find_steppe k u.usage sx
      obtain ⟨r,t⟩ := issue k w (steppe_of_foot a o fit)
        (fun v n => ⟨_,u.gain_vertex v,r.white (cover v n)⟩)
      exact ⟨A,m,r,a,o,fit,t,test A m a o fit _ t j h⟩
    · intro back B m b o fit Z t hr j h
      obtain ⟨A,_,_,a,o',f',hr',low⟩ := back j h
      have cross := g u.usage.toAllowed (usage_open u.usage)
        (steppe_of_foot a o' f') (steppe_of_foot b o fit)
      have bill v n := invoice r q (u.gain_vertex v) (cover v n)
      exact cross.layer (ops f) Away j u.rank u.gain_patches
        (fun v n => bill v n false) (fun v n => bill v n true)
        (fun _ _ _ => away (by omega)) hr' hr low

end Track

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
