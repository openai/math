module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Expense
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Tone
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Setlist

/-!
# Terminal exact upgrade
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open _root_.Topology
open Filter hiding map_top map_bot map_inf map_sup

variable {t : Terrain} {R : Type} [CommRing R] {Q : Quest t R} {W : Campus t}

namespace Draft

variable {s : Song Q} {D : W.Kiosk}

def Perfect (x : Draft s D) : Prop :=
  ∀ p j c, s.request p j c → x.err p j c = 0

lemma Perfect.fits {x : Draft s D} (h : x.Perfect) (n) : x.Fits n :=
  fun p j _ c r => (h p j c r).trans_le (tol_pos n).le

lemma Perfect.push {x : Draft s D} (h : x.Perfect)
    (E : W.Kiosk) (u : D.Push E) :
    (x.push E u).Perfect := fun p j c r => by rw [err_push,h p j c r]

lemma Perfect.loud {x : Draft s D} (h : x.Perfect) :
    ∃ y, Loud Q.c s.k D.toDesk y ∧ x.cut = y.cell := by
  have eq (p j c) (w : s.request p j c) :
      c.left.eval (x.mic p 0) (x.mic p j) = c.right.eval (x.mic p 0) (x.mic p j) :=
    dist_eq_zero.mp (h p j c w)
  obtain ⟨q⟩ := good_prime t
  let f := pb (D.read q 0)
  obtain ⟨y,e⟩ := Label.decode x.cut f.toBoundedLatticeHom f.inj
    (x.mic q 0) (x.mic q 0) (fun _ => rfl) (fun c ne => eq q 0 c (s.wants _ _ c ne))
  refine ⟨y,⟨?_,?_⟩,(funext e).symm⟩

  · intro p j c b
    simp only [listen,Event.Splits,Label.ev_yes,Label.ev_no,Label.push_cell,e]
    exact eq p j (.split b c) trivial
  · intro p j b c n
    rw [Label.atom,Label.atom,e,e] at n
    by_contra ne
    exact n (eq p j (.meet b c) ne)

lemma passes {a : Tour W} {x : ∀ i, Draft s (a.d i)} {E : W.Kiosk}
    {y : Draft s E} (p)
    (P : Campus.Pass (fun i => (a.d i).wheel p) (E.wheel p) UFrame.omega.ultra)
    (h : ∀ j C, P.rel (fun i => (x i).mic p j C) (y.mic p j C))
    (j c) :
    Tendsto (fun i => (x i).err p j c) late (𝓝 (y.err p j c)) := by
  have r t : P.rel (fun i => (x i).run p j t) (y.run p j t) := by
    induction t with
    | a _ => exact h _ _
    | b _ => exact h _ _
    | bot => exact P.bot
    | top => exact P.top
    | sup _ _ l k => exact P.sup l k
    | inf _ _ l k => exact P.inf l k
  have u := r c.left
  have v := r c.right
  exact ((P.tendsto u).sub (P.tendsto (P.inf u v))).add
    ((P.tendsto v).sub (P.tendsto (P.inf v u)))

end Draft

lemma Song.Sharp.endgame [Finite R] {s : Song Q} (g : s.Sharp W) :
    ∃ (D : W.Kiosk) (x : Draft s D), D.Saturated ∧ x.Perfect := by
  obtain ⟨a,z,f,h⟩ := g.sequence
  obtain ⟨E,t,e⟩ := g.world.terminal UFrame.omega.ultra UFrame.omega_le_atTop
    a.d (Set s.A) (fun i => (z i).cut) (by
      intro C ε p
      obtain ⟨c,r⟩ := h ε p
      exact ⟨c,r.mono fun _ u => u C⟩)
  let y : Draft s E := ⟨t⟩
  have k : y.Perfect := by
    intro p j C w
    obtain ⟨P,r⟩ := e p
    exact tendsto_nhds_unique (Draft.passes (x:=z) (y:=y) p P r j C)
      (a.errs z f (fun _ => p) j C (Eventually.of_forall fun _ => w))
  obtain ⟨D,u,sat,_⟩ := g.world.saturation E
  exact ⟨D,_,sat,k.push D u⟩

abbrev post (D : W.Kiosk) : Tour W := ⟨fun _ => D⟩

abbrev record {A : Type} (D : W.Kiosk) (x : Label D.S.Single A) : Label (post D).S A :=
  x.push (Shard.still D.S).toBoundedLatticeHom

lemma Song.Sharp.chosen [Finite R] {s : Song Q} (g : s.Sharp W) :
    ∃ (D : W.Kiosk), ∃ x, D.Saturated ∧ Loud Q.c s.k D.toDesk x ∧
      (post D).Track s (record D x) := by
  obtain ⟨D,z,h,p⟩ := g.endgame
  obtain ⟨x,k,e⟩ := p.loud
  obtain ⟨y,t,r⟩ := (post D).decode (fun _ => z) p.fits
  refine ⟨D,x,h,k,?_⟩
  have b : record D x = y := by
    ext C
    change ordinary.see (fun _ => x.cell C) = y.cell C
    rw [← e]
    exact congrFun r C
  rwa [b]

lemma record_rank {A : Type} (D : W.Kiosk) (x : Label D.S.Single A) (d) :
    rk ((record D x).atom d) = rk (x.atom d) :=
  (Shard.still D.S).rank _

lemma record_beat {A : Type} [Finite A] (D : W.Kiosk) (x : Label D.S.Single A)
    (E : W.Kiosk) (l : D.Push E) (p j) :
    Shard.still (E.wheel p) (l.w p (beat D.toDesk x p j)) =
      let f : (post D).Maps (post E) := ⟨fun _ => l⟩
      let y := f.send (record D x)
      ((post E).ear (fun _ => p) 0 y).agree ((post E).ear (fun _ => p) j y) := by
  dsimp only [Label.agree]
  change Shard.still (E.wheel p) ((pb (l.w p)) (beat D.toDesk x p j)) = _
  rw [beat,send_iSup,send_iSup]
  refine iSup_congr fun d => ?_
  rw [map_inf,map_inf]
  have e k : pb (l.w p) (D.read p k (x.atom d)) =
      E.read p k (l.s (x.atom d)) := l.w_read ..
  rw [e,e]
  rfl

namespace Song.Sharp

open ArithmeticIntersections

variable [Finite R] {s : Song Q} (g : s.Sharp W) {D : W.Kiosk} {x : Label D.S.Single s.A}
  (h : (post D).Track s (record D x))

include g h

lemma sync (E : W.Kiosk) (l r : D.Push E) (f : Desk.Fusion l r) (p j) :
    l.w p (beat D.toDesk x p j) = r.w p (beat D.toDesk x p j) := by
  obtain ⟨J,u,sat,_⟩ := g.world.saturation E
  obtain ⟨q,op⟩ := strong_exists sat
  let a : Tour.Jam (post D) (post D) (post J) :=
    ⟨fun _ => ⟨u.comp l,u.comp r,f.push u,q,op⟩⟩
  have k := a.mixed (record D x) (record D x)
  have l' := a.l.receive h
  have r' := a.r.receive h
  apply (pb (u.w p)).inj
  change (u.comp l).w p _ = (u.comp r).w p _
  apply (Shard.still (J.wheel p)).inj
  rw [record_beat D x J,record_beat D x J]
  exact le_antisymm (a.best.agree_le g l' r' k (fun _ => p) j)
    (a.best.agree_le g r' l' k.symm (fun _ => p) j)

lemma record_iid {q : D.Pair} (op : q.StrongOptimal) (b d) :
    rk (q.bridge (fun p => D.read p 0 (x.atom b) ⊓ D.read p 1 (x.atom d))) =
      rk (x.atom b) * rk (x.atom d) := by
  let m : (post D).Session := ⟨fun _ => q⟩
  have k : (post D).Best m := fun _ => op
  have t := k.iid g h b d
  rw [record_rank,record_rank] at t
  let lo : D.roll.pred Packet.Mat.one := fun p => D.read p 0 (x.atom b)
  let hi : D.roll.pred Packet.Mat.one := fun p => D.read p 1 (x.atom d)
  change rk (q.bridge (lo ⊓ hi)) = _
  rw [q.bridge.app_inf]
  unfold lo hi
  rw [← q.low_sf,← q.high_sf,← (Shard.still q.ambient).rank]
  exact t

omit h in
lemma setlist : Nonempty (Setlist Q.c Q.r W) := by
  have := g.nonempty
  obtain ⟨D,x,sat,l,h⟩ := g.chosen
  obtain ⟨v,p,a⟩ := sat.horizon
  refine ⟨{ A := s.A, k := s.k, symm := s.symm, small := s.small,
            D := D, x := x, loud := l, probe := v, large := p,
            sync := g.sync h, pos := ?_, iid := ?_ }⟩
  · intro b
    rw [← record_rank D x]
    exact Tour.rank_pos (g.atom h b)
  · intro b d f hf u v hw s
    obtain ⟨q,op,Q⟩ := a u v hw s
    rw [← g.record_iid h op]
    exact Q _ f hf

end Song.Sharp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
