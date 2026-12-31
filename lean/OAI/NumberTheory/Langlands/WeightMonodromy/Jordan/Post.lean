module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Engine
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Kickoff
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.ReturnGeometry
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Delivery

/-!
# Propagating along networks

Small-scale opposition certificate (seal) everywhere we need it.
Large-scale launch and propagation for a given primed base at the anchor.

-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

lemma Sheet.Copies.comp {T V W : Tube.{0}} {P : Paper} {I : Tags}
    {X : Sheet T P I} {Y : Sheet V P I} {Z : Sheet W P I}
    {f : Beam T V} {g : Beam V W}
    (h : Y.Copies g Z) (k : X.Copies f Y) :
    X.Copies (g.comp f) Z :=
  fun _ ha => ((k ha).map g).trans (h ha)

variable {S : Spindle} {d : Dial} {t : Tape S d} {b : Run}
variable {T V : Tube.{0}} {g : Beam T V}
variable {p : Program t b} {G : Track}

namespace Program

lemma Issued.copy {X : Late T t.pad b} {Y : Late V t.pad b} {a z ρ}
    (s : p.Issued X a z ρ) (h : X.Maps g Y) :
    p.Issued Y a (g z) ρ where
  root := s.root.copy h.root
  core := s.core.copy s.root.bd h.root
  funded i l := (s.funded i l).copy (h.orbit i l)
  admits i l := (s.admits i l).copy s.root.bd (h.orbit i l)

lemma Primed.launch {X : Early T t.pad b} {c} (hc : p.Primed X c) (a m : ℕ) :
    ∃ z ρ, p.Ready X z ∧ (t.fee a).Launch X.root t.pref (p.fence X) c m z ρ :=
  let hd := p.primed_due X a
  ⟨_, _, (hc.add (hd.smul m)).toReady, rfl, rfl, hc.sat, hd.sat, rfl, rfl⟩

structure Tour (p : Program t b) (X : SmallNet G t.pad b)
    (z : Pt G.T1) (m : ℕ) (ρ : H) : Prop where
  bias : z = p.start X.toLaunchpad + m • X.anchor.root.flag t.base
  there : p.Won X.anchor.late z m ρ
  here : p.Won X.dest (G.path z) m ρ
  last : p.Won X.dest (G.gh (G.path z)) m ρ

lemma tour (issue : Issuance) (p : Program t b) (X : SmallNet G t.pad b)
    (small : SmallScale t) :
    ∃ z m ρ, p.Tour X z m ρ := by
  let m := p.factor + 1
  obtain ⟨z,ρ,hz,h⟩ := (p.start_primed X.toLaunchpad).launch 0 m
  have there := issue X.critical hz h.pay.le
  rw [small.flat] at h
  have here := there.copy X.path
  have opp := p.start_opposite X.toLaunchpad small.flush
  have final (g : Beam G.T1 G.T3) (copy : X.anchor.root.Copies g X.dest.root)
      (i : p.Issued X.dest 0 (g z) ρ) : p.Won X.dest (g z) m ρ := by
    refine ⟨i, h.after t.pref_base opp copy (Nat.lt_succ_self _) ?_⟩
    rw [← small.flat]
    exact i.loss
  refine ⟨z,m,ρ,?_, ⟨there, h.at_source t.pref_base opp⟩,
    final G.path X.path.root here,
    final (G.gh.comp G.path) (X.horiz.root.comp X.path.root) (here.copy X.horiz)⟩
  exact h.biased.trans (by rw [Fee.flat_due])

lemma large (issue : Issuance) (X : LargeNet G t.pad b)
    {c} (hc : p.Primed X.anchor c) (a m : ℕ) :
    ∃ z ρ, (t.fee a).Launch X.anchor.root t.pref (p.fence X.anchor) c m z ρ ∧
      p.Issued X.dest a (G.path z) ρ := by
  obtain ⟨z,ρ,hz,h⟩ := hc.launch a m
  have pay : ρ ≤ G.g2 z ⬝ (t.fee a).due X.middle.root :=
    h.pay.le.trans (G.g2.gain_to hz.bd (X.second.root.due _))
  exact ⟨z,ρ,h,(issue X.critical (hz.copy X.second) pay).copy X.third⟩

end Program

public theorem smallWin_of (issue : Issuance) : SmallWin := by
  intro S d t a G s X p
  obtain ⟨z,m,ρ,h⟩ := p.tour issue X s
  exact ⟨_,_,_,h.here⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

end

/-!
# Returning

Synchronize the biased launch on the small network to an appropriate
base for the large network. Given a posting, this lets us apply
conservation and transfer (`Stamp.transfer`) using a large enough
upgraded fee.

-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

lemma Sheet.daybreak {T : Tube.{0}} {Q : Paper} {I : Tags}
    (S : Sheet T Q I) (r) :
    Near (S.ev (dark r) + S.full) (S.ev (lit r)) := by
  refine S.near_add (budget_dark _) (budget_lit _) (budget_lit _) (fun n i m => ?_)
  change coneAdd _ (m.book (Reading.point ⊤)) = _
  rw [Reading.point_top]
  exact m.book.neg_add_full _

variable {S : Spindle} {d : Dial} {t u : Tape S d} {a b : Run} {G : Track}
variable {X : SmallNet G t.pad a} {Y : LargeNet G u.pad b}
variable {k : Cord a b} {r : Reduction u.pad t.pad} {p : Program t a} {q : Program u b}

namespace Coupled

variable (c : Coupled k r X Y) (w : Interlocks k r p q) (s : SmallScale t)
include c w

lemma link_low (i) :
    Shift (X.start.root.rail s.modest) (q.fence Y.start.toEarly)
      1 (p.lowScore X.start i) (q.lowScore Y.start i) := by
  have xs := X.start.toRoot (X.start.low (p.low i))
  have ys := Y.start.toRoot (Y.start.low (q.low i))
  refine ⟨xs.rail_ev s.modest (budget_dark _), (q.low_primed _ _).sat, ?_⟩
  rw [one_pt, one_pt]
  refine (Near.add .rfl xs.full).trans (Near.trans ?_ (Near.add .rfl (ys.flag u.pref)).symm)
  obtain ⟨f,hf,he⟩ := w.low i
  obtain ⟨_,hs,h⟩ := c.low _ _ _ hf
  refine ((X.start.lo _).daybreak (p.eraser i)).trans ?_
  refine (h.near (budget_lit _)).trans ?_
  refine (hs.lit_eq (along f (p.eraser i))).symm.trans ?_
  refine ((Y.start.lo _).near_add (budget_dark _) (budget_lit _) (budget_lit _) ?_).symm
  intro n j m
  change coneAdd _ (m.book (signal u.pref n j).point) = _
  rw [u.signal_pref]
  exact he n j m

lemma link_start :
    Shift (X.anchor.root.rail s.modest) (q.fence Y.anchor)
      (Fintype.card S.ι) (p.start X.toLaunchpad) (q.start Y.toLaunchpad) :=
  (Shift.aggregate (c.link_low w s) (X.start.root.rail_p _)
    (q.flag_sat _ le_rfl)).map (X.move.root.rail _) (q.fence_copy Y.move)

variable {x : Pt G.T1} {m : ℕ} {ρ : H}

lemma link_tour (hx : p.Tour X x m ρ) :
    ∃ y, q.Primed Y.anchor y ∧
      Shift (X.anchor.root.rail s.modest) (q.fence Y.anchor) (Fintype.card S.ι) x y := by
  have e : r.pullK t.base = u.reserve := congrArg Fee.reserve (w.fee 0)
  have ex : Near (Y.anchor.root.flag u.reserve) (X.anchor.root.flag t.base) := by
    rw [← e]
    exact c.root.flag _
  have b := (q.primed_flag Y.anchor u.base_reserve).smul m
  rw [hx.bias]
  exact ⟨_, (q.start_primed Y.toLaunchpad).add b,
    (c.link_start w s).add ((X.anchor.root.rail_flag s.modest t.base).smul m) b.sat (ex.symm.smul m)⟩

end Coupled

public theorem returnEngine_of (issue : Issuance) : ReturnEngine := by
  intro S d t u a b G X Y p q k r s c w J J' _ _ f f' A post
  obtain ⟨soft,active,g,hg,le⟩ := post
  let v := max p.coreCost (p.price J)
  have hk : p.coreCost ≤ v+1 := (le_max_left ..).trans (Nat.le_succ v)
  have hj : p.price J ≤ v+1 := (le_max_right ..).trans (Nat.le_succ v)
  obtain ⟨x,m,ρ,hx⟩ := p.tour issue X s
  obtain ⟨y,hy,shift⟩ := c.link_tour w s hx
  let N := Fintype.card S.ι * q.factor + 1
  obtain ⟨z,σ,hz,out⟩ := Program.large issue Y hy v N
  have loss : (u.fee v).Loss Y.dest.root u.pref (G.path z) σ q.factor := out.loss
  have here := hx.here.stamp s hk
  have last := hx.last.stamp s hk
  let F := t.upgrade v
  have good := (t.soft_vault soft).good
  have inside : t.vault A ≤ blanket F.base := t.vault_inner _
  obtain ⟨D,C,sync,finer,copy⟩ := c.late _ _ f'.late f.late g hg

  -- On large side.
  have plus : (r.fee F).Admits (f'.sheet Y.dest) (G.path z) σ
      (r.pull (along g (t.vault A))) (q.price J') := by
    have wi := r.pull_mono (show along g (t.vault A) ≤ blanket F.base from fun _ _ => inside _ _)
    have result := out.payload f' Y.final
    have funds := out.funded_payload f'
    rw [← w.fee] at result funds
    exact result.larger funds le (r.good (good.along g)) wi

  -- Conserving and transferring (from large to small).
  rw [← w.pref, ← w.fee] at hz loss
  have trans := (hx.there.stamp s hk).transfer hz shift c.root X.path.root
    (Y.third.root.comp Y.second.root) here (Nat.lt_succ_self _) loss
    sync (X.dest.toRoot D)
    (good.along g) (fun _ _ => inside _ _) plus

  -- Passing horizontally to the scene of the original request.
  have bd : Bd (G.path x + N • F.due X.dest.root) :=
    hx.here.proof.bd.add ((s.modest.due _).smul N)
  have passed := (trans.coarser bd finer good inside).copy bd copy
  exact hx.last.dispatch s X.final f hk hj soft active
    (passed.change s.modest (here.move X.horiz.root last N))

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
