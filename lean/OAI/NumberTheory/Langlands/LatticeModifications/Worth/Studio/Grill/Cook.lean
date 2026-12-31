module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Studio.Grill.Pairing.Marinate
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Recital

/-!
# Singing in the year

The office prepares one common booth for any finite jobs from the
grill. Sticker comparator zero suffices here (the dust pressure is
already high enough); active stands on the whole requested sub-mask.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

open Filter _root_.Topology Set PIT Custodian Supply Wall Pillar

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {s : Spire l}
  {u : EaglePath s} {Ω : Mask S}
  {K : LabelKit} {R : RateAtlas K}
  {I : Type} {M : Machine I} {lm : Lamps M} {h : Holders lm} {b : Books h.gears}
  {H : Fleet R p} {t : Terrain l y}

namespace Studio
variable [Vent]
  {σ : Summit u Ω} {k : Crown u.D}
  {P : Parade H t b} {r : PIT.Station I} {D : Deck r.U}
  {paint : Paint S r} {z : Booklet h b s.Pair}
  (st : Studio σ k P r D paint z)

namespace Grill

open Summit
variable {st} {i : I} (g : Grill st i)

open Campaign Sampling
attribute [local instance] Airspace.imprintAction Airspace.duoAction Airspace.doubledAction

variable [Roofs]

abbrev anchor := st.office g.x

variable (tent : BoxTent S) (cap : ℕ → ℝ)

abbrev strip := tent.strip g.x.bus.r g.x.bus.U cap st.L.cone

variable {N : Type} {A : N → Badges} {fee : N → s.Pair → ℝ} {ap : N → ℝ}
  (play : ∀ j, g.Pairing (A j) (fee j) (ap j))

abbrev score :=
  g.x.bus.box.score (g.strip tent cap) g.act (st.pic g.day) g.cue g.w
    A fee ap (fun j => (play j).y.valid)

lemma stage :
    StageReady g.x.bus.r g.x.bus.v g.anchor.axis.watch st.L
      (g.score tent cap play) A (fun j => (play j).y.shelfFace) u.air.scene.duo where
  lim := g.x.listed.slots ▸ g.x.station.v
  legal := g.x.listed.slots ▸ g.x.station.legal
  sees := g.anchor.axis.seen
  active := g.anchor.active
  asks _ _ _ _ := rfl

lemma invoice (c : l.Imprint Ω) (hc : c.g () ∈ Ω ⊓ g.a) (x)
    (buy : ∃ j, 0 < (play j).price c x) :
    ∃ m, Invoiceable g.x.bus.U g.x.bus.r st.L (g.score tent cap play) tent cap m ∧
      ∀ j, g.w + fee j m = (play j).price c x := by
  obtain ⟨j,hj⟩ := buy
  obtain ⟨m,L,R,rfl⟩ := u.air.realize st.sound.valid.air c x
  have act := (play j).acts hc L R hj
  refine ⟨m,fun _ _ a b d => ⟨⟨a,b,d⟩,act⟩,fun k => ?_⟩
  rw [(play k).posted hc L R,act,mul_one,add_comm]

variable [VentLaw] [HaveLandings]

lemma recital :
    Recital (C := u.air.scene.duo) g.x.bus.r g.x.bus.v g.anchor.axis.watch
      g.anchor.views st.L (g.score tent cap play)
      A (fun j => (play j).y.listed.slots) (fun j => (play j).y.shelfFace)
      (ticketed l Ω (Ω ⊓ g.a)) (fun j => (play j).label) (fun _ => 0) where
  stage := g.stage tent cap play
  one := one_smul _
  finance j := (play j).desk.hot.toTreasurer
  thick := g.x.bus.thick
  regular j := (play j).regular
  capped j := (play j).capped
  lc j := (play j).lc
  comparator _ _ := IsLocallyConstant.const 0
  plateau j := (play j).plateau
  ap j := (play j).pos.le
  backed j := by
    intro T
    have rich : (play j).y.shelfFace.Rich (T.country _) := (play j).desk.rich_wharf
    have eq : (g.score tent cap play).hi j = T.bid _ (play j).label.atD :=
      (play j).high_bid
    rw [eq]
    exact ⟨rich,Registry.strikes_bid rich (play j).capped,
      Registry.strikes_free le_rfl,le_sup_left⟩
  supply δ hδ :=
    ⟨_,g.desk.ball,_,_,
     HaveLandings.ticketed_tame l σ.hΩ _ (fun _ hx => hx.1),
     g.budget.trades' g.late one_pos hδ,
     fun j => (play j).toll δ hδ⟩
  invoice := by
    refine ⟨tent,cap,?_⟩
    rintro c hc x ⟨j,buy⟩
    obtain ⟨m,h,e⟩ := g.invoice tent cap play c hc x ⟨j, (le_max_right ..).trans_lt buy⟩
    exact ⟨m,h, fun k => ⟨(e k).le.trans (le_max_left ..), fun _ => e k⟩⟩

lemma scores [RecitalLaw.{0,0,0}] :
    g.x.bus.box.Scores (g.strip tent cap) g.act (st.pic g.day) g.cue (· = g.w) := by
  rintro _ _ rfl _ _ _ _ _ _ play
  exact (g.recital tent cap (fun j => (play j).some)).served

lemma griddle [RecitalLaw.{0,0,0}] {d}
    (hd : g.x.bus.Act.{0} d) (dim : 0 < u.air.shape.duo.dim)
    {A B C f h' i' m N} (cat : CatWords A B C)
    (lag : lags (D.tray i) B A) (pm : 1 ≤ m)
    (x : g.Pairing A f m) (y : g.Pairing B h' 1) (w : g.Pairing C i' N)
    (e : f + h' = i') :
    let n := u.air.shape.duo.dim
    (reg D z i A).Griddle (reg D z i B) (reg D z i C)
      (holders h) (b.mul A B C) n (d n)
      f (σ.ticket g.n x.j x.f g.a) h' (σ.ticket g.n y.j y.f g.a)
      (σ.ticket g.n w.j w.f g.a) g.w m g.μ := by
  subst i'
  rw [← x.match_fee, ← y.match_fee, ← w.match_fee]
  have bill : g.cue.budget / u.air.shape.duo.dim.factorial = g.μ :=
    mul_div_cancel_right₀ _ (by positivity)
  rw [← bill, ← g.card]
  exact hd (st.recording g.day) (g.day.equipped.mono fun _ e => e.toStock)
    g.sound g.range g.pos
    (fun _ _ _ => ⟨_,st.L.goodCone,g.anchor.active.wing,g.scores _ _⟩)
    (by rw [g.card]; exact dim)
    cat (g.day.behind y.y.listed.sub x.y.listed.sub lag)
    ⟨x⟩ ⟨y⟩ ⟨w⟩ pm x.room y.room w.room

end Grill
end Studio
end OAI.NumberTheory.Langlands.LatticeModifications.Worth
