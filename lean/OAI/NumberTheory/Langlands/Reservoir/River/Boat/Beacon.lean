module
public import OAI.NumberTheory.Langlands.Ballast
public import OAI.NumberTheory.Langlands.Reservoir.River.Ping
import OAI.NumberTheory.Langlands.Reservoir.River.PingFit
public import OAI.NumberTheory.Langlands.Price.InitialAPI
import OAI.NumberTheory.Langlands.BenchNear
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee
import OAI.NumberTheory.Langlands.LatticeModifications.Certify
import all OAI.NumberTheory.Langlands.WaterwayChime
public import OAI.NumberTheory.Langlands.Reservoir.River.Boat.Beach

/-! Making a flotilla from a lit playbill and muffled piers. -/

public section
namespace OAI.NumberTheory.Langlands.Reservoir.River.Boat

open scoped Ac
open LatticeModifications PIT Bench DG _root_.CategoryTheory Filter

variable {I δ ι : Type} [AddCommGroup δ] {R : River I} {b : R.Boat} {F : Folio b.M δ ι}
  [Serre.Available.{0}] [Wires.ExtensionKit.{0, 0}]
  {w : Width}


private lemma calm {U : UFrame I} {a : R.thread U} {g : Mor a a} {d : ℝ} (wd : w.val ≤ d)
    (h : R.Rock U g d) :
    (R.eye U w).see.map g = 0 := by
  rw [← (R.eye U w).passive]
  unfold Setting.arr
  refine ((R.eye U w).plan.map_congr_ae _ _ ?_).trans ((R.eye U w).plan.map_zero _ _)
  exact h.annual.mono fun i e => e.delay.mono wd


variable [Db.Law] [BUP.Law] [F.U.CI]
  {L : Lab ι} {m : Seal.Mode} {l : F.Liner (R.eye F.U w)}
  {e : Performance (F.venue L m).C F.thread}
  {q : (R.eye F.U w).Watts} {r : (l.glass L m).Ready}

lemma beacon (t : Tidal (F.venue L m)) (s : (l.wind q r).Lights e) :
    Bay (F.venue L m) e ∧ Still e w := by
  obtain ⟨_, h, _⟩ := s.plays
  have eq {a b : F.thread} {f g : Mor a b} (k :
      (R.eye F.U w).see.map f = (R.eye F.U w).see.map g) (X) :
      e.ripple f X = e.ripple g X :=
    congrArg Mor.untri (h.maps _ f g k)
  refine ⟨⟨t, fun _ hz => ⟨fun a => s.revel.factor a hz, fun {a b f g} ht => eq ?_⟩⟩, ?_⟩
  · rw [← Setting.passive, ← Setting.passive]
    exact Setting.same _ ht
  · intro d l a g hg X
    exact (eq ((calm l hg).trans (AF.map_zero ..).symm) X).trans (e.ripple_zero ..)

lemma flotilla [Brew] [Rollout.Tools] [CanvasLaw] [Price.InitialAPI]
    {d} (v : F.studio.Valid L d)
    (s : (l.wind q r).Lights e) (n : l.Bare)
    (bank : ∀ᶠ i in F.U.f, (R.bench i).S.Bank (F.hedge.region i)) :
    Still e w ∧
    (Wet w (F.venue L m) e (F.gen L m) →
      Flotilla w (F.venue L m) e (F.gen L m)) := by
  have t : Tidal (F.venue L m) := by
    intro z y hz hy
    obtain ⟨_, p, f⟩ := Lab.Pos.exists_fitsC hz (y-z)
    exact ⟨_, Real.exp_nonneg _, (v.bench m).mass_cost hz hy p.le f⟩
  obtain ⟨bay, still⟩ := beacon t s
  obtain ⟨_, p, _⟩ := s.plays
  obtain ⟨sails, riv⟩ := beach n (v.scan m)
  have k : Nonempty F.hedge.Oar :=
    ⟨⟨p.op.clear, fun i => Classical.epsilon (fun a => (R.bench i).S.act a ⊤ ≤ F.hedge.region i),
      bank.mono fun _ b => Classical.epsilon_spec b⟩⟩
  refine ⟨still, fun wet => ?_⟩
  have br : Breakwater (C := (F.venue L m).C.triCat) (F.gen L m) w := by
    intro d dp dw x
    obtain ⟨_, _, pr, _⟩ := wet ⟨d, dp⟩ dw x
    exact ⟨_, _, pr⟩
  refine ⟨bay, still, br, sails, riv, ⟨deck _ p v.tail⟩, k, fun x => ?_⟩
  obtain ⟨z, hz, a⟩ := v.tiny m Unit (fun _ => x) (by norm_num : (0:ℝ) < 1/4)
  exact ⟨z, hz, Cuts.high_ge _ (a ()).1, (a ()).2⟩

lemma beacon_ping [Brew]
    (t : Performance (D F.U R.P w) F.thread)
    (amp : q.wick.Amplifies (R.eye F.U w).coin t)
    (disp : (l.wind q r).Displays e t) (p) :
    Ping (F.venue L m) w e ((l.glass L m).atEye p) := by
  obtain ⟨h⟩ := disp p
  have add : ((l.glass L m).atEye p).Additive := inferInstance
  refine ping q t amp _ ?_ (@sync_mod _ _ _ _ _ _ _ e t _ add h)
  let G := l.glass L m
  let V := F.studio.test.atPacket G.Y.metal.C p
  exact ⟨G.look ≫ V.arr, ⟨DMap.hComp G.look V.arr ≪≫ Functor.isoWhiskerLeft _ V.hArr⟩⟩

end OAI.NumberTheory.Langlands.Reservoir.River.Boat
