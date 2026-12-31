module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Session.Twin.Visit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Weave
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Vault.Join
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Launching a placement

A pack exhibits a session room on a chosen wire X. We can choose hardness
data on the wire to observe the price on a particular twin placement.
These observations compose through pair and spectator.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open ArithmeticIntersections Arith Spindle Tender Filter Topology
open Matrix

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {R : Arith} [R.Ambient]
  {G : Type} [Group G] [TopologicalSpace G]
  {D : R.wires.SubRightAct (TimeGroup G)}
  {M : ModeAlg} {L : Arc M (Clear U R)}
  {g : Gallery L} {A B : Shape}
  {X Y Z C E F : Clear U R}
  {s : Session g A.pos} {t : Session g B.pos}
  {a : Nozzle D X} {b : Nozzle D Y}

namespace Vault

variable (Q : Vault D L)

/-- Play a pulse in a twin placement. -/
def Launch (P : Pack s E X) (T : s.Twin) (p : A.pos → Bool)
    (r : Q.H.Pulse A) (a : Nozzle D X) : Prop :=
  ∃ (a' : Nozzle D X) (e : IsoA X (Q.hold s.scene E)),
    e.hom ≫ₐ Q.board s.scene E = P.load ∧
    Fold a' (Q.broadcast s.scene E r (T.play p)) e ∧
    Settles a' a

variable {Q}
namespace Launch
variable {P : Pack s E X} {T : s.Twin}
variable {p : A.pos → Bool} {r : Q.H.Pulse A}

lemma hard (h : Q.Launch P T p r a) : Hard a := by
  obtain ⟨_,_,_,_,h⟩ := h
  exact h.hard

variable [OnClock D] [NozzleAPI] [U.CI]

lemma bid (h : Q.Launch P T p r a) (J : CutTilt (Sb (s.scene.amb ⊗ₒ E))) (z : ℝ) :
    Q.voice.bid s.scene r (T.play p) z J =
      buy a z (J.refMap P.load.pull) := by
  obtain ⟨a',e,hf,hk,hl⟩ := h
  have eJ : J.refMap (Q.board s.scene E).pull =
      (J.refMap P.load.pull).refMap e.hom.push := by
    rw [← CutTilt.refMap_comp, ← hf]
    simp [Function.comp_def, Mor.seq_pull, e.hom_epic.push_pull]
  simp only [voice]
  rw [eJ, hk.buy_eq hl.soft, s.total, div_one]
  exact hl.same ..

variable [ChargeTensorAPI]

lemma price [PriceTheorem] (h : Q.Launch P T p r a)
    {m : Machine L.P} {d : Book g A.pos m} (hd : d.support ⊆ T.clear p)
    (J : CutTilt (Rule m E)) (hj : J.Uses L.Formula) (z : ℝ) :
    buy a z (J.refMap (P.read d)) =
      Q.voice.price d.X (d.aim * Q.H.column r) z J := by
  erw [← T.report p (PriceTheorem.priced Q.audible) hd r z J hj, Voice.report, h.bid,
    ← CutTilt.refMap_comp, funext (P.read_eq (T.sees p hd))]
  rfl

omit [OnClock D] [NozzleAPI] [U.CI] in
lemma amp (h : Q.Launch P T p r a) (F) :
    Q.Launch (P.amp F) T p r (a.tensor (.idle ..)) := by
  obtain ⟨a',e,hf,hk,hl⟩ := h
  let c := Nozzle.idle D F
  let u := (e.tensor (.refl F)).trans (tAssoc ..)
  refine ⟨a'.tensor c,u,?_,?_, hl.tensor (hard_idle _).settles
    (hl.small.tensor (hard_idle _))⟩
  · simp only [Pack.amp, u, ← hf]
    unfold board; strings
  · rw [broadcast, ← idle_tensor]
    exact (hk.tensor (.refl _)).trans (.assoc ..)

omit [TopologicalSpace G] [OnClock D] [NozzleAPI] [U.CI] [ChargeTensorAPI] in
private lemma fold_cross (a : Nozzle D X) (b : Nozzle D Y)
    (c : Nozzle D Z) (d : Nozzle D C) :
    Fold ((a.tensor b).tensor (c.tensor d)) ((a.tensor c).tensor (b.tensor d))
      (tInterchange ..) :=
  (Fold.assoc ..).trans <|
    ((Fold.refl _).tensor ((Fold.assoc ..).symm.trans
      (((Fold.braid ..).tensor (.refl _)).trans (.assoc ..)))).trans (Fold.assoc ..).symm

lemma pair {P' : Pack t F Y} {T' : t.Twin} {r' : Q.H.Pulse B}
    (z : (A.pair B).pos → Bool)
    (h : Q.Launch P T (z ∘ Sum.inl) r a)
    (h' : Q.Launch P' T' (z ∘ Sum.inr) r' b)
    {w} (hw : Q.Chord r r' w) :
    Q.Launch (P.pair P') (T.pair T') z w (a.tensor b) := by
  obtain ⟨a',e,hf,hk,hl⟩ := h
  obtain ⟨b',e',hf',hk',hl'⟩ := h'
  let u := (e.tensor e').trans (weave (Q.H.linkIso s.scene t.scene) E F)
  have hm : Fold (a'.tensor b')
      (Q.broadcast (s.pair t).scene _ w ((T.pair T').play z)) u := by
    rw [broadcast, ← idle_tensor, Session.Twin.play_pair]
    exact (hk.tensor hk').trans ((fold_cross ..).trans
      ((hw.fold _ _ s.here.green t.here.green).tensor (.refl _)))
  refine ⟨a'.tensor b', u, ?_, hm, hl.tensor hl' (hm.symm.soft
    (Q.broadcast_soft _ _ (s.pair t).here.green _)).small⟩
  simp only [u, Pack.pair, ← hf, ← hf']
  refine Eq.trans (b :=
    (e.hom ⊗ₐ e'.hom) ≫ₐ (tInterchange ..).hom ≫ₐ
      (((Q.H.linkIso s.scene t.scene).hom ≫ₐ Q.H.dock _) ▷ₐ (E ⊗ₒ F))) ?_ ?_
  · unfold weave board
    strings
  · rw [← Q.sound.pair]
    unfold weave board tInterchange
    strings

end Launch
end Vault
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
