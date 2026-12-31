module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Relay.Snow.Frost
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.ReloadProof

/-! Making snow -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open Emission Supply PIT Probe Lab
variable {I : Type} [Serre.Available.{0}] {f : Starlight} {U : UFrame I}

private lemma weather [Db.Law] [BUP.Law] [U.CI]
    {F : Face} {m : f.records I} {O : Objective (f.years I) U F m}
    {g : Focus O} {e : Spool f U} {a : O.Scope}
    {d : O.Acc} {k : Mount e g} {r : Lens g} {u : a.Open} (x)
    (go : (∀ i, ∃ t : Flash x e.cast ((k.setup r u).eye i), t.Upright) →
      ∃ h : Reload d k r u, h.reel = x)
    (b) (code : Gear.code b = d) (shape) (post)
    (c : ∀ i, Iceblink.Cured k r u x b shape post i) :
    Nonempty (Iceblink d k r u) := by
  obtain ⟨h,rfl⟩ := go fun i => by
    obtain ⟨_,_,_,⟨_,t⟩,w⟩ := c i
    exact ⟨_,w _ t⟩
  exact ⟨h,b,code,shape,post,c⟩

variable [Forge.DialLaw] [DayLaw] [MovieLaw] [Gear.Gels]
    [TakeLaw] [CanvasLaw] [CastLaw] [PackLaw] [BareLaw]
variable [Theme.GrowLaw] [BookLaw] [Price.InitialAPI] [Stock.StepLaw] [Law.PortCriterion]

namespace Relay
variable [Db.Law] [BUP.Law] [U.CI]
variable {r : Relay f U}

lemma Snow.icy (s : r.Snow) (bf : f.Bright) :
    Nonempty (Iceblink (f.accel r.c r.A r.F r.G r.i) s.play.k s.play.l s.play.op) :=
  weather _ (s.curedPlay.reloading bf) _ r.accelerate_code rfl s.post (s.frozen bf)

end Relay

variable [CoreLaw] [MotionLaw]

lemma Relay.ice [Db.Law] [BUP.Law] [U.CI]
    (r : Relay f U) (bf : f.Bright) (a : r.H) {e : Spool f U}
    (k : Mount e a.focus) (l : Lens a.focus)
    {s : r.home.Scope} (v : s.Open) :
    Nonempty (Iceblink (f.accel r.c r.A r.F r.G r.i) k l v) := by
  have h := r.visit bf
  obtain ⟨b⟩ := h.src.find
  obtain ⟨d⟩ := h.tgt.find
  obtain ⟨p,-⟩ := h.visual
  obtain ⟨t,⟨j⟩⟩ := r.truss
  obtain ⟨one⟩ := currency b.ready.tails a.ready.tails
    (V := f.slow r.slow.r) (r.slow.r.ranked_scales _)
  obtain ⟨two⟩ := currency (f.vault_tails U) b.ready.tails t.scales
  have eqv : r.fold.IsEquiv := U.rankedFlat_isEquiv ..
  let snow : r.Snow :=
    ⟨⟨a,e,k,l,s,v,p⟩,b,d,one,t,eqv.full.preimageAI eqv.faithful (j.pre r.fold),two⟩
  exact snow.icy bf

omit [Serre.Available] in
theorem iceblinkLaw : IceblinkLaw where
  form {_ _ _ _ _ _ _ A p s F G i c} bf h v :=
    Relay.ice ⟨p,s,A,F,G,i,h,v,c⟩ bf

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
