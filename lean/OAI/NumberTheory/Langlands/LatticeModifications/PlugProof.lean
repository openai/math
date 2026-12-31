module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Word.Plug
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cask

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Wall Shape.Rattle AG Filter

public lemma Diadem.dual_price
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {I : Type} [Fintype I] [DecidableEq I]
    {g : Rise l I} {D : Diadem g} {op : D.Opens}
    {f : (D.rattle op).Flame D.A} (ok : f.Ok) (hb : D.A.Body)
    {B} {m n} {p : (D.rattle op).Roll D.A f.M B m n} (h : p.Fair f)
    {O} (X : D.A.Cell O) (hx : f.On X)
    (y : g.Palette) :
    ∃ L, p.Quote (g.width g.base (y false)) (g.width g.top (y true)) L ∧
      ∀ a : X.M.Map p.spool, a.layer.e = 1 →
      EPicR.pull a.special.gdMap L = (Header.color (h := op) f.toHdr X hx).price y := by
  obtain ⟨L,q,c⟩ := h.dual_price ok.valid.toValid hb
    (g.width g.base (y false)) (g.width g.base (y true))
  rw [rattle_width] at q
  refine ⟨L,q,fun a ha => ?_⟩
  rw [c X hx _ ha, Rise.Dye.price_def, Rise.sumPair_apply, map_add, map_add, add_assoc]
  rfl

namespace PressureRoots
open scoped Flume

variable [Flume]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {w : Word l}
    {D : Diadem w.rise} {op : D.Opens}
    {Λ : Lab S p}

private lemma engraving (h : w.Issue D op Λ)
    (bal : (l.setting w.a.slots).Balanced (l.trace w.a.slots))
    {f : (D.rattle op).Flame D.A} (ok : f.Ok)
    {B} {m n} {p : (D.rattle op).Roll D.A f.M B m n} (hp : p.Fair f)
    (X : D.Rig) (hx : f.On X.cell) (hi : m ≤ X.O.level) :
    p.Engraving w.lPrice w.rPrice w.volume (l.trace w.a.slots)
      X (w.view (op := op) f.toHdr X hx) := by
  obtain ⟨e,_⟩ := h.epoch
  refine p.engraving _ _ _ h.forge _ bal X _ rfl
    (h.edition _ ⟨f,ok,rfl⟩ X hx).degree ?_ (Diadem.dual_price ok e.body hp _ hx w.printColor)
  obtain ⟨a,ea,_⟩ := hx.spool p.one_le hi
  exact ⟨a, by rw [ea]; rfl⟩

variable [JetOrientation w.engine.p w.engine.k w.engine.n w.engine.E]
  [ChainOrientation w.engine.p w.engine.k w.engine.n w.engine.E]
  [MarkerOrientation w.engine.p w.engine.k w.engine.n w.engine.E]
  [Crossing w.engine.p w.engine.k w.engine.n w.engine.E]
  [FlashAPI w.engine] [ScreenAPI w.engine]

private lemma gives_flame (h : w.Issue D op Λ)
    (bal : (l.setting w.a.slots).Balanced (l.trace w.a.slots))
    (f : (D.rattle op).Flame D.A) (ok : f.Ok) (ship : f.Ship) :
    w.PlugFlame D op f where
  high n := by
    obtain ⟨e,_⟩ := h.epoch
    exact ok.valid.toValid.rig e.body n
  avail := by
    filter_upwards [ok.fair_fits ((D.rattle op).match_castOrd D.A)] with t ht
    filter_upwards [ht] with n hn
    filter_upwards [hn] with m hm
    exact ⟨hm.1, hm.2.1, _, hm.2.2⟩
  roll hp _ k k' := ⟨hp.flash ship k k', engraving h bal ok hp⟩

public theorem plug_make [BonfireAPI w.engine] [BlowupAPI] {min : Threshold}
    (spark : ∀ (D : Diadem w.rise) (op : D.Opens),
      ∃ o : (D.rattle op).Spark D.A, o.Valid)
    (gaz : Gazette w Λ min) : w.Plug min := by
  intro D e a op
  have h := gaz.issue D e a op
  obtain ⟨t,_⟩ := h.epoch
  exact {
    spark := spark D op
    ignite := BonfireAPI.exists_bonfire _ _ t.body
    flame := gives_flame h gaz.average.toBalanced
    bonfire b := ⟨gives_flame h gaz.average.toBalanced _ b.ok b.ship, b.speed⟩ }

end PressureRoots
end OAI.NumberTheory.Langlands.LatticeModifications
