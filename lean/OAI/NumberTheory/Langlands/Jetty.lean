module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Passport
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting
import OAI.NumberTheory.Langlands.ArithmeticShtukas.County.Stay
import OAI.NumberTheory.Langlands.PassDown
import OAI.NumberTheory.Langlands.LatticeModifications.Tender.Swift

/-!
# The regular visit test

At a regular visit no horizontal lag lane test or arithmetic motion
is needed. The regular agenda is *directly* a list of mission quotes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Tender

open Filter Supply WireSys

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] [VelocityKit.{0}] [RankQuotients.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {M : WireSys B.N} {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  {p : Purse S (fun _ : I => M)} {T : I → Terrain l y} {f : Face}
  {q : Purse S (fun _ : J => o.sys)} (k : M.Emb o.sys) (b : U.Branch V)

omit [RankQuotients] in
lemma tender_eq {R : Terrain l y} {y'} {R' : Terrain l y'}
    (h : (⟨_,R⟩ : Sigma (Terrain l)) = ⟨_,R'⟩) :
    Terrain.tender o R = Terrain.tender o R' := by cases h; rfl

private lemma feeds_jetty (fit : Terrain.Fitting U f T)
    (he : ∀ᶠ j in V.f, q j = actual o T (b.base j) ∧
      ∀ a n x, p (b.base j) a n x → q j a n (k x)) :
    Feeds (Fuze.drop (fun _ _ => k.spec) b) b f p q := by
  intro A z r x y pay pass
  obtain ⟨_,_,lim⟩ := (fit.reindex b.reindex).limit
  suffices out : Pass (actual o (T ∘ b.base)) V A (z ∘ b.base) y by
    intro n
    filter_upwards [out n,he] with j w e
    exact e.1.symm ▸ (show actual o T (b.base j) _ n (y j) from w)
  refine (pay.passage (Fuze.pays _ _ x)
    (Fuze.Real.falls (Fuze.real_emb _ _)) lim r.toOn).mpr fun n => ?_
  filter_upwards [b.tendsto.eventually (pass n), he] with j w e
  change actual o T (b.base j) _ _ _
  rw [← e.1]
  exact e.2 _ _ _ w

lemma jetty {D : Deck U} {P Q}
    (fit : Terrain.Fitting U f T)
    (he : ∀ᶠ j in V.f, q j = actual o T (b.base j) ∧
      ∀ a n x, p (b.base j) a n x → q j a n (k x))
    (d : D.Under f)
    (hp : Theme.Patch.agenda P = agendas p)
    (hq : Theme.Patch.agenda Q = agendas q) :
    (cable S (Fuze.drop (fun _ _ => k.spec) b)).Passage b D P Q := by
  refine passage_of_feeds hp hq d fun E => ?_
  filter_upwards [fit.epoch E,E.eventually_iff.mp (b.eventually_iff.mp he)] with i g w
  exact feeds_jetty k (b.intoAfter _) g (b.eventually_after_iff.mpr w)

end OAI.NumberTheory.Langlands.LatticeModifications.Tender

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas

open ArithmeticIntersections

open LatticeModifications Filter _root_.Topology WireSys Hall Supply Tender

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {S : Finset Nat.Primes} {s : Stage g.d.N}
  (W : Pallas g)
  {I J : Type} {U : UFrame I} {V : UFrame J}

variable [VelocityKit.{0}]

lemma assay_iff
    (v : Visit g W.T.K) (X : Col → g.clock.Color) {d}
    (e : v.d = d) (hd : d.p ∉ g.S₀) {y} {T : Terrain (W.scope d hd) y}
    (m : g.BankMatches _ v X T) (a n r) :
    W.tree.assay v X a n r ↔ Terrain.tender (W.o _ hd) T a n (W.visitEmb d hd r) := by
  subst d
  cases m
  exact ⟨fun h => h hd, fun h _ => h⟩

variable [ScopeAPI W.T]

omit [VelocityKit] in
lemma bank_port
    {c : County g W.T.K I} (h : c.Stable U) (p : c.Port) (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)
    (hd : p.d.p ∉ g.S₀) :
    ∀ᶠ i in U.f, g.BankMatches _ (p.stop i) (x.colors i) (p.terrains (W.scope p.d hd) x i) :=
  h.bank_port _ _ rfl (g.scope_theta _ _ _) x

lemma arrives [RankQuotients.{0}]
    {b : U.Branch V} {D : Deck U}
    {c : County g W.T.K I} {p : c.Port} {x} {d} (hd : Donor.p d ∉ g.S₀)
    (q) {y} {T : J → Terrain (W.scope d hd) y} {Q}
    (h : p.Arrives d b x T)
    (hD : D.Under x.shape)
    (hq : Theme.Patch.agenda Q = agendas (actual (W.o d hd) T)) :
    (cable g.setup ((W.ferry d hd).drop b)).Passage b D
      ((W.tree.bureau q).patch c.district x) Q := by
  have := h.donor
  subst d
  have m := h.eligible.mild
  refine jetty (p := W.tree.purse c x) (W.visitEmb _ hd) b
    (m.fitting (W.scope _ hd) p rfl) ?_ hD rfl hq
  filter_upwards [h.matches_ae,b.tendsto.eventually (W.bank_port m.stable p x hd)] with j a a'
  refine ⟨tender_eq (a.trans a'.symm), fun l n r k => ?_⟩
  have w := k _ (p.mem_stop _)
  exact (W.assay_iff _ _ (p.d_stop _) hd a _ _ _).mp w

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas
