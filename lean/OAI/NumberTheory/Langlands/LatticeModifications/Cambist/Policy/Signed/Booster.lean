module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Funding
public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Ducat
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Imprimatur

/-!
# Booster on a policy at rational speeds
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cambist

open Set

open Wall AG FieldSetup MGL Filigree
open Supply PIT Cuisine Stereo Mandate _root_.Filter Sleeve
open scoped Flume

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}
  {H : Head P} {I : Type}

section
variable {q : Policy H}

/-- Staging needs only weak layouts. -/
lemma Policy.Signed.staged (h : q.Signed) {B : BoxOffice.Board}
    (_rat : P.s.Rational)
    (agency : BoxOffice.Agency B l) (en : H.Enough B.c B.g.min)
    (e : ℕ → Book H) (J : UFrame ℕ) :
    (q.boost e).Staged J B.c B.g := by
  intro Ω pos
  obtain ⟨T,σ,ok⟩ := agency.cast _rat h.shelf.good en pos
  obtain ⟨k⟩ := agency.backdrop pos
  refine .of_forall fun i => ?_
  obtain ⟨j,-,⟨u⟩,⟨v⟩⟩ := (Plot.mk H T Ω σ).issuePairing
    (.of_forall fun _ => trivial) ((e i).rig false) ((e i).rig true)
  exact ⟨⟨T,σ,j,u,v,q.L,k⟩, rfl, ok, h.shelf.weak⟩

end

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Author

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  [Serre.Available.{0}]
  {B : Backdrop} [QLinear B.N]
  {o : Foundry B S} {f : o.Shop}
  {m : Actual B p} {H₀ : Fleet B.rates p} {h : m.Warranty f l H₀}
  {U : UFrame I} {b : Album h.tape U}
  {D : Daylight S}
  {J : UFrame ℕ}

variable {r : Bool → KH.Ribbon m.outpost S}
  [Flume] [Imprimatur]

/-- The full booster offer at rational speeds. Can prescribe the
series (capacity reruns are internal, may use different series
with the same appointments).
-/
lemma Policy.Signed.bolster
    {a : Persona b y} {B' : BoxOffice.Board}
    {H : Head a.site} {q : Policy H}
    (glory : Glory) (du : Ducat)
    (headwaters : B'.g.Headwaters)
    (L : Fort.Fortified D B'.c h) (eq : b.H = H₀)
    (rat : a.site.s.Rational) (yr : a.Performer B')
    (s : q.Signed)
    (en : H.Enough B'.c B'.g.min)
    (usable : H.D.A.Usable)
    (flare : q.Aglow)
    (stock : q.Stock D B'.c r)
    (tail : J.f ≤ atTop)
    {e} (ss : Series e q b.W) :
    (q.boost e).Bolster J (q.slate a.cab (badges a.year r))
      (Quest.recipe a.cab a.curtain q.j) := by
  let := yr.locale
  have ready := yr.ready yr.twin_good rfl
  have valid := Staff.one yr.active.valid
  have warm {f} (t : Series f q b.W) := t.warm a.cab J (badges a.year r) a.curtain tail
    (t.breezy L eq yr.live _ (yr.rich rat).down stock tail)
  have stages f := s.staged rat yr.agency en f J
  have poise {f} (t : Series f q b.W) := t.edition glory headwaters valid yr.active.prelude
    usable flare (badges a.year r) tail
  refine Imprimatur.bolster yr.active ready s.shelf.pos (yr.shines _) valid
    (warm ss) (stages e) (poise ss) ?_
  intro Ω b x u u' δ hu hv allow
  have activated (j : Jubilee a.site) (hj : j.H = H) (oj : j.Valid B'.c B'.g) :=
    let w := yr.active.prelude.wages j oj _ valid
    let h := glory (headwaters oj.accept) (hj.symm ▸ usable) w
    And.intro w h.1
  obtain ⟨nn,get⟩ := du s flare tail activated hu hv allow
  refine ⟨nn, fun pos => ?_⟩
  obtain ⟨f,t,capped⟩ := get pos
  exact ⟨_,warm t,stages f,poise t,capped⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cambist
