module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Dies

/-!
# Engraved mint handshake even at tier zero

Station-independent for later silver issuance.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Billet

open Filigree Supply KH _root_.Filter Notary
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {W : WireSys B.N} {Rows M : Type}
  {D : Daylight S}
  {H : ∀ {p} (l : S.Scope p), Legend.Patch l}
  {good : ∀ o : Outpost B, S.Scope o.p → Prop}

structure Frost (s : Consulate S W Rows M) (D : Daylight S)
    (H : ∀ r, Legend.Patch (s.l r))
    (v : B.Opals S W) (k : M × Lift → B.Opals S W) : Prop where
  grant : s.Grant D H v k
  wide (r) {I : Type} {U : UFrame I} {y} {d : Deck U}
    {T : I → Terrain (s.l r) y} {F' f j C} :
    (∀ᶠ n in U.f, s.Branded r f (T n)) →
    Campaign (s.floor r) D (H r) d T F' f j C →
    ∀ {b w}, OpenYear d f ((s.floor r).rate C) b w → 0 < b →
      ∀ m, WaxYears (o := s.o r) (w := w) d T
        (((s.coffer r).mint m).fleck T j) b
        (fun i => (k m).visit (s.turn r) b (w i))
  wage (r) {I : Type} {U : UFrame I} {y} {d : Deck U}
    {T : I → Terrain (s.l r) y} {F' f j C} :
    (∀ᶠ n in U.f, s.Branded r f (T n)) →
    Campaign (s.floor r) D (H r) d T F' f j C →
    ∀ {x b A n}, Tier d f 0 x A n → XP.Live f ((s.floor r).rate C) x b → 0 < b →
      ∀ m, WaxYears (o := s.o r) (w := glyph d A) d T
        (((s.coffer r).mint m).fleck T j) b
        (fun i => (k m).visit (s.turn r) b (glyph d A i))

theorem frost [W.Attained] [W.Independent]
    (treaty : Treaty D good)
    (pay : ∀ o l, good o l → Bonded o D (H l) ∧ Abundant o D (H l))
    (s : Consulate S W Rows M) (row : ∀ r, good (s.o r) (s.l r))
    (ready : s.Funded D (fun r => H (s.l r))) :
    ∃ v k, Frost s D (fun r => H (s.l r)) v k := by
  have := ready.countable
  obtain ⟨L⟩ := Filigree.Auction.avail (M × Lift)
  have e := Consulate.engraved ready treaty row
  refine ⟨_, _, Consulate.sale L ready (fun i => (pay _ _ (row i)).1)
    e (fun i => (pay _ _ (row i)).2), ?_, ?_⟩
  · intro r I U y d T F' f j C tint cam b w op bp m
    exact e.years op bp cam.host.slots cam.host.pins (Consulate.activated_of_host cam.host op tint) m
  intro r I U y d T F' f j C tint cam x b A n h l bp m
  have op := openYear cam.under.valid h.load (cam.sound.pos C).le l
  exact e.years op bp cam.host.slots cam.host.pins (Consulate.activated_of_host cam.host op tint) m

end OAI.NumberTheory.Langlands.LatticeModifications.Billet
