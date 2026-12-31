module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Trader
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Award
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Reserve
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Reissue

/-!
# Wheel guild

An award on the unary wing, at a live fee, gives an agent of the wheel.
Use the guild of all writs at live fees. The braid records products of
authorized workers. Leaves of the braid are reusable after changing
province at the same raw pose fee: by imprint labels, stamping the old
or new page gives exactly the same raw lift; this is enough to reissue
the writ. Bank binding does not use pose sites.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor

open PIT Supply Custodian
open Pillar (Button)

variable {I : Type}

/-- Both pages redact to the raw booklet, stamped with the raw pose fee. -/
private lemma Relabel.stamp {U : UFrame I} {g : I → Mirror.Gear}
    {X : Type*} {Y : Type*} {B : ∀ i, (g i).N} {f : X → Y}
    {x : Register U g X B} {y : Register U g Y B}
    (h : Relabel f x y) (b : Y → ℝ) (i) :
    stamped b (y.acct i) = stamped (b ∘ f) (x.acct i) := by
  unfold Relabel at h
  rw [h]
  rfl

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
  {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
  {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

variable {Q : Floor r h e} {d : Bool} {Y : I → Tokens}
  (B : Q.Bonus) (sl : (wing r s d).F.slots = {s.slot d})
  (bank : (Q.unary d).Bank)

include B sl bank

variable [Period.WritKit]

private lemma hereditary (page : PlainPage (wing r s d) Y)
    {x : Button M Y} {δ b} (live : e.P.O.Live δ b) (t : (Q.unary d).Writ δ b x) :
    Q.Hereditary d x δ b := by
  intro P u depot _ c lc eq
  have bank' : (Q.atProvince d P u).Bank := ⟨depot.good, bank.slots, bank.binding⟩
  apply Period.WritKit.license bank' page lc
  apply t.reissue bank.toGood live
  intro A slots i
  have sa := slots.trans sl
  calc
    stamped b _ = stamped (b ∘ e.P.site s.q) ((Q.raw d).page A i) :=
      (B.labels d sa r.U).stamp b i
    _ = stamped (c ∘ P.site s.q) ((Q.raw d).page A i) := by rw [eq]
    _ = stamped c (u.page A i) := ((depot.labels sa r.U).stamp c i).symm

private lemma guild (page : PlainPage (wing r s d) Y)
    {w} (hw : (wing r s d).F.White w) :
    let δ := (Q.unary d).annual.ink w
    Q.Crew d δ (fun (x : Button M Y) b => e.P.O.Live δ b ∧ (Q.unary d).Writ δ b x) := by
  let δ := (Q.unary d).annual.ink w
  change Q.Crew d δ _
  exact {
    fits := page.fits
    white := ⟨w, hw, rfl⟩
    live := And.left
    license g := Period.WritKit.license bank page g.1 g.2
    hereditary g := hereditary B sl bank page g.1 g.2
    raise g lc le := by
      obtain ⟨y, better, t⟩ := Period.WritKit.raise bank page g.1 g.2 lc le
      exact ⟨y, better, lc, t⟩
  }

public theorem agent_of_win [PrintingKit]
    {w} (hw : (wing r s d).F.White w) {b} (hb : e.P.O.Live ((Q.unary d).annual.ink w) b)
    {x : Button M Y} (g : (Q.unary d).wins w b x) :
    Q.Agent d x ((Q.unary d).annual.ink w) b := by
  have page : PlainPage (wing r s d) Y :=
    Period.page_stack hw (g.2.1 (Period.Knobs.stay (wing r s d)))
  exact (guild B sl bank page hw).agent ⟨hb, g.2.2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor
