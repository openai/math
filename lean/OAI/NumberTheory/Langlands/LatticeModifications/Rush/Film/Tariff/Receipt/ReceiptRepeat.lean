module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Receipt
public import OAI.NumberTheory.Langlands.Staging
import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Shot.Reshoot
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Solvent.Repeat

/-!
Receipts repeat through reindexing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Emission

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {S : Script}
  {q : Film l K S}
variable [Serre.Available.{0}] {D : Depot K}
variable {R : Theme I} {x : Years K R} {V : UFrame J} {b : U.Branch (stage V)}

namespace Tariff

open Travel Lab _root_.CategoryTheory Filter Topology

variable {s : ℕ → ℕ} {c F : Face} {T : J → Terrain l y} {W : J → ℝ}
  {d : q.Dials} {γ : TempoBand (stage V)}
  {a : q.Tariff D} {e : x.Buttons} {β : TempoBand U} {A : R.Patch}
  {k : Shift x b (q.finalYears W)} {r : ℝ}
  {i : R.Pad U}

namespace Receipt

variable (h : a.Receipt e d s c F T W k i r)
variable [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw]

variable {I' J' : Type} {U' : UFrame I'} {V' : UFrame J'}
variable {f : U'.Reindex U} {p' : V'.Reindex V} {b' : U'.Branch (stage V')}
variable {k' : Shift (x.pull f) b' (q.finalYears (W ∘ p'))}
variable {t : Tempo U'} {r' : ℝ}
include h

lemma repeat_charge
    (w : D.Law) (sync : i.tempo.Sync f t)
    (feed : k.Feeds f (stageMap p') k')
    (h' : q.Shot (e.pull f) d s c F (T ∘ p') (W ∘ p') k' (i.piece f t) r') :
    (D.echo x f c i.data).pull (a.collect c F (T ∘ p') (W ∘ p') k' (i.piece f t)) =
      a.collect c F T W k i :=
  ((h.solvent w).reindex p').bill_square (h.shot.reindex w sync feed h').w
    ((h.solvent w).pull_reindex p')

lemma repeat_here {b₁ : U.Branch (stage V')} {k₁ : Shift x b₁ (q.finalYears (W ∘ p'))}
    (w : D.Law) (feed : k.Feeds id (stageMap p') k₁)
    (h' : a.Receipt e d s c F (T ∘ p') (W ∘ p') k₁ i r') :
    a.collect c F (T ∘ p') (W ∘ p') k₁ i = a.collect c F T W k i := by
  have v : i.tempo.Valid :=
    let ⟨β, _, _, _, _, r, _⟩ := h.shot.delivers
    β.valid r.fits.in_time
  have eq := h.repeat_charge w (f := .id _) (t := i.tempo) v.sync_id feed h'.shot
  rw [w.replay.id h.shot.delivers.src] at eq
  exact (h'.through w).isCharge.pull_id.symm.trans eq

end Receipt
end Tariff
end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
