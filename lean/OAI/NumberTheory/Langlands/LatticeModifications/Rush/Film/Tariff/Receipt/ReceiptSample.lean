module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.ScanSleeve
public import OAI.NumberTheory.Langlands.Staging
import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Shot.Reshoot
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stack.Ledger.SampleSleeve

/-!
Sampling receipts.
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

variable {L : Type} {X : UFrame L} {I' J' : L → Type}
    {U' : ∀ h, UFrame (I' h)} {V' : ∀ h, UFrame (J' h)}
    {f : (X.bind U').Reindex U} {g' : (X.bind V').Reindex V}
    {b' : ∀ h, (U' h).Branch (stage (V' h))}
    {k' : ∀ h, Shift (x.pull (f.piece h)) (b' h) (q.finalYears (W ∘ g'.piece h))}
    {t : ∀ h, Tempo (U' h)} {r' : L → ℝ}

variable [SplitLaw]
include h

lemma sample (w : D.Law) (ci : X.CI) (bf : Function.Bijective f)
    (bij : Function.Bijective g') (pos : PosRate X r')
    (sync : ∀ᶠ h in X.f, i.tempo.Sync (f.piece h) (t h))
    (feed : ∀ᶠ h in X.f, k.Feeds (f.piece h) (stageMap (g'.piece h)) (k' h))
    (rows : ∀ᶠ h in X.f,
      q.Shot (e.pull (f.piece h)) d s c F (T ∘ g'.piece h) (W ∘ g'.piece h)
        (k' h) (i.piece (f.piece h) (t h)) (r' h)) :
    D.ScanSleeve x f c i.data (a.collect c F T W k i)
      (fun h => a.collect c F (T ∘ g'.piece h) (W ∘ g'.piece h) (k' h)
        (i.piece (f.piece h) (t h))) := by
  let s' : Stack X V' V (orth c) := ⟨g', (q.collection D V c F T W).A⟩
  have l : s'.Ledger (a.fees c F T W) :=
    ⟨h.solvent w, ci, rows.mono fun _ m => (m.choir.stock w).ci⟩
  have slab := h.shot.samples w ci bf bij pos sync feed rows
  obtain ⟨_, _, tr⟩ := pos
  exact l.sleeve (A := D.hub x c i) slab tr
    (rows.mono fun _ m => (m.direct_passport w).open_quotes (orth c).base_mem)

end Receipt
end Tariff
end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
