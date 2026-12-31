module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Slip
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.ScanSleeve
import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Receipt.ReceiptSample

/-!
Metered samples.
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

namespace Tariff

open Travel Lab _root_.CategoryTheory Filter Topology

variable {V : UFrame J}
  {M : Type*} {R : Script} {x : Year K R} {b : U.Branch V} {m : J → M}
  {s : ℕ → ℕ} {c F : Face} {T : J → Terrain l y} {W : J → ℝ}
  {d : q.Dials} {a : q.Tariff D} {e : x.Buttons}
  {k : Hitch M x q.year} {α : k.Guide} {r : ℝ}
  {i : (R.theme I).Pad U}

namespace Slip

variable (h : a.Slip α e d s c F b m T W i r)
variable [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw]
include h

variable {L : Type} {X : UFrame L} {I' J' : L → Type}
    {U' : ∀ h, UFrame (I' h)} {V' : ∀ h, UFrame (J' h)}
    {f : (X.bind U').Reindex U} {z : (X.bind V').Reindex V}
    {b' : ∀ h, (U' h).Branch (V' h)}
    {t : ∀ h, Tempo (U' h)} {r' : L → ℝ}
    [SplitLaw]

lemma sample (w : D.Law) (ci : X.CI) (bf : Function.Bijective f)
    (bij : Function.Bijective z) (pos : PosRate X r')
    (sync : ∀ᶠ h in X.f, i.tempo.Sync (f.piece h) (t h))
    (br : ∀ᶠ h in X.f, b.Bridges (b' h) (f.piece h) (z.piece h))
    (rows : ∀ᶠ h in X.f,
      a.Slip α e d s c F (b' h) (m ∘ z.piece h) (T ∘ z.piece h) (W ∘ z.piece h)
        (i.piece (f.piece h) (t h)) (r' h)) :
    D.ScanSleeve (fun _ => x) f c i.data (a.collect c F T W (convey k b m W) i)
      (fun h => a.collect c F (T ∘ z.piece h) (W ∘ z.piece h)
        (convey k (b' h) (m ∘ z.piece h) (W ∘ z.piece h))
        (i.piece (f.piece h) (t h))) :=
  h.receipt.sample w ci bf bij pos sync
    (h.ready.sample f (br.mono fun _ b => b.staged) (.of_forall fun _ => .rfl)
      (rows.mono fun _ r => r.ready))
    (rows.mono fun _ r => r.receipt.shot)

end Slip
end Tariff
end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
