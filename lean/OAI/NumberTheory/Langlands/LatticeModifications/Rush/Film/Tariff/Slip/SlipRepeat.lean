module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Slip
import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Receipt.ReceiptRepeat

/-!
Metered repetitions.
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

variable {I' J' : Type} {U' : UFrame I'} {V' : UFrame J'}
variable {f : U'.Reindex U} {z : V'.Reindex V} {r' : ℝ}

lemma repeat_charge {b' : U'.Branch V'} {t : Tempo U'}
    (w : D.Law) (sync : i.tempo.Sync f t)
    (br : b.Bridges b' f z)
    (h' : a.Slip α e d s c F b' (m ∘ z) (T ∘ z) (W ∘ z) (i.piece f t) r') :
    (D.echo (fun _ => x) f c i.data).pull
        (a.collect c F (T ∘ z) (W ∘ z) (convey k b' (m ∘ z) (W ∘ z)) (i.piece f t)) =
      a.collect c F T W (convey k b m W) i :=
  h.receipt.repeat_charge w sync (p' := z) (h.ready.feeds br.staged .rfl h'.ready)
    h'.receipt.shot

lemma repeat_here {b' : U.Branch V'} (w : D.Law)
    (br : b.Bridges b' id z)
    (h' : a.Slip α e d s c F b' (m ∘ z) (T ∘ z) (W ∘ z) i r') :
    a.collect c F (T ∘ z) (W ∘ z) (convey k b' (m ∘ z) (W ∘ z)) i =
      a.collect c F T W (convey k b m W) i :=
  h.receipt.repeat_here w (p' := z) (h.ready.feeds (f := .id _) br.staged .rfl h'.ready)
    h'.receipt

end Slip
end Tariff
end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
