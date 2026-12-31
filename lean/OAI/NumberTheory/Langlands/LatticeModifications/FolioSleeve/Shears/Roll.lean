module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Shears.TwillBase
public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Gear
public import OAI.NumberTheory.Langlands.LatticeModifications.Patchwork.Surgery
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Augment
public import OAI.NumberTheory.Langlands.LatticeModifications.Written

/-!
# Paper 4: Years for a Folio Sleeve

We specify a record for the pair of siblings and its relation to
the legacy record. This lives over one new family of Years, stitched
from a roll of literal gear (Scheme) over a legacy record. Annual
identities including the stamp hold a.e.; the legacy gear is
retained exactly in every year.

-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

noncomputable section

open Supply Vacuum Dust Emission Filter

variable {I : Type} {U : UFrame I} {K : Ac.{0}} [Tensor K] {T : Theme I}

namespace Shears

abbrev Rolls (x : Years K T) := ∀ i, Weave (x i).bench.N Badge

variable (p : Shears U) (x : Years K T) (m n : T.Records) (w : Rolls x)
variable (F : Face) (r : I → RateCard) (vol : (Col → ℝ) → ℝ)

def scheme : Scheme := ⟨p.a.shape, p.fan, p.lit⟩

theorem choir (v : p.a.tempo.Valid) : p.scheme.Choir p.pair p.a.tempo :=
  ⟨p.valid v,p.nonempty,p.shape,p.tempo⟩

abbrev draft := p.a.tempo.design.seq

def sew : Patchwork.Sew x m where
  all i := (p.pair.kit i).tokens
  b i := p.scheme.book (p.draft i) (w i)

/-- Factor prices on marks. -/
def Poster (U : UFrame I) (m : T.Records) (r : I → RateCard) :=
  ∀ᶠ i in U.f, ∀ t ∈ (m.kit i).tokens,
    (∃ j k, t.kind = .mark j k) → (m.scale i).factor t = (r i).scale.factor t

/-- Age with annual identifications and positivity. -/
structure Roll (D : Deck U) (k : T.Records) : Prop where
  age : (p.sew x m w).y.Age U (p.sew x m w).buttons p.dims D F k
  poster : Poster U k r
  legible : ∀ᶠ i in U.f, p.scheme.Legible (p.draft i) (k i).tray
  valid : ∀ᶠ i in U.f, (p.scheme.book (p.draft i) (w i)).Valid (k.kit i).tokens
  written : ∀ᶠ i in U.f, Written (k i).tray (w i).b (((p.sew x m w).y i).gear (k i))
  gear : ∀ᶠ i in U.f, ((p.sew x m w).y i).gear (k i) =
    p.scheme.gear (p.draft i) (w i) (k i).tray
  positive : Positive U k.kit F k.scale ((p.sew x m w).y.machine k).book
    (fun i => (x i).lamp.cost) vol

structure Weal : Prop where
  tempo : p.a.tempo.Valid
  sub : F ⊆ p.a.shape
  old : p.Roll x m w F r vol {p.a} m
  new : p.Roll x m w F r vol p.pair n
  aug : m.Augment U F F n 1
  mark : m.mark F =ᶠ[U.f] n.mark F
  payment : ∀ᶠ i in U.f,
    (m.scale i).payment (m.mark F i) = (n.scale i).payment (n.mark F i)

end Shears
end
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
