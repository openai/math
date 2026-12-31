module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool.SpoolAge
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Fly
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.Photo.Print
import OAI.NumberTheory.Langlands.LatticeModifications.Registered

/-!
# Each actual rig flies in the outer sampling

On a turning spool and an admitted year photo, sample the
*actual* paid passbooks.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool

open CategoryTheory.Langlands

open Supply _root_.Filter Lander Emission
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {border : Legend.Patch l}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {b : Album x U} {a : b.Snap} {p₀ : a.Photo}

variable [Serre.Available.{0}]
    (r : Spool x U V)

abbrev pile (p₀ : a.Photo) (z) (j : J) :
    (r.years.scenes r.split p₀.g (r.records a) j).Passbook (p₀.counter z).dir :=
  (r.shot p₀ j).passbook z

abbrev rack (p₀ : a.Photo) (z) (c : Seal.Mode) :=
  r.years.bundle r.split p₀.g (r.records a) (p₀.counter z) (r.pile p₀ z) c

abbrev hall (g : Face) (a : b.Snap) :=
  r.years.scene (V.bindConst U) g (r.records a)

abbrev scan (g : Face) (a : b.Snap) (c : Seal.Mode) :=
  r.years.scan r.split g (r.records a) c

abbrev Aloft (p₀ : a.Photo) (z) :=
  r.years.Flying r.split p₀.g (r.records a) (p₀.counter z)
    (r.pile p₀ z) (p₀.g.light r.grade)

variable [LocalCore C] [SemTensor C] [TailTensor C]
    [Custodian.Period.TillKit]
    {r}

theorem Turning.aloft (h : r.Turning border) (hp : p₀.Admitted border)
    {z} (ok : p₀.stage.book.ok z) : r.Aloft p₀ z := by
  refine ⟨fun j => (p₀.stage.price z).depth / r.width j,
    tendsto_const_nhds.div_atTop h.wide, ?_⟩
  filter_upwards [h.frames] with j hn
  have ap := hp.reshoot (r.frame j)
  exact (hn.folio.registered (ap.session hn.toRange) ok h.inner
    ⟨_, hn.age_at ap⟩ rfl).backlit

end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool
