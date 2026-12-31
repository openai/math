module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Playback
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ScanLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Punctual

/-! # Age in the unfolded years -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool

open CategoryTheory.Langlands

open Supply Filter Lander Emission
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {border : Legend.Patch l}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {b : Album x U} {a : b.Snap} {p₀ : a.Photo}

omit [GenericKit] in
private lemma tune {d : Deck U} {e : Deck V} {f : J → I} {g : Face}
    (h : d.Tune f e) (u : d.Under g) : e.Under g where
  valid := h.right
  nonempty := h.nonempty_iff.mp u.nonempty
  shape _ m :=
    let ⟨_,n,t⟩ := h.find' m
    t.shape ▸ u.shape _ n
  sub _ m :=
    let ⟨_,n,t⟩ := h.find' m
    t.shape ▸ u.sub _ n

variable [LocalCore C] [SemTensor C] [TailTensor C]
    {r : Spool x U V} (h : r.Turning border)
include h

lemma Turning.age {g g' : Face}
    (v : a.InFocus g) (cov : a.d.Covers g') (ne : g'.Nonempty) :
    r.years.Age (V.bindConst U) r.buttons r.grade (a.d.right V) g' (r.records a) := by
  let s := v.fits.const (V.bindConst U)
  let snd := V.rightPlayback U
  have w : ∀ᶠ i in (V.bindConst U).f, 1 ≤ r.widths i :=
    ((V.leftPlayback fun _ => U).r.eventually_iff (P := fun j => 1 ≤ r.width j)).mpr
      (h.wide.eventually (eventually_ge_atTop 1))
  have k := h.frames.exists.choose_spec.warm.hearth s.season w
  have sync := v.under.valid.sync_play snd
  have ok := (Theme.Patch.ok_reindex snd.r sync).mp v.ok
  exact k.lights (tune sync.toTune v.under) (s.seasonIn _) ok ne
    ((sync.covers_iff _).mp cov)

lemma Turning.choir {g g' : Face}
    (v : a.InFocus g) (cov : a.d.Covers g') (ne : g'.Nonempty) :
    r.years.Choir r.split r.buttons r.grade g' (r.records a) where
  ci := h.outer
  bij := Function.bijective_id
  full := ⟨_, h.age v cov ne⟩
  rows := h.frames.mono fun j hj =>
    ⟨_, hj.age (a := a.reshoot (r.frame j))
      ⟨v.fits, v.under, v.ok, v.back⟩ ne cov⟩

theorem Turning.photo_choir (hp : p₀.Admitted border) :
    r.years.Choir r.split r.buttons r.grade p₀.g (r.records a) :=
  let ⟨_,v,_⟩ := hp.focus
  h.choir v hp.covers hp.nonempty

end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Spool
