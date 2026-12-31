module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fort.Shot
public import OAI.NumberTheory.Langlands.LatticeModifications.Hours
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Playback

/-!
# Unary era position

Station conditions and replay. We will want not just the lamination at
the current year, but horizontal narrow and wide funding again when the
year is repeated under another ultrafilter. Rebuild the station instead
of transporting detailed fee estimates to repeated years.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fort

open Author Supply Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {σ : Script} {P : Lander.Plate l E σ}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {V : Vox R p C} {x : Lander.Tape P V} {b : Album x U}
  {g : Rise l Unit}

structure Positioned (g : Rise l Unit) (a : b.Snap) (z : g.Tags) (G : Face) (j : ℕ)
    (sh : ∀ i, (b.run.wide i).Shade (b.run.years i).lamp) : Prop where
  ci : U.CI
  range : b.Range
  focus : ∃ f, a.InFocus f
  covers : a.d.Covers G
  slots : G.slots = {j}
  venue : a.t.venue.quake j = g.solo z
  ordinary : g.Ordinary
  shade : ∀ᶠ i in U.f, (sh i).Sound

variable {a : b.Snap} {z : g.Tags} {G : Face} {j : ℕ}
    {sh : ∀ i, (b.run.wide i).Shade (b.run.years i).lamp}

lemma Positioned.ne (h : Positioned g a z G j sh) : G.Nonempty :=
  let hh : j ∈ G.slots := h.slots ▸ Finset.mem_singleton_self j
  let ⟨c,hc,_⟩ := Finset.mem_image.mp hh
  ⟨c,hc⟩

lemma Positioned.fits (h : Positioned g a z G j sh) : Terrain.Fits G a.t :=
  let ⟨_,focus⟩ := h.focus
  focus.fits.mono (focus.under.covered h.covers)

variable {α : Type} (J : UFrame α)

abbrev copies (b : Album x U) : Album x (J.bindConst U) where
  H := b.H
  W := b.W
  e i := b.e i.2
  lit i := b.lit i.2

abbrev echo (a : b.Snap) : (copies J b).Snap where
  y := a.y
  t := a.t
  d := a.d.right J
  m i := a.m i.2
  flap i := a.flap i.2

omit [GenericKit] in
private lemma under_play {d : Deck U} {f : Face} {J : UFrame α}
    (r : U.Playback J) (h : d.Under f) :
    (d.play r).Under f where
  valid := h.valid.play _
  nonempty :=
    let ⟨c,hc⟩ := h.nonempty
    ⟨_, (Deck.mem_play r).mpr ⟨c,hc,rfl⟩⟩
  shape c hc := by
    obtain ⟨e,he,rfl⟩ := (Deck.mem_play r).mp hc
    exact h.shape e he
  sub c hc := by
    obtain ⟨e,he,rfl⟩ := (Deck.mem_play r).mp hc
    exact h.sub e he

theorem Positioned.copied (h : Positioned g a z G j sh) :
    Positioned g (echo J a) z G j (fun i => sh i.2) := by
  have := h.ci
  obtain ⟨f,hf⟩ := h.focus
  let r := J.rightPlayback U
  have sync := hf.under.valid.sync_play r
  refine ⟨r.r.ci, ⟨h.range.ge, fun i => h.range.high i.2, h.range.deep.comp r.r.tendsto⟩, ?_,
    (sync.covers_iff G).mp h.covers, h.slots, h.venue, h.ordinary, r.r.tendsto.eventually h.shade⟩
  refine ⟨f, hf.fits, under_play r hf.under, ?_, fun i => (hf.back i.2).trans (sync.tray i)⟩
  exact (Theme.Patch.ok_reindex
    (A := P.film.patch (fun _ => a.t)) (x := a.m) r.r sync).mp hf.ok

end OAI.NumberTheory.Langlands.LatticeModifications.Fort
