module

public import OAI.NumberTheory.Langlands.LatticeModifications.Daylight.Circle
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Climate

/-!
# Daylight eligibility on a terrain

Geometry hypotheses for a native yaw: a limit ordinary slot, a mark on
the residual fiber, a footprint, speed, climate, aperture. Terms involving
limits of palette colors are for **folded** clocks.

`Daylight.Morn` at `a` is intended for sticker construction at any yaw in
`(0,a)`. It does not require the native speeds to occur in the palette.

For coupling different missions we also have a hub condition (same
distinguished color realizes the weights at each terrain climate limit),
and a broadcast delivered on the mark up to vanishing archimedean drift
(sitewise part: `AtBeat`, drift given on actual terrain).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I J : Type} {j : ℕ} {v : I → Venue l y}

/-- Hub weight at the limiting terrain. -/
def Blot.Hub (b : Blot S) (c : Col) (t : Terrain l y) : Prop :=
  S.clock.speed (t.colors c) = b.w

def Fleck.AtBeat (f : Fleck v j) (i : I) (δ : Offset S.n F)
    (x : ((v i).quake j).Pair) : Prop :=
  f.center i = some (x.string false) ∧ x.label = f.blot.addr δ

namespace Daylight

/-- Eligibility (geometry) throughout the open price range ending at `a`. -/
structure Morn (D : Daylight S) (U : UFrame I) (T : I → Terrain l y) (t : Terrain l y)
    (z : I → Badge → ℕ) (A : Badges) (f : Fleck (fun i => (T i).venue) j) (a : ℝ) : Prop where
  climate : Terrain.Climate U A.face T t
  flight : Flight U A Badge.chip (fun i => (Terrain.lens (z i)).micro)
  ordinary : (y j).Ordinary
  slots : A.slots = {j}
  mild : ∀ b ∈ A, b.exp < 1
  native : S.clock.Native p ((y j).order false) f.blot.w
  lets : D.Lets U t.sched A f a

variable {D : Daylight S} {U : UFrame I} {T : I → Terrain l y} {t : Terrain l y}
  {z : I → Badge → ℕ} {A : Badges} {f : Fleck (fun i => (T i).venue) j} {a : ℝ}

namespace Morn

variable (h : D.Morn U T t z A f a)
include h

lemma down {a' : ℝ} (le : a' ≤ a) : D.Morn U T t z A f a' :=
  { h with lets := h.lets.down le }

lemma valid : (Terrain.land T t z).Valid U A :=
  h.climate.valid ⟨by rfl, h.flight⟩

lemma slot_mem : j ∈ A.slots := by simp [h.slots]

lemma nonempty : A.Nonempty :=
  let ⟨b,hb,_⟩ := Finset.mem_image.mp h.slot_mem; ⟨b,hb⟩

lemma slot_eq {b} (hb : b ∈ A) : b.slot = j := by
  have hb : b.slot ∈ A.slots := Finset.mem_image_of_mem _ hb
  simpa only [h.slots, Finset.mem_singleton] using hb

lemma firstLight : ∃ x, f.FirstLight U x :=
  let ⟨_,_,_,k,_⟩ := h.lets; ⟨_,k⟩

lemma reindex {V : UFrame J} (r : V.Reindex U) :
    D.Morn V (T ∘ r) t (z ∘ r) A (f.reindex r) a where
  climate := {
    toLegal := h.climate.toLegal
    venue := fun _ hi b d => r.tendsto.eventually (h.climate.venue _ hi b d)
    side := fun _ hc => r.tendsto.eventually (h.climate.side _ hc)
    colors := fun _ hc => (h.climate.colors _ hc).comp r.tendsto
  }
  flight := h.flight.reindex r
  ordinary := h.ordinary
  slots := h.slots
  mild := h.mild
  native := h.native
  lets := h.lets.reindex r

end Morn

lemma compact_image {A : Badges} {j : ℕ} (h : Terrain.Legal A.face t)
    (s : A.slots = {j}) (o : (y j).Ordinary) :
    Compact p (y j) (t.colors '' ↑A.face) := by
  refine ⟨(A.face.finite_toSet.image _).isCompact, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
  have e : a.col.1 = j := by
    have : a.slot ∈ A.slots := Finset.mem_image_of_mem _ ha
    simpa only [s, Finset.mem_singleton, Badge.slot] using this
  have hb := h.chamber _ hb
  rw [e] at hb
  have eo : (y j).order false = (y j).order (t.side a.col) := by
    cases t.side a.col
    · rfl
    · exact o
  rw [eo]
  exact hb

lemma eventually_lets (D : Daylight S) (h : Terrain.Legal A.face t) (s : A.slots = {j})
    (o : (y j).Ordinary) (w : ∀ i, 0 < f.blot.w i) {x} (hx : f.FirstLight U x) :
    ∃ a > 0, D.Lets U t.sched A f a := by
  have : ∃ R > (0 : ℝ), ∀ i, R ≤ f.blot.w i := by
    rcases isEmpty_or_nonempty S.clock.Panel with H | H
    · exact ⟨1, one_pos, isEmptyElim⟩
    let P : Finset S.clock.Panel := Finset.univ
    exact ⟨P.inf' Finset.univ_nonempty f.blot.w, by simpa [P] using w,
      fun _ => Finset.inf'_le _ (Finset.mem_univ _)⟩
  obtain ⟨R,p,lb⟩ := this
  have hs : j ∈ A.slots := by simp [s]
  obtain ⟨b,hb,_⟩ := Finset.mem_image.mp hs
  exact ⟨_,D.aperture_pos x _ p (show A.Nonempty from ⟨_,hb⟩),_,_,_,
    hx,compact_image h s o,fun _ hb => ⟨_,Finset.mem_image_of_mem _ hb,rfl⟩,p,lb,le_rfl⟩

end Daylight
end OAI.NumberTheory.Langlands.LatticeModifications
