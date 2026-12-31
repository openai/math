module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Polaris
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Coffer
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting

/-!
Hosting a static Lounge geometry on the moving Terrain.

The exact slot quake shape and β tags are required, on a large set of years.
Slots and tags *outside* this one slot are not constrained by these definitions.
The campaign-level fitting requirements are separate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Wall MGL FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

open Filter Supply

variable {g : Rise l Unit} {I : Type} {U : UFrame I}
  {y : ℕ → S.QuakeShape}

abbrev Pinned (g : Rise l Unit) (t : Terrain l y) (j : ℕ) :=
  t.venue.quake j = peak g

structure Host (g : Rise l Unit) (U : UFrame I) (T : I → Terrain l y) (f : Face)
    (j : ℕ) (K : Set S.clock.Color) : Prop where
  belt : Belt g K
  slots : f.slots = {j}
  pins : ∀ᶠ i in U.f, Pinned g (T i) j
  colors : ∀ᶠ i in U.f, ∀ c ∈ f, (T i).colors c ∈ K

namespace Sprig

open Classical in
def bud (s : Sprig g) (q : l.Quake) : Option (q.String false) :=
  if h : q = peak g then some (h.symm ▸ s.pose) else none

@[simp] lemma bud_peak (s : Sprig g) : s.bud (peak g) = some s.pose :=
  dite_eq_left rfl

abbrev onYear (s : Sprig g) (t : Terrain l y) (j : ℕ) := s.bud (t.venue.quake j)

abbrev fleck (s : Sprig g) (T : I → Terrain l y) (j : ℕ) :
    Fleck (fun i => (T i).venue) j :=
  ⟨s.blot, fun i => s.onYear (T i) j⟩

end Sprig

variable {T : I → Terrain l y} {j : ℕ} {f : Face} {K : Set S.clock.Color}

def castPair {q q' : l.Quake} (h : q = q') (x : q.Pair) : q'.Pair := h ▸ x

def pullRoot {a a' : S.QuakeShape} (h : a = a') (x : l.RootDay a') :
    l.RootDay a := h.symm ▸ x

lemma rate_pullRoot {a a' : S.QuakeShape} (h : a = a') (x : l.RootDay a')
    (d : Daylight S) (K) :
    d.rate l (pullRoot h x) K = d.rate l x K := by
  cases h; rfl

lemma reads_pullRoot {a a' : S.QuakeShape} (h : a = a') (x : l.RootDay a')
    (b : Blot S) :
    b.Reads (pullRoot h x) ↔ b.Reads x := by
  cases h; rfl

private lemma near_q {s : Sprig g} {x : Root g} {d}
    (H : Tags.String.Synch d x s.pose)
    {q : l.Quake} (h : q = peak g) :
    ∃ z ∈ s.bud q,
      Tags.String.Synch d (pullRoot (congrArg (fun r : l.Quake => r.shape) h) x) z := by
  subst q
  exact ⟨_, s.bud_peak, H⟩

private lemma zone_q {q : l.Quake} (h : q = peak g)
    (s : Sprig g) {D} (x : q.Pair) :
    (∃ y ∈ s.bud q, x ∈ s.blot.spot y D) ↔ castPair h x ∈ s.spot D := by
  subst q
  simp [castPair, Sprig.spot]

lemma zone_iff {i} (h : Pinned g (T i) j) (s : Sprig g)
    (D) (x : ((T i).venue.quake j).Pair) :
    x ∈ (s.fleck T j).zone i D ↔ castPair h x ∈ s.spot D :=
  zone_q h s x

lemma Host.shape (h : Host g U T f j K) : y j = g.y () := by
  obtain ⟨_, e⟩ := h.pins.exists
  exact congrArg (fun r : l.Quake => r.shape) e

lemma Host.daybreak (h : Host g U T f j K) {Y} {s : Sprig g} (c : Candle Y s) :
    ∃ x ∈ Y, (s.fleck T j).FirstLight U (pullRoot h.shape x) := by
  obtain ⟨x,hx,r,d,hd,H⟩ := c.lit
  exact ⟨_, hx, (reads_pullRoot ..).mpr r, d, hd, h.pins.mono (fun _ e => near_q H e)⟩

lemma Host.ord (h : Host g U T f j K) (ho : g.Ordinary) :
    (y j).Ordinary := h.shape.symm ▸ ho ()

lemma Host.compact (h : Host g U T f j K) : Daylight.Compact p (y j) K :=
  h.shape.symm ▸ h.belt

lemma Host.native (h : Host g U T f j K) {Y} {s : Sprig g} (c : Candle Y s) :
    S.clock.Native p ((y j).order false) (s.fleck T j).blot.w := by
  change S.clock.Native _ _ s.blot.w
  rw [h.shape]
  exact c.stiff.native

lemma Host.down (h : Host g U T f j K) {g' : Face} (sub : g' ⊆ f)
    (hs : g'.slots = {j}) :
    Host g U T g' j K :=
  ⟨h.belt,hs,h.pins,h.colors.mono (fun _ c i hi => c i (sub hi))⟩

lemma pinned_limit {t : Terrain l y} (pins : ∀ᶠ i in U.f, Pinned g (T i) j)
    (c : Terrain.Climate U f T t) (hj : j ∈ f.slots) : Pinned g t j := by
  have shape : y j = g.y () :=
    let ⟨_, e⟩ := pins.exists
    congrArg (fun r : l.Quake => r.shape) e
  have tags : t.venue.tag j = (peak g).tag := by
    symm
    funext k
    apply Tag.ext
    apply sub_eq_zero.mp
    apply Witt.bracket_sep
    intro d
    have hp : Real.log p ≠ 0 :=
      (Real.log_pos (by exact_mod_cast p.property.one_lt)).ne'
    obtain ⟨i, h, near⟩ := (pins.and (c.venue j hj k (d * Real.log p))).exists
    have e : (T i).venue.tag j = (peak g).tag :=
      congrArg (fun r : l.Quake => r.tag) h
    rw [e] at near
    rwa [Tags.integralDepth, mul_div_cancel_right₀ _ hp] at near
  exact congr (congrArg FieldSetup.Scope.Quake.mk shape) tags

lemma Host.constant (h : Host g U T f j K) :
    ∀ᶠ i in U.f, ∀ (J : Type) (V : UFrame J), Host g V (fun _ => T i) f j K := by
  filter_upwards [h.pins,h.colors] with i hi hc
  exact fun _ _ => ⟨h.belt,h.slots,Eventually.of_forall (fun _ => hi),
    Eventually.of_forall (fun _ => hc)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
