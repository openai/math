module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Oriel

/-!
The site/terrain interface to the core geometry estimates. The fiscal
 proof will use these and the (independent) `KH.FinUp` width upgrade.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Filter Supply PIT KH
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}

/-- Fresh ceiling, uniform over pledged apertures. -/
def Temperate (o : Outpost B) {l : S.Scope o.p} (D : Daylight S)
    (H : Legend.Patch l) : Prop :=
  ∀ {g : Rise l Unit} {a : District g}
    {I : Type} {U : UFrame I} {y : ℕ → S.QuakeShape} {d : Deck U} {T : I → Terrain l y} {F' f j K},
    Campaign a D H d T F' f j K →
    ∀ {M : Type} [Fintype M] (s : M → Sprig g) (q b : ℚ),
      (∀ m, Earns a.toll (s m)) →
      (∀ m, Morning D U T f ((s m).fleck T j) q) →
      0 < q → q ≤ 4*a.rate K → 0 < b →
      ∀ᶠ i in U.f,
        Ceiling o T f (fun m => (s m).fleck T j) q b (fun x => a.rent x b) i

def District.Plentiful {g : Rise l Unit} (a : District g) {I : Type} (U : UFrame I)
    {y : ℕ → S.QuakeShape} (T : I → Terrain l y) (b : ℚ)
    {M : Type} {w : I → Sigils} (k : M → ∀ i, o.Cuts S (w i)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : Finset M, ∀ᶠ i in U.f,
    (a.rent ((T i).sched.pigment (w i).forget) b - ε) * (T i).unit B.gears (w i)
      ≤ rk (R.sup fun m => k m i)

/-- Site payments approximated from below by mint receipts. -/
def Abundant (o : Outpost B) {l : S.Scope o.p} (D : Daylight S)
    (H : Legend.Patch l) : Prop :=
  ∀ {g : Rise l Unit} {a : District g}
    {I : Type} {U : UFrame I} {y : ℕ → S.QuakeShape} {d : Deck U} {T : I → Terrain l y} {F' f j K},
    Campaign a D H d T F' f j K →
    ∀ {M} (s : Coffer g M), a.Cut s →
    ∀ {x b A n}, Tier d f 3 x A n → XP.Live f (a.rate K) x b → 0 < b →
      ∀ k : M × Lift → ∀ i, o.Cuts S (glyph d A i),
        (∀ m, WaxYears d T ((s.mint m).fleck T j) b (k m)) →
        a.Plentiful U T b k ∧
        ∀ v : I → Ribbon o S,
          (∀ m, ∀ᶠ i in U.f, k m i ≤ v i b (glyph d A i)) →
          ∀ {P} {gall : Gallery P}, a.Shows H gall →
          ∀ u, Capturing (a.site gall u) d T f j (a.rate K) v b (glyph d A)

-- Elementary campaign lemmas, shared by estimates and the fiscal argument.
section

omit [GenericKit] [VelocityKit] [Serre.Available]

variable {p : Nat.Primes} {l : S.Scope p}
  {D : Daylight S} {H : Legend.Patch l} {g : Rise l Unit} {a : District g}
  {I : Type} {U : UFrame I} {y : ℕ → S.QuakeShape} {d : Deck U} {T : I → Terrain l y}
  {F' f : Face} {j : ℕ} {K : Set S.clock.Color}

lemma Host.morning (h : Host g U T f j K) (sound : a.Sound D H)
    {M} {s : Coffer g M} (cut : a.Cut s) {q : ℚ}
    (pos : 0 < q) (le : q ≤ 8*a.rate K)
    (m) :
    Morning D U T f ((s.mint m).fleck T j) q := by
  have cs := s.candle cut m
  obtain ⟨x,hx,hroot⟩ := h.daybreak cs
  refine ⟨pos, h.slots, h.ord sound.ordinary, h.native cs,
    _, _, _, hroot, h.compact, h.colors, one_pos, cs.stiff.one_le, ?_⟩
  rw [mul_one, rate_pullRoot]
  exact lt_of_le_of_lt (by exact_mod_cast le) (sound.radius h.belt _ hx)

lemma Campaign.morning (hc : Campaign a D H d T F' f j K)
    {M} {s : Coffer g M} (cut : a.Cut s) {q : ℚ}
    (pos : 0 < q) (le : q ≤ 8*a.rate K)
    (m) :
    Morning D U T f ((s.mint m).fleck T j) q :=
  hc.host.morning hc.sound cut pos le m

lemma Host.mem (h : Host g U T f j K) : j ∈ f.slots := by simp [h.slots]

lemma Host.epoch (h : Host g U T f j K) (e : U.Epoch) :
    ∀ᶠ i in U.f, Host g (e.inn i) T f j K := by
  filter_upwards [e.eventually_iff.mp h.pins, e.eventually_iff.mp h.colors]
    with _ p c
  exact ⟨h.belt,h.slots,p,c⟩

lemma Campaign.holds (hc : Campaign a D H d T F' f j K)
    {P} {b : Gallery P} (hs : a.Shows H b) :
    Holds H d T F' P j := by
  refine ⟨hs.honest,?_⟩
  filter_upwards [hc.host.epoch d.epoch, hc.fitting.epoch d.epoch] with i h hz
  obtain ⟨t,ht,c⟩ := hz.limit
  have pin := pinned_limit h.pins c (Face.slots_mono hc.sub hc.host.mem)
  exact ⟨t,ht,c,hs.openAt _ _ pin⟩

lemma Campaign.smaller (hc : Campaign a D H d T F' f j K) {f' : Face}
    (sub : f' ⊆ f) (slots : f'.slots = {j}) :
    Campaign a D H d T F' f' j K :=
  ⟨hc.sound,hc.host.down sub slots, Finset.Subset.trans sub hc.sub,
   hc.fitting,hc.under, fun _ m => Finset.Subset.trans sub (hc.covers _ m)⟩

end

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
