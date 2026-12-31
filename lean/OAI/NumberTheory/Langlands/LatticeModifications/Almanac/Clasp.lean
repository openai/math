module

public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Placard

/-!
# Clasp across a lag

Two eras of actual placements on the same banner. Given a cut in
each, we need to certify: if the second contains the gift then
the first does too. To that end we describe a test `Clasp` of
approximate containment at the level of receipts of the two
eras. The same test suffices on a family of epoch pairs, if the
witnesses are uniform.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Almanac

open Anchor Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
variable [GenericKit.{0}] {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {b : Banner l a} {I : Type}
variable {T : I → Terrain l (fun _ => a)} {s : I → Shipment}

namespace Placard

variable (P : Placard o b T s) (U : UFrame I) (x : ∀ i, o.Cuts S (s i).w)

/-- Keeping the receipts to a given accuracy, uniformly at centers
through depth δ. -/
def Kept (p : Portico S) (q : Fare) (δ ε : ℝ) : Prop :=
  ∀ᶠ i in U.f, ∀ c, b.Near (T i).venue δ c →
    gap (P.receipt i p q c) (x i) / (T i).unit B.gears (s i).w ≤ ε

variable {P U x} {p : Portico S} {q : Fare} {δ ε : ℝ}

lemma Kept.mono (h : P.Kept U x p q δ ε) {δ' ε' : ℝ} (d : δ ≤ δ') (e : ε ≤ ε') :
    P.Kept U x p q δ' ε' :=
  Eventually.mono h fun _ hi c g => (hi c (g.mono d)).trans e


lemma kept_iff :
    P.Kept U x p q δ ε ↔
      ∀ c : b.Centers (venues T), (∀ᶠ i in U.f, b.Near (T i).venue δ (c i)) →
        ∀ᶠ i in U.f, gap (P.receipt i p q (c i)) (x i) / (T i).unit B.gears (s i).w ≤ ε := by
  rw [Kept,U.eventually_forall]
  refine forall_congr' fun c => ?_
  rw [Ultrafilter.eventually_imp]

lemma Invests.gift_le_iff_kept [U.CI] {μ : ℝ} (h : P.Invests U μ)
    {k} (t : (actualTariff o T s U).Tracks x k)
    {Ω : Plaque S} :
    P.gift U Ω ≤ k ↔
      ∀ p, b.Reads p → p.Inside Ω → ∀ q : Fare, q.Fits b.j →
        ∀ δ > 0, ∀ ε > 0, P.Kept U x p q δ ε := by
  rw [h.gift_le_iff t]
  constructor
  · intro he p r g q f δ d ε e
    refine kept_iff.mpr fun c hc => ?_
    exact (he ⟨p,q,c⟩ ⟨⟨r,f,δ,d,hc⟩,g⟩).eventually (ge_mem_nhds e)
  · intro he d g
    obtain ⟨δ,pδ,c⟩ := g.nears
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun _ =>
      ha.trans_le (div_nonneg (gap_nonneg ..) (Terrain.unit_pos ..).le),fun a ha => ?_⟩
    obtain ⟨e,pe,ea⟩ := exists_between ha
    exact (kept_iff.mp (he _ g.reads g.inside _ g.fits δ pδ e pe) _ c).mono
      fun _ hi => hi.trans_lt ea


end Placard

variable {J : Type} {T' : J → Terrain l (fun _ => a)} {s' : J → Shipment}
  (P : Placard o b T s) (U : UFrame I) (x : ∀ i, o.Cuts S (s i).w)
  (Q : Placard o b T' s') (V : UFrame J) (y : ∀ i, o.Cuts S (s' i).w)

def Clasp : Prop :=
  ∀ p, b.Reads p → ∀ q : Fare, q.Fits b.j →
    ∀ δ > 0, ∀ ε > 0,
    ∃ G : Finset Fare, (∀ f ∈ G, f.Fits b.j) ∧ ∃ τ > 0, ∃ η > 0,
      (∀ f ∈ G, Q.Kept V y p f τ η) → P.Kept U x p q δ ε

variable {P U x Q V y}

lemma Clasp.cover (c : Clasp P U x Q V y) [U.CI] [V.CI]
    {μ ν} (h : P.Invests U μ) (g : Q.Invests V ν)
    {j k} (t : (actualTariff o T s U).Tracks x j)
    (t' : (actualTariff o T' s' V).Tracks y k)
    {Ω} (le : Q.gift V Ω ≤ k) :
    P.gift U Ω ≤ j := by
  rw [h.gift_le_iff_kept t]
  rw [g.gift_le_iff_kept t'] at le
  intro p r i q f δ d ε e
  obtain ⟨G,gG,τ,tτ,η,eη,a⟩ := c p r q f δ d ε e
  exact a fun j hj => le p r i j (gG j hj) τ tτ η eη


variable {K : Type} {L : UFrame K} {e : K → UFrame I} {e' : K → UFrame J}

omit [GenericKit] in
def Averages (L : UFrame K) (e : K → UFrame I) (U : UFrame I) : Prop :=
  ∀ {p : I → Prop}, (∀ᶠ i in U.f, p i) ↔ ∀ᶠ k in L.f, ∀ᶠ i in (e k).f, p i

omit [GenericKit] in
lemma averages_epoch (E : U.Epoch) : Averages U E.inn U :=
  fun {_} => E.eventually_iff

omit [GenericKit] in
lemma Averages.reindex (h : Averages L e U) (r : V.Reindex L) :
    Averages V (e ∘ r) U :=
  fun {_} => h.trans r.eventually_iff.symm

lemma Averages.kept (h : Averages L e U) {p q δ ε} :
    P.Kept U x p q δ ε ↔ ∀ᶠ k in L.f, P.Kept (e k) x p q δ ε :=
  h

lemma clasp_of_epoch (l : Averages L e U) (r : Averages L e' V)
    (h : ∀ p, b.Reads p → ∀ q : Fare, q.Fits b.j →
      ∀ δ > 0, ∀ ε > 0,
      ∃ G : Finset Fare, (∀ f ∈ G, f.Fits b.j) ∧ ∃ τ > 0, ∃ η > 0,
      ∀ᶠ k in L.f, (∀ f ∈ G, Q.Kept (e' k) y p f τ η) → P.Kept (e k) x p q δ ε) :
    Clasp P U x Q V y := by
  intro p rp q fq δ d ε z
  obtain ⟨G,gG,τ,tτ,η,eη,c⟩ := h p rp q fq δ d ε z

  refine ⟨G,gG,τ,tτ,η,eη,fun u => l.kept.mpr ?_⟩
  have v : ∀ᶠ k in L.f, ∀ f ∈ G, Q.Kept (e' k) y p f τ η :=
    (eventually_all_finset _).mpr fun f hf => r.kept.mp (u f hf)
  filter_upwards [c,v] with k ck vk using ck vk

end OAI.NumberTheory.Langlands.LatticeModifications.Almanac
