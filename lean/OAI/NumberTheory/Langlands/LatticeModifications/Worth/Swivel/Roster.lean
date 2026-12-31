module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Swivel.Ticket
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Voice

/-!
# Reading the roster
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth.Swivel

open Campaign Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type*} {U : UFrame I}
  {r : Station I l y} {A : Badges} {s : Spire l} {a : Airspace s}
  (h : Swivel r A a) {Ω : Set (Offset S.n F)} {k : Jordan (Offset.Haar S.n F S.b)}

variable (Ω k) in
abbrev roll := h.watch.roll r A h.views a.scene.duo (ticketed l Ω k) .ord

lemma country : (h.roll Ω k).country U ⊆ r.Home U A := by
  refine Set.iUnion_mono fun n => U.sees_mono ?_
  rintro _ ⟨_,_,q,t,_⟩
  exact ⟨q,h.moored.mp t⟩

/-- Matching fee schedule in a fixed-pair application.
In particular positivity fits on a ticket (ticketed support
may extend beyond the positivity locus). -/
structure Posting (k : Jordan (Offset.Haar S.n F S.b))
    (g : l.Imprint Ω → a.scene.duo.Strings → ℝ)
    (f : (Σ i, r.poses A i) → ℝ) : Prop where
  mark i x z : h.Ticket k x z → g z (h.back i x) = f ⟨i,x⟩
  hits i x : 0 < f ⟨i,x⟩ → ∃ z : l.Imprint Ω, h.Ticket k x z

variable {g : l.Imprint Ω → a.scene.duo.Strings → ℝ}
  {f : (Σ i, r.poses A i) → ℝ} {E : Type*}

lemma covers_ticket [Preorder E] {P : Surface (U.Sky (r.poses A)) E} {b : E}
    (pay : (h.roll Ω k).Strikes P b g) {c : ℝ} {w}
    (hw : w ∈ r.Home U A)
    (good : ∀ᶠ d in w.f, ∃ z, h.Ticket k d.2 z ∧ c ≤ g z (h.back d.1 d.2)) :
    P.bears b w c := by
  obtain ⟨n,hw⟩ := Set.mem_iUnion.mp hw
  change ∀ᶠ d in w.f, r.Quay A n d.1 d.2 at hw
  refine pay n c w ?_
  change ∀ᶠ d in w.f, d ∈ (h.roll Ω k).taken n g c
  filter_upwards [hw,good] with d hd hg
  obtain ⟨z,t,e⟩ := hg
  exact ⟨z,_,⟨hd.1,h.moored.mpr hd.2,t.1,t.2,rfl⟩,e⟩

variable {h}

lemma Posting.strikes [Preorder E] {P : Surface (U.Sky (r.poses A)) E}
    {b : E} (p : h.Posting k g f) (air : Airworthy f) :
    (h.roll Ω k).Strikes P b g ↔ P.Covers b (r.Home U A) (voice f) := by
  constructor
  · intro pay w hw
    apply P.close'
    intro c hc
    rcases le_or_gt c 0 with hc|pos
    · exact P.bears_free hc
    · refine h.covers_ticket pay hw ?_
      filter_upwards [(air.tendsto w).eventually (lt_mem_nhds hc)] with d hd
      obtain ⟨z,t⟩ := p.hits d.1 d.2 (pos.trans hd)
      exact ⟨z,t,hd.le.trans (p.mark _ _ _ t).ge⟩
  · intro pay
    refine Registry.strike_voice air ?_ (pay.subdomain h.country)
    rintro _ i x z _ ⟨_,_,s,e,rfl⟩
    exact (p.mark i x z ⟨s,e⟩).le

lemma Posting.bid [Lattice E] [Ranked E] [Lowers E] [OrderBot E]
    {P : Surface (U.Sky (r.poses A)) E}
    (p : h.Posting k g f) (air : Airworthy f) (rich : P.Rich (r.Home U A)) (cap : Capped g) :
    (h.roll Ω k).bid P g = P.env (r.Home U A) (voice f) :=
  eq_of_forall_ge_iff fun _ => by
    rw [Registry.bid_le (rich.subset h.country) cap,p.strikes air,
      (rich.forms (air.soft ?_)).le_iff]
    exact isOpen_iUnion fun _ => (U.isClopen_sees _).isOpen

end OAI.NumberTheory.Langlands.LatticeModifications.Worth.Swivel
