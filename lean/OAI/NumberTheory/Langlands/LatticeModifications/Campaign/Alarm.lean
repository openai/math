module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Skyfall
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Registry

/-!
# Airborne alerts

Transfer from a pressure failure at one registry to failure on the rain.
Claimed prices, whether at registry or as receipts for bills, are preserved
as lower bounds.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign

open Filter Set _root_.Topology Gale

universe u
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

variable {I : Type u} {U : UFrame I} {r : Station I l y} {a : Badges}
  {w : Arrays S a.slots} {H : ℝ} {β : I → ℝ}
  {X D : Type}

namespace Skyfall

variable (s : Skyfall r U a w β H)

def Reads (B : Registry (r.poses a) X D) (g : D → X → ℝ) :=
  ∀ n d, s.High (B.taken n g d) d

/-- Data for an alarm against the named offer `h`. Offer is in page units.
In particular if we are proving an offer `h'` incurs friction at most ε,
here `h` should be `h' - ε`, not `h'`. -/
structure Alarm (B : Registry (r.poses a) X D) (h : D → X → ℝ) where
  site : ∀ i, r.poses a i
  label : I → D
  point : I → X
  repr : ∃ n, ∀ i, B.repr n i (site i) (label i) (point i)
  gap : ∃ b d, b < d ∧ (∀ i, d ≤ h (label i) (point i)) ∧
    ∀ᶠ i in U.f, s.rain i (site i) ≤ β i * b

end Skyfall

def Registry.pullbackAlong (B : Registry (r.poses a) X D) {J : Type u} (f : J → I) :
    Registry ((r.reindex f).poses a) X D where
  repr n j := B.repr n (f j)

variable {A : Type*} [Preorder A] {E : Surface (U.Sky (r.poses a)) A}

def Skyfall.Carries {J : Type u} {V : UFrame J} (f : J → I)
    (s : Skyfall (r.reindex f) V a w (β ∘ f) H)
    (E : Surface (U.Sky (r.poses a)) A) (m : A) (K : ℝ) :=
  ∀ set d, d ≤ K → E.Covers m (U.sees set) (fun _ => d) →
    s.High {p | ⟨f p.1,p.2⟩ ∈ set} d

lemma Audible.strikes (aud : Audible r U a w β E)
    (m : A) {B B' : Registry (r.poses a) X D} {g h : D → X → ℝ}
    (reads : B.Strikes E m g) (cap : Capped g) (K : ℝ)
    (solve : ∀ {J : Type u} {V : UFrame J} (f : J → I), Tendsto f V.f U.f →
      ∀ {H} (s : Skyfall (r.reindex f) V a w (β ∘ f) H), s.Carries f E m K →
        s.Reads (B.pullbackAlong f) g → s.Alarm (B'.pullbackAlong f) h → False) :
    B'.Strikes E m h := by
  intro n d
  by_contra bad
  obtain ⟨M,cap⟩ := cap
  let H := max 1 (max M (max K d))
  have hM : M ≤ H := le_trans (le_max_left ..) (le_max_right ..)
  have hh : max K d ≤ H := le_trans (le_max_right ..) (le_max_right ..)
  let Y i := {p : r.poses a i × D × X //
    B'.repr n i p.1 p.2.1 p.2.2 ∧ d ≤ h p.2.1 p.2.2}
  let site i (p : Y i) := p.val.1
  have miss : ¬ E.Covers m (U.sees {p | p.2 ∈ range (site p.1)}) (fun _ => d) := by
    have : {p : Σ i, r.poses a i | p.2 ∈ range (site p.1)} = B'.taken n h d := by
      ext ⟨i,x⟩
      change x ∈ range (site i) ↔ _
      constructor
      · rintro ⟨⟨⟨_,z,y⟩,h⟩,rfl⟩
        exact ⟨z,y,h⟩
      · rintro ⟨z,y,h⟩
        exact ⟨⟨⟨x,z,y⟩,h⟩,rfl⟩
    rw [this]; exact bad
  obtain ⟨J,V,f,hf,s,high,b,hb,z,hz⟩ :=
    aud m H (lt_of_lt_of_le zero_lt_one (le_max_left ..))
      Y site d ((le_max_right ..).trans hh) miss
  apply solve f hf s
  · exact fun _ _ h => high _ _ (h.trans ((le_max_left ..).trans hh))
  · intro n' c
    by_cases hc : c ≤ M
    · exact high _ _ (hc.trans hM) (reads n' c)
    intro _ _
    exact .of_forall fun _ _ ⟨_,_,_,hr⟩ => False.elim (hc (hr.trans (cap ..)))
  · exact ⟨_,_,_,⟨n,fun i => (z i).2.1⟩, b,d,hb,fun i => (z i).2.2,hz⟩
