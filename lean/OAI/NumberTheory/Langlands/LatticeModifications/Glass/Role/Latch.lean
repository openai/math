module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Antenna
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Wick

/-!
# At teeth: align, crop, and lower
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role

open CategoryTheory.Langlands


set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U}

open scoped Ac
open Depths

variable {k : ℕ} {N : Plinth r.v k} {a : Badge}

open Plinth Station

variable {X : Role U r} {b : Audio f C P v}
  {G : N.Grille} {z : Dance S} {w : I → Dance S} {s : Tint} {j : ArchFiber S I}
  {B E H T : ℝ}

variable {x y' : (X.aerial b).Frames v} {h : ℝ} {L : N.Regions}

lemma hit_grow (hx : X.hit b N s x j L h) (le : ∀ᶠ i in U.f, x i ≤ y' i) :
    X.hit b N s y' j L h := by
  intro ε he
  filter_upwards [le, hx ε he] with i hi hi' p hp
  exact (gap_anti_right hi _).trans (hi' p hp)

lemma hit_crop (hx : X.hit b N s x j L h) (hh : 0 ≤ h) :
    X.hit b N s (fun i => crop (v.width i * h) (x i)) j L h := by
  obtain ⟨_, _, e⟩ := (X.play_valid b s).ticket v hh
  intro ε he
  filter_upwards [hx ε he, e] with i hi hi' p hp
  have e := (crop_gap (v.width i * h) _ _).trans (hi p hp)
  rw [crop_same (hi' p h le_rfl).killed] at e
  exact e

lemma hit_dunk (hx : X.hit b N s x j L h) {t} (ht : 0 ≤ t) :
    X.hit b N s (fun i => dunk (v.width i * t) (x i)) j L (h-t) := by
  intro ε he
  filter_upwards [hx ε he, (X.sales b s).item_lower h] with i hi hi' p hp
  have e : dunk (v.width i * t) ((X.play b s).item v i p h) =
      (X.play b s).item v i p (h-t) := hi' p h t le_rfl ht
  rw [← e]
  exact (dunk_gap _ _ _).trans (hi p hp)

def Toothy (U : UFrame I) (q : I → S.clock.Osc → Finset ℕ) (n : I → Index S) :=
  ∀ᶠ i in U.f, ∀ d, n i d ∈ q i d

lemma hit_teeth {ρ q}
    (hx : ∀ n, Toothy U q n → X.hit b N s x j (G.arm w n ρ) h) :
    X.hit b N s x j (G.teeth w q ρ) h := by
  intro ε he
  by_contra hc
  let Bad i (n : Index S) :=
    (∀ d, n d ∈ q i d) ∧ ∃ p : X.sites i,
      (⟨i, p⟩ : Σ i, X.sites i) ∈ j.restrict r X.A k (G.arm w (fun _ => n) ρ) ∧
      ¬ gap ((X.play b s).item v i p h) (x i) ≤ ε * (v.width i * (X.play b s).mass i)
  have bad : ∀ᶠ i in U.f, ∃ n, Bad i n := by
    filter_upwards [Ultrafilter.eventually_not.mpr hc] with i hi
    simp only [not_forall] at hi
    obtain ⟨p, ⟨hk, h₁, h₂, n, hn, e⟩, low⟩ := hi
    exact ⟨n, hn, p, ⟨hk, h₁, h₂, e⟩, low⟩
  obtain ⟨n, hn⟩ := U.eventually_exists.mp bad
  obtain ⟨i, gi, -, p, e, low⟩ := ((hx n (hn.mono fun _ h => h.1) ε he).and hn).exists
  exact low (gi p e)

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
