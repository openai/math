module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flicker
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Ratio

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open CategoryTheory AG Rain

variable {R : Roster} {S : Shape R} {A B : R.Alg}


open Space

private lemma ratio [PerfectRing A R.p]
    {x : S.atlas ⊤ A} {g g' : R.RatGauge A} {i : R.I}
    (hg : S.Mark x i g) (hg' : S.Mark x i g') :
    ∃ u : PrimeSpectrum A → R.J, Continuous u ∧
    ∀ {B : R.Alg} [PerfectRing B R.p] [IsDomain B] (f : A ⟶ B),
      R.ratConst B (u (primeMap f ⊥)) * R.ratMap f g = R.ratMap f g' := by
  have fix : R.ratF A (g' * g⁻¹) = g' * g⁻¹ := by
    rw [map_mul, map_inv]
    conv_rhs => rw [hg, hg']
    rw [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  obtain ⟨u, hu, e⟩ := R.ratio_exists fix
  exact ⟨u, hu, fun f => by rw [← e f, map_mul, map_inv, inv_mul_cancel_right]⟩

lemma Badge.rainRatio [PerfectRing A R.p] (b c : Badge S A) (e : b.data = c.data) :
    ∃ u : PrimeSpectrum A → R.JAll, Continuous u ∧
    ∀ {B : R.Alg} [PerfectRing B R.p] [IsDomain B] (f : A ⟶ B),
      u (primeMap f ⊥) • b.map f = c.map f := by
  choose v hv E using fun i => ratio (b.mark i)
    (show S.Mark _ i (c.g i) from e.symm ▸ c.mark i)
  exact ⟨fun a i => v i a, continuous_pi hv,
    fun f => Badge.ext (congrArg ((S.atlas ⊤).map f) e) (funext fun i => E i f)⟩

lemma Badge.smul_domain [PerfectRing A R.p] [IsDomain A] (b c : Badge S A) (e : b.data = c.data) :
    ∃ j : R.JAll, j • b = c := by
  obtain ⟨_, _, E⟩ := b.rainRatio c e
  have a := E (𝟙 A)
  rw [Badge.map_id, Badge.map_id] at a
  exact ⟨_, a⟩

private lemma to_badge [PerfectRing A R.p] (x : Inspector S A)
    (h : ∀ i, S.Markable x.x i) : ∃ c : Badge S A, c.inspector = x := by
  have h' i : S.Markable ((S.atlas ⊤).map (𝟙 A) x.x) i := by rw [Space.map_id]; exact h i
  let c : Badge S A := ⟨_, _, fun i => x.mark (𝟙 A) i (h' i)⟩
  exact ⟨c, Inspector.ext ((S.atlas ⊤).map_id x.x)
    (fun f i _ _ => x.natural (𝟙 A) f _ (Category.id_comp _) i _ _)⟩

lemma rainFlicker (R : Roster) : Flicker R where
  ratio {S} {A} _ x b e := by
    obtain ⟨c, rfl⟩ := to_badge x (by rw [e]; exact fun i => ⟨_, b.mark i⟩)
    obtain ⟨u, hu, E⟩ := c.rainRatio b e
    refine ⟨u, hu, fun P φ => ?_⟩
    have : IsDomain P.R := P.isField.isDomain
    rw [Badge.map_inspector, ← Badge.smul_inspector, ← E φ]
    rfl

namespace Inspector

variable (x y : Inspector S A)

private def Offers (i : R.I) (j : R.J) {B : R.Alg} [PerfectRing B R.p] (f : A ⟶ B) : Prop :=
  ∃ h h', R.ratConst B j * x.marker f i h = y.marker f i h'

private lemma markable_more {f : A ⟶ B} {i : R.I} (h : S.Markable ((S.atlas ⊤).map f x.x) i)
    {C} (g : B ⟶ C) :
    S.Markable ((S.atlas ⊤).map (f ≫ g) x.x) i := by
  rw [Space.map_comp]; exact h.map g

private lemma more [PerfectRing B R.p] {f : A ⟶ B} {i : R.I} {j : R.J}
    (o : Offers x y i j f) {C : R.Alg} [PerfectRing C R.p] (g : B ⟶ C) :
    Offers x y i j (f ≫ g) := by
  obtain ⟨h, h', e⟩ := o
  refine ⟨markable_more x h g, markable_more y h' g, ?_⟩
  rw [← x.natural _ g _ rfl _ h, ← y.natural _ g _ rfl _ h', ← e, map_mul, R.ratMap_ratConst]

private lemma unique_offer [PerfectRing B R.p] [Nontrivial B] {f : A ⟶ B}
    {i : R.I} {j j' : R.J}
    (o : Offers x y i j f) (o' : Offers x y i j' f) : j = j' := by
  obtain ⟨_, _, e⟩ := o
  obtain ⟨_, _, e'⟩ := o'
  exact R.ratConst_injective B (mul_right_cancel (e.trans e'.symm))

private def Offered (i : R.I) (j : R.J) : Prop :=
  ∃ (B : R.Alg) (_ : PerfectRing B R.p) (_ : IsDomain B) (f : A ⟶ B), Offers x y i j f

private lemma match_offers (hA : IsField A) (i : R.I) :
    ∃ j, ∀ k, Offered x y i k → j = k := by
  by_cases h : ∃ j, Offered x y i j
  · obtain ⟨j, B, _, _, f, o⟩ := h
    refine ⟨j, ?_⟩
    rintro k ⟨C, _, _, g, o'⟩
    obtain ⟨P, φ, -⟩ := Prism.of_prime (⊥ : PrimeSpectrum B)
    have : Subsingleton (PrimeSpectrum A) := by
      let := hA.toField
      infer_instance
    obtain ⟨Q, ψ, ρ, e, -⟩ := P.extends_prime (f ≫ φ) g ⊥ (Subsingleton.elim ..)
    have both := more x y (more x y o φ) ψ
    rw [e] at both
    have : IsDomain Q.R := Q.isField.isDomain
    exact unique_offer x y both (more x y o' ρ)
  · exact ⟨1, fun k o => (h ⟨k, o⟩).elim⟩

lemma smul_field (hA : IsField A) (e : x.x = y.x) : ∃ j : R.JAll, j • x = y := by
  choose j hj using match_offers x y hA
  refine ⟨j, Inspector.ext e ?_⟩
  intro B _ f i h h'
  change S.Markable ((S.atlas ⊤).map f x.x) i at h
  change R.ratConst B (j i) * x.marker f i h = _
  obtain ⟨u, _, E⟩ := ratio (x.mark f i h)
    (show S.Mark _ i (y.marker f i h') from e.symm ▸ y.mark f i h')
  apply R.rat_ext
  intro C _ hC g
  have := hC.isDomain
  rw [map_mul, R.ratMap_ratConst, hj i (u (primeMap g ⊥)) ?_]
  · exact E g
  · refine ⟨C, ‹_›, ‹_›, f ≫ g, markable_more x h g, markable_more y h' g, ?_⟩
    rw [← x.natural _ g _ rfl _ h, ← y.natural _ g _ rfl _ h']
    exact E g

end Inspector
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
