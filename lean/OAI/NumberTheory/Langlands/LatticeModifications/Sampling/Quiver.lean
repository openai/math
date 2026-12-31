module

public import OAI.NumberTheory.Langlands.AG.UltraCharted
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStage
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Selection
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStageExist

/-! # Tubes on a space

No boundedness imposed on the rings of testing charts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory Filter
open scoped Ultra

variable {G : Ground} {X : Space G.k} {F : FieldOver G}

structure Crossbow (s : Set X.Pt) where
  A : G.Alg
  x : X A
  eqs : Set A
  cuts (P) : eqs ⊆ (P : PrimeSpectrum A).asIdeal → point x P ∈ s

/-- Points meeting through this chart to specified precision. -/
def Crossbow.zone {s : Set X.Pt} (q : Crossbow s) (c : ℝ) :
    Set (X F.ring) :=
  {y | ∃ g : q.A ⟶ F.ring, X.map g q.x = y ∧ ∀ a ∈ q.eqs, ‖(g a : unitBall F.K)‖ ≤ c}

variable {I : Type} {U : UFrame I}

abbrev crumb (T : TwoStage F U) : U.up F.ring ⟶ CommAlgCat.of G.k T.O :=
  CommAlgCat.ofHom T.reduce

abbrev fling (U : UFrame I) {A B : G.Alg} (f : I → (A ⟶ B)) :=
  UFrame.family f ≫ U.ult B

lemma fling_rep (U : UFrame I) {A B : G.Alg} (x : X A) (f : I → (A ⟶ B)) :
    U.Rep (X.map (fling U f) x) (fun i => X.map (f i) x) :=
  ⟨X.map (UFrame.family f) x,(X.map_comp ..).symm,.of_forall fun _ => (X.map_comp ..).symm⟩

lemma crumb_zero (T : TwoStage F U) {A} (f : I → (A ⟶ F.ring)) (a : A) :
    (fling U f ≫ crumb T) a = 0 ↔ ∃ c < (1 : ℝ), ∀ᶠ i in U.f, ‖(f i a : unitBall F.K)‖ ≤ c :=
  T.reduce_zero _

def Tube (s : Set X.Pt) (Z : Set (X F.ring)) : Prop :=
  ∀ {A} (x : X A) (f : A),
    (∀ P, point x P ∈ s → f ∈ P.asIdeal) →
    ∃ c < 1, ∀ g : A ⟶ F.ring, X.map g x ∈ Z →
      ‖(g f : unitBall F.K)‖ ≤ c

variable {s : Set X.Pt} {Z : Set (X F.ring)}

lemma tube_of_crumb
    (h : ∀ (U : UFrame ℕ) (T : TwoStage F U) (x : X (U.up F.ring)) (ys),
      U.Rep x ys → (∀ i, ys i ∈ Z) → point (X.map (crumb T) x) ⊥ ∈ s) :
    Tube s Z := by
  intro A x a ha
  by_contra! bad
  obtain ⟨u, -,hu,hlim⟩ := exists_seq_strictMono_tendsto (1 : ℝ)
  choose f hZ hi using fun i => bad (u i) (hu i)
  let Δ : UFrame ℕ := ⟨Ultrafilter.of atTop⟩
  obtain ⟨T⟩ := TwoStage.nonempty F Δ
  have e := h Δ T _ _ (fling_rep Δ x f) hZ
  rw [← X.map_comp,point_map] at e
  obtain ⟨c,hc,ev⟩ := (crumb_zero T f a).mp (ha _ e)
  have small : ∀ᶠ i in Δ.f, c < u i :=
    (hlim.eventually (lt_mem_nhds hc)).filter_mono (Ultrafilter.of_le _)
  obtain ⟨i,h₁,h₂⟩ := (ev.and small).exists
  exact (h₂.trans (hi i)).not_ge h₁

lemma Crossbow.tube [UltraCharted G.k] (hx : Charted X) (q : Crossbow s)
    {c : ℝ} (hc : c < 1) : Tube s (q.zone (F := F) c) := by
  refine tube_of_crumb ?_
  intro Δ T x ys rep hy
  choose f he small using hy
  have eq := ((hx.repExact Δ F.ball_vClosed).eq_iff (fling_rep Δ q.x f) rep).mpr
    (.of_forall he)
  rw [← eq, ← X.map_comp, point_map]
  exact q.cuts _ fun a ha => (crumb_zero T f a).mpr ⟨c,hc,.of_forall fun i => small i _ ha⟩

lemma tube_finite {J : Type*} (i : Finset J) (t : J → Set (X F.ring))
    (h : ∀ j ∈ i, Tube s (t j)) (covered : Z ⊆ ⋃ j ∈ i, t j) : Tube s Z := by
  intro A x a ha
  choose b hb he using fun j : i => h j j.property x a ha
  obtain ⟨c,hc,hc'⟩ : ∃ c < 1, ∀ j, b j ≤ c := by
    cases isEmpty_or_nonempty i
    · exact ⟨0, zero_lt_one, isEmptyElim⟩
    obtain ⟨j,hj⟩ := Finite.exists_max b
    exact ⟨_,hb j,hj⟩
  refine ⟨c,hc,fun f hf => ?_⟩
  obtain ⟨j,hj,e⟩ := Set.mem_iUnion₂.mp (covered hf)
  exact (he ⟨j,hj⟩ f e).trans (hc' _)

lemma Tube.crumb_mem (h : Tube s Z) (hs : IsClosed s) (T : TwoStage F U)
    {x : X (U.up F.ring)} {ys} (rep : U.Rep x ys)
    (hy : ∀ᶠ i in U.f, ys i ∈ Z) :
    point (X.map (crumb T) x) ⊥ ∈ s := by
  obtain ⟨x,rfl,e⟩ := rep
  rw [← X.map_comp, point_map]
  have cl := hs.preimage (continuous_point x)
  change primeMap _ _ ∈ point x ⁻¹' s
  rw [← cl.closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
  intro a ha
  obtain ⟨c,hc,he⟩ := h x a (fun P hp => (PrimeSpectrum.mem_vanishingIdeal _ _).mp ha P hp)
  refine (crumb_zero T (UFrame.proj _) a).mpr ⟨c,hc,?_⟩
  filter_upwards [e,hy] with i ei hi
  exact he _ (ei.symm ▸ hi)

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
