module

public import OAI.NumberTheory.Transcendence.Curves.Paths.EtalePathMap
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import OAI.NumberTheory.Transcendence.PeriodSystems.EtalePathAutomorphisms
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport.AdelicMatrices
import OAI.NumberTheory.Transcendence.Arith.Local.Action
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Tate characters of étale paths

For a path between two complex points over the rationals, the Tate character
is independent of the automorphism of the complex numbers inducing the path.
It agrees with transport of all prime-power roots of unity. It pulls back to
schemes over the rationals and is trivial on paths from the complex topology.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter

open _root_.AlgebraicGeometry Curves.Paths

open Curves

abbrev RationalPoint := (Sp ℚ).pt ℂ

def ofAutomorphism {x y : RationalPoint} (σ : ℂ ≃+* ℂ) : ComplexEtalePath x y :=
  (EtEmbedding.rat σ.toRingHom).path

/-- Cyclotomic character. -/
def character (p : ℕ) [Fact p.Prime] {x y : RationalPoint} (w : ComplexEtalePath x y) : ℤ_[p]ˣ :=
  cyclotomicCharacter ℂ p (Classical.epsilon fun σ => ofAutomorphism σ = w)

def primePowerRoots (p : ℕ) [Fact p.Prime] (n : ℕ) : EtRoot ℚ :=
  have : 0 < p := (Fact.out : p.Prime).pos
  ⟨p ^ n, by positivity, 1, isUnit_one, isUnit_iff_ne_zero.mpr (by positivity)⟩

/-- Agreement with roots of unity. -/
def RootTransport : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) {x y : RationalPoint} (w : ComplexEtalePath x y) (z),
    ((primePowerRoots p n).tr w z).val = (z.val : ℂ) ^ (PadicInt.toZModPow n (character p w).val).val

class Theory : Prop where
  surjective_ofAutomorphism {x y : RationalPoint} : Function.Surjective (ofAutomorphism (x := x) (y := y))
  character_ofAutomorphism (p : ℕ) [Fact p.Prime] (x y : RationalPoint) (σ : ℂ ≃+* ℂ) :
    character p (ofAutomorphism (x := x) (y := y) σ) = cyclotomicCharacter ℂ p σ
  continuous_character (p : ℕ) [Fact p.Prime] (x y : RationalPoint) :
    Continuous (character p (x := x) (y := y))
  character_trans (p : ℕ) [Fact p.Prime] {x y z : RationalPoint} (w : ComplexEtalePath x y) (v : ComplexEtalePath y z) :
    character p (w.trans v) = character p v * character p w
  character_analyticPath [EtaleAnFacts] (p : ℕ) [Fact p.Prime]
      {T : Type} [TopologicalSpace T] (f : C(T, RationalPoint)) {a b} (γ : πpath a b) :
    character p (x := f a) (y := f b) (Arch.path f γ) = 1
  roots : RootTransport
  fixes_fourthRoots_iff {x : RationalPoint} (w : ComplexEtalePath x x) :
    (primePowerRoots 2 2).tr w = Equiv.refl _ ↔ ∃ z : ℤ_[2], (character 2 w).val = 1 + 4 * z

lemma fixes_fourthRoots_iff_of_rootTransport (h : RootTransport) {x : RationalPoint} (w : ComplexEtalePath x x) :
    (primePowerRoots 2 2).tr w = Equiv.refl _ ↔ ∃ z : ℤ_[2], (character 2 w).val = 1 + 4 * z := by
  let u := (character 2 w).val
  have : (∃ z, u = 1 + 4 * z) ↔ PadicInt.toZModPow 2 u = 1 := by
    rw [← map_one (PadicInt.toZModPow 2), ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,
      PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    norm_num
    exact exists_congr fun _ => sub_eq_iff_eq_add'.symm
  rw [this]
  have : Fact (1 < 2 ^ 2) := ⟨by decide⟩
  constructor
  · intro he
    obtain ⟨i, hp⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ (2 ^ 2)
    let z : (primePowerRoots 2 2).Roots (Arch.toGeomPt x) := ⟨i, by
      exact hp.pow_eq_one.trans (map_one _).symm⟩
    have pow := h 2 2 w z
    rw [he, Equiv.refl_apply] at pow
    apply ZMod.val_injective
    rw [ZMod.val_one]
    exact hp.pow_inj (ZMod.val_lt _) (by decide) (pow.symm.trans (pow_one i).symm)
  · intro hu
    refine Equiv.ext fun z => Subtype.ext ((h 2 2 w z).trans ?_)
    rw [hu, ZMod.val_one, pow_one]
    rfl

lemma rootTransport_of
    (surjective_ofAutomorphism : ∀ {x y : RationalPoint}, Function.Surjective (ofAutomorphism (x := x) (y := y)))
    (character_ofAutomorphism : ∀ (p : ℕ) [Fact p.Prime] (x y : RationalPoint) (σ : ℂ ≃+* ℂ),
      character p (ofAutomorphism (x := x) (y := y) σ) = cyclotomicCharacter ℂ p σ) :
    RootTransport := by
  intro p _ n x y w z
  obtain ⟨σ, rfl⟩ := surjective_ofAutomorphism w
  rw [character_ofAutomorphism, ofAutomorphism, EtEmbedding.path_root]
  exact cyclotomicCharacter.spec p σ z.val (z.property.trans (map_one _))

open PeriodRelations.Adelic.Relative PeriodRelations.Adelic.Relative.EtaleTransport
open Arith.Local Groups MumfordTate

private lemma cyclotomicCharacter_arithmetic_ofAutomorphism (p : ℕ) [Fact p.Prime] (x y : RationalPoint) (σ : ℂ ≃+* ℂ) :
    cycQ p (arithmetic (ofAutomorphism (x := x) (y := y) σ)) = cyclotomicCharacter ℂ p σ := by
  have h : Changes σ x y := Subsingleton.elim ..
  change cycQ p (arithmetic h.wire) = _
  rw [arithmetic_wire]
  exact cyclotomicCharacter_eq p (algebraMap qbar ℂ) _ _ (galCRes_coe σ)

private lemma surjective_ofAutomorphism {x y : RationalPoint} : Function.Surjective (ofAutomorphism (x := x) (y := y)) := by
  intro w
  obtain ⟨σ,h,e⟩ := exists_automorphism_of_etalePath x y x.toRingHom.injective y.toRingHom.injective w
  exact ⟨_,e⟩

private lemma character_eq_cyclotomicCharacter (p : ℕ) [Fact p.Prime] {x y : RationalPoint} (w : ComplexEtalePath x y) :
    character p w = cycQ p (arithmetic w) := by
  rw [character, ← cyclotomicCharacter_arithmetic_ofAutomorphism p x y, Classical.epsilon_spec (surjective_ofAutomorphism w)]

lemma character_ofAutomorphism (p : ℕ) [Fact p.Prime] (x y : RationalPoint) (σ : ℂ ≃+* ℂ) :
    character p (ofAutomorphism (x := x) (y := y) σ) = cyclotomicCharacter ℂ p σ := by
  exact (character_eq_cyclotomicCharacter p (ofAutomorphism (x := x) (y := y) σ)).trans
    (cyclotomicCharacter_arithmetic_ofAutomorphism p x y σ)

lemma roots : RootTransport := rootTransport_of surjective_ofAutomorphism character_ofAutomorphism

theorem Theory.holds : Theory where
  surjective_ofAutomorphism := TateCharacter.surjective_ofAutomorphism
  character_ofAutomorphism := TateCharacter.character_ofAutomorphism
  continuous_character p _ x y :=
    ((continuous_cycQ p).comp continuous_arithmetic).congr (fun w => (character_eq_cyclotomicCharacter p w).symm)
  character_trans p _ _ _ _ w v := by
    rw [character_eq_cyclotomicCharacter, character_eq_cyclotomicCharacter, character_eq_cyclotomicCharacter, arithmetic_trans, map_mul]
  character_analyticPath p _ _ _ f a b γ := by
    have e : Arch.path f γ = ofAutomorphism (x := f a) (y := f b) 1 := Arch.path_rat f γ
    rw [e, TateCharacter.character_ofAutomorphism p (f a) (f b) 1, map_one]
  roots := TateCharacter.roots
  fixes_fourthRoots_iff := fixes_fourthRoots_iff_of_rootTransport TateCharacter.roots

open _root_.AlgebraicGeometry CategoryTheory

variable (p : ℕ) [Fact p.Prime] {S : Scheme.{0}} (f : S ⟶ Sp ℚ) {x y z : S.pt ℂ}

def pullback (w : ComplexEtalePath x y) : ℤ_[p]ˣ :=
  character p (x := f.pt x) (y := f.pt y) ((EtSite.map f).sendPath w)

variable [Theory]

lemma continuous_pullback : Continuous (pullback p f (x := x) (y := y)) :=
  (Theory.continuous_character p (f.pt x) (f.pt y)).comp (EtSite.map f).continuous_sendPath

lemma pullback_trans (w : ComplexEtalePath x y) (v : ComplexEtalePath y z) :
    pullback p f (w.trans v) = pullback p f v * pullback p f w := by
  rw [pullback, Geom.sendPath_trans]
  exact Theory.character_trans p (x := f.pt x) (y := f.pt y) (z := f.pt z) _ _

lemma pullback_analyticPath [EtaleAnFacts] {T : Type} [TopologicalSpace T]
    (g : C(T, S.pt ℂ)) {a b} (γ : Curves.πpath a b) :
    pullback p f (Arch.path g γ) = 1 := by
  rw [pullback, Arch.sendPath_path]
  exact Theory.character_analyticPath p _ _

lemma pullback_embeddingPath (g : EtEmbedding (Arch.toGeomPt x) (Arch.toGeomPt y))
    (σ : ℂ ≃+* ℂ) (h : g.hom = σ.toRingHom) :
    pullback p f g.path = cyclotomicCharacter ℂ p σ := by
  rw [pullback, EtEmbedding.sendPath_path, ← Theory.character_ofAutomorphism p (f.pt x) (f.pt y), ofAutomorphism]
  congr 2
  exact EtEmbedding.ext h

end OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter
