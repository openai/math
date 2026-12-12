module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Generator
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.KummerComparison
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Compactification
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Detecting the Kummer symbol over ℂ

We verify that the Kummer class gives a symbol as needed for the
projective line argument. The nonvanishing over ℂ uses the positive
loop computation and Betti H¹ of the affine line. It does **not** use
a comparison isomorphism, just existence of a map preserving jumps.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProjectiveLine

namespace OAI.NumberTheory.Transcendence

attribute [local irreducible] CxSh.Arrow.rg

namespace EtBettiOne

variable {R : Type} [CommRing R] {s : (Sp R).pt ℂ} {n : ℕ} (B : EtBettiOne s n)

private lemma pull_A1 (f : Gm R ⟶ A1 R) (x) :
    B.comp (Gm R) ((Et.pull _ f.hom).H 1 x) = 0 := by
  rw [B.natural]
  have : ContractibleSpace ((A1 R).pt s) :=
    (A1.anHomeomorph s).contractibleSpace_iff.mpr inferInstance
  rw [(Betti.cohom_subsingleton_contractible one_ne_zero).elim (B.comp _ x) 0, map_zero]

private lemma lift_open {X Y : Scheme.{0}} (f : X ⟶ Y) (U : Y.Opens)
    (h : Set.range f ⊆ U) : ∃ g, g ≫ U.ι = f :=
  ⟨_, IsOpenImmersion.lift_fac _ _ (by rwa [Scheme.Opens.range_ι])⟩

private lemma pull_chart (i : Fin 2) (f : (Gm R).X ⟶ (chart (Sp R) i).toScheme)
    (hf : f ≫ (chart (Sp R) i).ι = Gm.j R) (x) :
    B.comp (Gm R) ((Et.pull _ f).H 1 x) = 0 := by
  have h : Set.range (Gm.j R) ⊆ Set.range (ofPoly R i) := by
    rw [range_ofPoly]
    exact Set.range_subset_iff.mpr (Gm.lands_j R i).mem
  obtain ⟨g, hg⟩ : ∃ g, g ≫ ofPoly R i = Gm.j R :=
    ⟨_, IsOpenImmersion.lift_fac _ _ h⟩
  have e : g ≫ (A1 R).π = (Gm R).π := by
    rw [A1.π_eq, ← ofPoly_π R i, ← Category.assoc, hg, Gm.j_π]
  obtain ⟨k, hk⟩ := lift_open (ofPoly R i) (chart (Sp R) i) (range_ofPoly R i).subset
  have ef : f = g ≫ k := by
    rw [← cancel_mono (chart (Sp R) i).ι, hf, Category.assoc, hk, hg]
  rw [ef, Et.pull_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply]
  exact B.pull_A1 ⟨g, e⟩ _

private lemma kummer_ne (z : KummerRoot n R) (hn : 1 < n) :
    B.comp (Gm R) ((z.sp.pull (Gm R).π).kummer (Gm.coord R)) ≠ 0 := by
  intro h
  have hr := Complex.isPrimitiveRoot_exp n z.pos.ne'
  obtain ⟨a, ha⟩ := (z.map s.toRingHom).exists_exp_val _ hr.pow_eq_one
  rw [KummerRoot.exp_map_val] at ha
  have v := B.kummer_value z a ha
  rw [h, map_zero] at v
  rw [← v, KummerRoot.exp_zero, Units.val_one, map_one] at ha
  exact hr.ne_one hn ha.symm

include B in
private lemma detects (z : KummerRoot n R) (hn : 1 < n) (a b) :
    (Et.pull (ZMod n) (cover (Sp R)).left).H 1 a -
      (Et.pull (ZMod n) (cover (Sp R)).right).H 1 b ≠
    (z.sp.pull ((cover (Sp R)).W.ι ≫ π _)).kummer (overlap (Sp R)) := by
  intro h
  obtain ⟨f, hf⟩ := lift_open (Gm.j R) (cover (Sp R)).W (Gm.range_j R).subset
  have hu : f.unitMap (overlap (Sp R)) = Gm.coord R := by
    apply Units.ext
    rw [Scheme.Hom.val_unitMap, overlap_val, ← coord_comp,
      coord_congr hf _ (Gm.lands_j R 0), Gm.coord_j]
  replace h := congrArg ((Et.pull _ f).H 1) h
  rw [KummerRoot.pull_kummer, hu, ← KummerRoot.pull_comp,
    ← Category.assoc, hf, Gm.j_π, map_sub] at h
  apply B.kummer_ne z hn
  rw [← h, map_sub, sub_eq_zero]
  suffices e :
      B.comp (Gm R) ((Et.pull _ (f ≫ (cover (Sp R)).left)).H 1 a) =
      B.comp (Gm R) ((Et.pull _ (f ≫ (cover (Sp R)).right)).H 1 b) by
    simpa only [Et.pull_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply] using e
  refine (B.pull_chart 0 (f ≫ (cover (Sp R)).left) ?_ a).trans
    (B.pull_chart 1 (f ≫ (cover (Sp R)).right) ?_ b).symm
  · erw [Category.assoc]
    exact (congrArg (f ≫ ·) (cover (Sp R)).left_ι).trans hf
  · erw [Category.assoc]
    exact (congrArg (f ≫ ·) (cover (Sp R)).right_ι).trans hf

end EtBettiOne

public theorem EtHasLineSymbol.assemblyStep [EtBettiOneExists] : EtHasLineSymbol where
  nonempty n h := by
    obtain ⟨B⟩ := EtBettiOneExists.nonempty (R := ℂ) ⟨𝟙 _⟩ n
    exact ⟨⟨KummerRoot.kummer, KummerRoot.pull_kummer, KummerRoot.kummer_mul,
      fun z => B.detects z h⟩⟩

end OAI.NumberTheory.Transcendence
