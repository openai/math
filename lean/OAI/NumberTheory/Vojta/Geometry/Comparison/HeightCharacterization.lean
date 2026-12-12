module

public import OAI.NumberTheory.Vojta.Geometry.Comparison.WeilHeights
import OAI.NumberTheory.Transcendence.Geo.Point.ACRange
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
import OAI.NumberTheory.Vojta.Geometry.Birational.IsomorphismLocus
import OAI.NumberTheory.Vojta.Geometry.Birational.Existence
import OAI.NumberTheory.Vojta.Geometry.Height.LinearSystems
import OAI.NumberTheory.Vojta.Geometry.Height.HeightAndCounting
import OAI.NumberTheory.Vojta.Geometry.AlgebraicPoint.TruncatedBoundOfClosedPoints

/-! # Bridge on Weil heights: proof -/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry

namespace WeilProof

variable {K : Type} [Field K] [NumberField K]
variable {X Y : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp K} [IsProper π]
variable {L M : X.Line}
local notation "Funcs" p : arg => (AlgPoint p (AlgebraicClosure K) → ℝ)
variable {h k : AlgPoint π (AlgebraicClosure K) → ℝ}

lemma iff_near (hh : IsWeilHeight L h) (k : Funcs π) :
    IsWeilHeight L k ↔ Near k h := by
  obtain ⟨_, hf, _⟩ := hh.near
  rw [lift hf] at hh ⊢
  exact ⟨fun hk => hk.trans hh.symm, fun hk => hk.trans hh⟩

lemma pull [IsIntegral Y] (f : Y ⟶ X) [IsProper (f ≫ π)] (hh : IsWeilHeight L h) :
    IsWeilHeight (f.lineMap L) (fun y => h (AlgPoint.image f y)) := by
  obtain ⟨_, hf, C, hc⟩ := hh.near
  exact (lift (heightSpec.pull hf f)).mpr ⟨C, fun y => hc (AlgPoint.image f y)⟩

lemma tensor (hh : IsWeilHeight L h) (hk : IsWeilHeight M k) :
    IsWeilHeight (L * M) (fun x => h x + k x) := by
  obtain ⟨_, hf, C, hc⟩ := hh.near
  obtain ⟨_, hg, D, hd⟩ := hk.near
  refine (lift (heightSpec.mul hf hg)).mpr ⟨C + D, fun x => ?_⟩
  dsimp only
  rw [add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add (hc x) (hd x))

lemma iso (hh : IsWeilHeight L h) (e : L.Isomorphic M) : IsWeilHeight M h := by
  obtain ⟨_, hf, hb⟩ := hh.near
  exact (lift (heightSpec.iso hf e)).mpr hb

lemma generated (π : X ⟶ Sp K) [IsProper π]
    {ι : Type} [Finite ι] (a : ι → X.Raw) (ha : M.Generates a) :
    IsWeilHeight M (proHeight a : Funcs π) := by
  obtain ⟨_, hf⟩ := heightSpec.exists_height π M
  obtain ⟨C, hc⟩ := hf.projective heightSpec.toCenterSpec π ha
  refine (lift hf).mpr (Near.symm ⟨C, fun x => ?_⟩)
  dsimp only [proHeight]
  rw [← x.support_desc, ← projectiveHeight_eq (Set.finite_range _)]
  exact hc x.desc

end WeilProof

open WeilProof

public theorem weilTheorem : WeilTheorem := by
  intro K _ _ X _ π _
  refine { exists_height := exists_height π
           iff := iff_near
           pull := fun f _ _ _ => WeilProof.pull f
           tensor := tensor
           iso := iso
           generated := generated π
           criterion := ?_
           presentation := ?_ }
  · intro L h Y _ f _ _ M N e ι κ _ _ a b ha hb
    obtain ⟨k, hk⟩ := exists_height π L
    have ht := tensor (iso (WeilProof.pull f hk) e) (generated _ b hb)
    rw [div_mul_cancel] at ht
    have cmp : Near (fun y => k (AlgPoint.image f y))
        (fun y => proHeight a y - proHeight b y) := by
      obtain ⟨C, hc⟩ := (iff_near (generated _ a ha) _).mp ht
      refine ⟨C, fun y => ?_⟩
      dsimp only
      rw [sub_sub_eq_add_sub]
      exact hc y
    change _ ↔ Near (fun y => h (AlgPoint.image f y)) _
    rw [iff_near hk]
    constructor
    · rintro ⟨D, hd⟩
      exact Near.trans ⟨D, fun y => hd _⟩ cmp
    · intro hn
      obtain ⟨D, hd⟩ := hn.trans cmp.symm
      refine ⟨D, fun x => ?_⟩
      have := IsProper.of_comp f π
      obtain ⟨y, hy⟩ := f.ac_surjective x.val
      have comm : y.hom ≫ f ≫ π = Sp.map (algebraMap K _) := by
        rw [← Category.assoc, show y.hom ≫ f = x.val.hom from congrArg Scheme.pt.hom hy]
        exact x.prop
      rw [← show AlgPoint.image f ⟨y, comm⟩ = x from Subtype.ext hy]
      exact hd _
  · intro L
    obtain ⟨Y, f, _, _, hf⟩ := chow π
    have := IsProjective.isProper (f ≫ π)
    have := IsProper.of_comp f π
    obtain ⟨N, hN⟩ := IsProjective.exists_isAmple (f ≫ π)
    have := hN.compactSpace
    obtain ⟨n, g, g'⟩ := ((hN.eventually_globallyGenerated_mul
      (f.lineMap L)).and hN.eventually_globallyGenerated).exists
    refine ⟨Y, inferInstance, f, inferInstance, hf.surjective,
      _, _, ?_, g.exists_generates, g'.exists_generates⟩
    rw [mul_div_cancel_left]

end OAI.NumberTheory.Vojta.Geometry
