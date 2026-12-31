module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Hull
public import OAI.NumberTheory.Langlands.GenerationAPI
public import OAI.NumberTheory.Langlands.Ac.Quiver.Presentation
public import OAI.NumberTheory.Langlands.QLinear.QLinear
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AFExact


/-!
# Wedge profile criterion

Version of `hull_transfer` using a fixed quiver of positive test matrices. A
finite convex combination can be tested in the same coefficient category,
once we have sums and positive rescalings.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

open Set Filter Topology

variable (Q : Ac.Quiver.{0}) {C : Ac.{0}} [Abel C] [Measured C]

/-- Conditions for testing convex combinations in one coefficient category.
`R Y a` says that the diagram `Y` gives reading `a`. -/
structure Pools (R : (Q.cat C) → ℝ → Prop) : Prop where
  zero : R 0 0
  join {X Y a b} : R X a → R Y b → R (bip X Y) (a + b)
  scale {X a w} : R X a → 0 < w →
    ∃ F : AF C C, F.Scales w ∧ R (Q.map F X) (w * a)

variable {Q} {R : (Q.cat C) → ℝ → Prop}

universe u

lemma Pools.blend {I : Type u} (P : Pools Q R) (Y : I → Q.cat C) (read : I → ℝ)
    (hr : ∀ i, R (Y i) (read i)) (B : Blend.{0} I) :
    ∃ Y', R Y' (B.eval read) ∧
      ∀ t, Q.ranks Y' t = B.eval (fun i => Q.ranks (Y i) t) := by
  classical
  unfold Blend.eval
  induction (Finset.univ : Finset B.ι) using Finset.induction with
  | empty => exact ⟨0, by simpa using P.zero, fun _ => by simp⟩
  | @insert i s ne ih =>
    obtain ⟨X,hx,h⟩ := ih
    obtain ⟨F,hF,hx'⟩ := P.scale (hr (B.pt i)) (B.pos i)
    rw [Finset.sum_insert ne]
    refine ⟨_, P.join hx' hx, fun t => ?_⟩
    rw [Finset.sum_insert ne, Q.ranks_bip, Q.ranks_scales _ hF, h]

lemma Pools.transfer {I : Type u} (P : Pools Q R) (Y : I → Q.cat C) (read : I → ℝ)
    (hr : ∀ i, R (Y i) (read i))
    {O : Q.Test → ℝ} (h : CanSelect (fun t i => Q.ranks (Y i) t) O)
    {r : ℝ}
    (compare : ∀ {J : Type} (U : Ultrafilter J), (∃ n : J → ℕ, Tendsto n U atTop) →
       ∀ (Z : J → Q.cat C) (f : J → ℝ), (∀ j, R (Z j) (f j)) →
       (∀ t, Tendsto (fun j => Q.ranks (Z j) t) U (𝓝 (O t))) → Tendsto f U (𝓝 r))
    {s : Set ℝ} (hs : IsClosed s) (hc : Convex ℝ s) (hall : ∀ i, read i ∈ s) :
    r ∈ s := by
  refine hull_transfer h ?_ hs hc hall
  intro J U hU B hB
  choose Z hZ hz using fun j => P.blend Y read hr (B j)
  refine compare U hU Z _ hZ fun t => ?_
  simp_rw [hz]
  exact hB t

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

namespace OAI.NumberTheory.Langlands

theorem AF.Scales.qLinear {C D : Ac}
    [Abel C] [Measured C] [Abel D] [Measured D] [QLinear D]
    {F : AF C D} {r : ℝ} (h : F.Scales r) (hr : 0 < r) : QLinear C where
  isIso_nsmul_aid X n hn := AF.Faithful.of_map_isIso (h.faithful hr) (by
    have eq : F.map (n • aid X) = n • F.map (aid X) := map_nsmul (F.mapHom _ _) _ _
    rw [eq, F.map_aid]; exact QLinear.isIso_nsmul_aid _ n hn)

namespace Ac.Quiver

variable [GenerationAPI] (Q : Quiver.{0})
  {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D]

theorem common {X : Q.cat C} {Y : Q.cat D} (h : Q.ranks X = Q.ranks Y) :
    ∃ (E : Ac.{0}) (_ : Abel E) (_ : Measured E)
      (Z : Q.cat E) (F : AF E C) (G : AF E D),
      F.Scales 1 ∧ G.Scales 1 ∧
      Nonempty (IsoA (Q.map F Z) X) ∧ Nonempty (IsoA (Q.map G Z) Y) := by
  obtain ⟨E,_,_,Z,F,hZ,hF,⟨i⟩⟩ := GenerationAPI.factor (Q.walk X)
  have ix : IsoA (Q.map F (Q.stroke Z)) X := Q.strokeIso i
  have je (t : Q.Test) : Q.ranks Y t = (len E).rk (Z.map t.a) := by
    rw [← h, ← Q.ranks_iso ix, Q.ranks_scales _ hF, one_mul]
    exact Q.ranks_eq (.refl _) t
  obtain ⟨G,hG,⟨j⟩⟩ := hZ.lift_one (Q.walk Y) fun _ _ a => je ⟨_,_,a⟩
  exact ⟨E, inferInstance, inferInstance, Q.stroke Z, F, G, hF, hG, ⟨ix⟩, ⟨Q.strokeIso j⟩⟩

end Ac.Quiver

end OAI.NumberTheory.Langlands
