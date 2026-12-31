module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.CenterBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Frill
public import OAI.NumberTheory.Langlands.AG.Spawn
public import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp
public import OAI.NumberTheory.Langlands.AG.Op.OverProj

/-!
# The line inside the nilradical

A criterion on a blowup-like square over polygon space. A cut
of the right degree is produced by the kernel calculation; it coincides
with the mosaic weft by its self-intersection. Excess intersection,
too, remains controlled, with no loss of support.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}
variable (c : S.Center)

/-- Tile incision. -/
abbrev incision := c.a.tileChain R.p R.k

variable [Grass.API]

abbrev ridge := c.a.frill R.p R.k

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

structure Comet where
  Y : Space R.k
  E : Space R.k
  f : Y ⟶ chain R.p R.k c.profile.word
  j : E ⟶ Y
  p : E ⟶ c.a.tile R.p R.k
  sq : IsPullback j p f c.incision
  d : QIdeal.Stamp Y
  carries : Carries j d.sec.zeroSet
  range : Set.range (ptMap j) = d.sec.zeroSet
  rise : RisingSquare j p f c.incision d.L.dual c.ridge c.a.dim

variable [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]

/-- Self-trace in the universal (pre-traffic) geometry. -/
def Seamless : Prop :=
  (c.a.weft R.p R.k).base (c.a.tileChain_self ..) = chern c.ridge c.a.dim

namespace Comet

variable {c} (G : c.Comet)

def surplus : A G.E :=
  A.excess G.p (-c1 (G.d.L.dual.pull G.j)) (chern c.ridge) c.a.dim

variable [TileOrientationLaws R.p R.k R.n R.E] [OpDetectAPI R.k]
  [CycleAPI R.k] [FlatAPI R.k] [EulerAPI R.k]
  [Mosaic.LoomFrillLaw R.p R.k R.n R.E]

theorem results :
    c.Seamless ∧
    (c.a.weft R.p R.k).base G.sq.flip =
      Op.capOut G.surplus G.j (eulerAt G.d.sec G.j) := by
  have : Mono G.j := G.sq.mono_fst_of_mono
  obtain ⟨I,hI,off,self⟩ := G.rise.spawn G.sq (c.a.tileChain_proper ..)
    (.of_horiz_isIso_mono ⟨rfl⟩) (c.a.tileChain_self ..)
    G.d.sec G.carries c.pos
  have := Mosaic.LoomFrillLaw.weft_recognize _ I hI self
  subst I
  exact ⟨self,off⟩


variable {X D : Space R.k} (g : X ⟶ G.Y)
    {a : D ⟶ c.a.tile R.p R.k} {i : D ⟶ X}

variable [ChernAPI R.k]

lemma peak (sq : IsPullback a i c.incision (g ≫ G.f)) :
    (c.a.weft R.p R.k).base sq =
      Op.capOut (A.excess a (A.pull i (c1 (G.d.L.pull g))) (chern c.ridge) c.a.dim)
        i (eulerAt (G.d.pull g).sec i) := by
  obtain ⟨b,pb,rfl⟩ := map_pb sq G.sq.flip rfl
  have xl : A.pull i (c1 (G.d.L.pull g)) = A.pull b (-c1 (G.d.L.dual.pull G.j)) := by
    rw [c1_pull,c1_pull,dual_charge,map_neg (A.pull G.j),neg_neg,← A.pull_comp,← A.pull_comp,pb.w]
  have e : A.pull b G.surplus =
      A.excess (b ≫ G.p) (A.pull i (c1 (G.d.L.pull g))) (chern c.ridge) c.a.dim := by
    simp only [xl,surplus,A.excess,map_sum,map_mul,map_pow,A.pull_comp]
  rw [← e]
  change _ = Op.capOut _ _ (eulerAt (G.d.sec.pull g) i)
  rw [← eulerAt_base G.d.L.dual.isLine G.d.sec G.carries le_rfl pb,
    ← Op.base_base _ G.sq.flip pb,G.results.2]
  exact Op.thenAs_base (e := Category.id_comp _) _ G.surplus G.carries.rep (.id _)
    pb (.id_vert b) (Category.id_comp _) pb

/-- On a well-lit trial, excess is a universal polynomial followed by Euler. -/
lemma trail (sq : IsPullback a i c.incision (g ≫ G.f)) (h : c.a.WellLit R.p R.k a)
    (x : c.profile.Leg → A X)
    (hx : A.pull i ∘ x = c.a.tint R.p R.k a) :
    (c.a.weft R.p R.k).base sq =
      Op.capIn (c.a.defect x (-c1 (G.d.L.pull g))) i
        (eulerAt (G.d.pull g).sec i) := by
  have hm := c.a.map_defect x (A.pull i).toRingHom (-c1 (G.d.L.pull g))
  change A.pull i _ = c.a.defect (A.pull i ∘ x) (A.pull i _) at hm
  rw [hx,map_neg] at hm
  rw [Op.capIn_eq_capOut ((c.a.tileChain_proper ..).rep.base sq),G.peak g sq,
    hm, Mosaic.defect,neg_neg,A.excess]
  simp_rw [← h _]

end Comet

namespace Seamless

variable {c} {X : Space R.k} (a : X ⟶ c.a.tile R.p R.k)

lemma fixed (hc : c.Seamless) (h : c.a.WellLit R.p R.k a) :
    A.pull a ((c.a.weft R.p R.k).base (c.a.tileChain_self ..)) =
      c.a.normal (c.a.tint R.p R.k a) 0 := by
  rw [hc, c.a.normal_zero]
  exact h _

end Seamless

namespace Comet

open Langlands

variable {c} (G : c.Comet)
    {X D : Space R.k} (g : X ⟶ G.Y)
    {a : D ⟶ c.a.tile R.p R.k} {i : D ⟶ X}

omit [ChainOrientation R.p R.k R.n R.E]
  [TileOrientation R.p R.k R.n R.E] in
lemma carries_base (sq : IsPullback a i c.incision (g ≫ G.f)) :
    Carries i (G.d.pull g).sec.zeroSet := by
  obtain ⟨_,pb,_⟩ := map_pb sq G.sq.flip rfl
  change Carries i (G.d.sec.pull g).zeroSet
  rw [G.d.sec.zeroSet_pull]
  exact G.carries.base pb

omit [ChainOrientation R.p R.k R.n R.E]
  [TileOrientation R.p R.k R.n R.E] in
lemma supp_base :
    (G.d.pull g).sec.zeroSet = ptMap (g ≫ G.f) ⁻¹' Set.range (ptMap c.incision) := by
  change (G.d.sec.pull g).zeroSet = _
  rw [G.d.sec.zeroSet_pull,← G.range,G.sq.range_ptMap,ptMap_comp']
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Comet
