module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.ParallelBase
public import OAI.NumberTheory.Langlands.EN.UltraAPI
public import OAI.NumberTheory.Langlands.SGBasic

/-!
# Proof: replication then lift and resize
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Transport
open EN Filter ProbabilityTheory

/-- Facts about rescaling with origin as center. -/
class ResizeFacts : Prop where
  centered {C : Ac.{0}} [Tensor C] [Rows C] {S T : LMS C} {k}
    (f : LMS.Resize (S := S) 0 k T) {A} (x : S A)
    (hx : S.Centered x) : T.Centered (f x)
  gaussian {C : Ac.{0}} [Tensor C] [Rows C] {S T : LMS C} {k}
    (f : LMS.Resize (S := S) 0 k T) {A} (x : S A)
    (hx : displacement 0 x = gaussianReal 0 (dist x 0 ^ 2).toNNReal) :
    displacement 0 (f x) = gaussianReal 0 (dist (f x) 0 ^ 2).toNNReal

variable {C : Ac.{0}} [Tensor C] [Rows C] {k ρ : PosReal} {Gs : ℕ → Geo finiteKit}

/-- At one location of a thick world. -/
structure Site (k ρ : PosReal) {H : Geo Thick.kit}
    (m : GeoUL Thick.family.lens thickDiv Gs H) where
  G : Geo finiteKit
  ul : GeoUL Thick.U.fixedLens (passiveDiv k ρ) Gs G
  rep : Repeat k ρ G H
  rate (A) : G.rate A = ρ.val * logCard A
  images {A} {xs : ∀ j, State (Gs j) A} {x} :
    ul.Rep xs x → m.Rep (fun j => repeatState j (xs j)) (rep.app x)

namespace Site

variable {H : Geo Thick.kit} {m : GeoUL Thick.family.lens thickDiv Gs H}

theorem exists_site [UltraResults] (k ρ : PosReal)
    (m : GeoUL Thick.family.lens thickDiv Gs H) (rate : ∀ j A, (Gs j).rate A = logCard A) :
    Nonempty (Site k ρ m) := by
  have rate' (j A) : (Gs j).rate A / (passiveDiv k ρ).R j = ρ.val * logCard A := by
    rw [rate]
    simp only [passiveDiv, div_inv_eq_mul, mul_comm]
  obtain ⟨G, ⟨ul⟩⟩ := UltraResults.geo Thick.U.fixedLens (passiveDiv k ρ) Gs
    (fun A => ⟨_, Eventually.of_forall (fun j => (rate' j A).le)⟩)
  obtain ⟨rep, images⟩ := exists_repeat ul m
  refine ⟨⟨G, ul, rep, fun A => ?_, fun h => images _ _ _ h⟩⟩
  exact tendsto_nhds_unique (ul.rate A) (tendsto_const_nhds.congr fun j => (rate' j A).symm)

variable (d : Site k ρ m)
  {S T : LMS C} {F} (L : LiftGeo H S F) (f : LMS.Resize (S := S) 0 k.val T)
  {A : Lab finiteKit}

def map (x : State d.G A) : T (F.row (spool A)) :=
  f (L.map (d.rep.app x))

private lemma residual_map (x y : State d.G A) :
    residual (d.map L f) x y = k.val * residual L.map (d.rep.app x) (d.rep.app y) := by
  rw [residual, map, map, f.dist_eq, ← d.rep.dist x y, mul_pow, mul_pow, ← mul_sub,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq k.2.le]
  rfl

lemma tight_map_iff (x : State d.G A) :
    dist (d.map L f x) 0 = dist x 0 ↔ L.Tight (d.rep.app x) := by
  rw [map, f.dist_zero, ← d.rep.dist x 0, d.rep.zero, mul_right_inj' k.2.ne']
  rfl

variable [ResizeFacts]

lemma gaussian_map (x : State d.G A)
    (tight : L.Tight (d.rep.app x))
    (gauss : displacement 0 (L.map (d.rep.app x)) =
      gaussianReal 0 (dist (d.rep.app x) 0 ^ 2).toNNReal) :
    displacement 0 (d.map L f x) = gaussianReal 0 (dist x 0 ^ 2).toNNReal := by
  rw [← (d.tight_map_iff L f x).mpr tight]
  refine ResizeFacts.gaussian f _ ?_
  rw [gauss, tight]

def lift : LiftGeo d.G T (spool.sg.seq F) where
  map := d.map L f
  centered _ := ResizeFacts.centered f _ (L.centered _)
  dim _ := L.dim _
  map_zero A := by
    rw [map, d.rep.zero, L.map_zero]
    exact f.map_center _
  map_push e x := by
    rw [map, d.rep.push, L.map_push, f.map_act]
    rfl
  map_tens x y := by
    rw [map, d.rep.tens, L.map_push, L.map_tens, ← S.act_trans, f.map_act, f.map_mul]
    rfl
  hasResidual A := by
    constructor
    · intro x y
      change dist (f _) (f _) ≤ _
      rw [f.dist_eq, ← d.rep.dist x y]
      exact mul_le_mul_of_nonneg_left ((L.hasResidual _).dist_le ..) k.2.le
    · intro x y z
      rw [residual_map, residual_map, residual_map, ← mul_add]
      exact mul_le_mul_of_nonneg_left ((L.hasResidual _).triangle ..) k.2.le
  dist_anchor A t := (d.tight_map_iff L f _).mpr (by rw [d.rep.anchor]; exact L.dist_anchor ..)
  gaussian_anchor A t := d.gaussian_map L f _ (by rw [d.rep.anchor]; exact L.dist_anchor ..)
    (by rw [d.rep.anchor]; exact L.gaussian_anchor ..)

end Site

variable [UltraResults] [ResizeFacts]
  {V : Type} {n : V → ℝ} {W : World Thick.kit V} [WorldLaw W]
  [∀ j, IsCone (Gs j)] {m : GeoUL Thick.family.lens thickDiv Gs W.gen}
  {S T : LMS.Stage C n} {F} (L : Lift W S F)
  (f : LMS.Resize (S := S.G) 0 k.val T.G)
  (hd : ∀ {A} (x : S.G A), S.ht.d x = 0 → T.ht.d (f x) = 0)

include hd in
def Site.recorder (d : Site k ρ m) : Recorder T ρ.val where
  reg := spool.sg.seq F
  gen := d.G
  cone := d.ul.cone
  rate_nonneg := ρ.2.le
  rate := d.rate
  lift := d.lift L.gen f
  isometric x y := by
    change dist (f (L.gen.map _)) (f (L.gen.map _)) = _
    rw [f.dist_eq]
    exact (congrArg _ (L.gen_isometric _ _)).trans (d.rep.dist x y)
  gaussian x := d.gaussian_map L.gen f x (by
      simpa only [L.gen.map_zero] using! L.gen_isometric (d.rep.app x) 0) (L.gaussian _)
  degree_anchor A t := hd _ <| by
    rw [d.rep.anchor]
    suffices ∀ B s, S.ht.h (L.gen.map (anchor W.gen B s)) = 0 by
      simpa only [LMS.Height.h, neg_neg, neg_zero] using
        congrArg Neg.neg (this (spool A) (t * √ρ / k))
    intro B s
    rw [Lift.gen, L.height, anchor, WorldLaw.height_warm, WorldLaw.height_zero]

theorem base : ParallelBase where
  recorder := by
    intro _ _ _ _ _ _ _ _ _ _ L _ _ m rate _ f hd _ hρ
    obtain ⟨d⟩ := Site.exists_site ⟨_, f.pos⟩ ⟨_, hρ⟩ m rate
    exact ⟨d.recorder L f hd⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Transport
