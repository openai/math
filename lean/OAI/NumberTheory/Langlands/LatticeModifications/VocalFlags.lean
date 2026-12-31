module

public import OAI.NumberTheory.Langlands.LatticeModifications.FlagWeave
public import OAI.NumberTheory.Langlands.LatticeModifications.VocalLaws
public import OAI.NumberTheory.Langlands.OfCategoryIndependent
public import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
public import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# Weaving actual flags

Compare the weave on a neutral representation with vocal velocity
scores on the realized representation. In particular `pennant_pi`
allows us to weigh Gaussian score errors for a detector array by
summing independent leaf errors.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open EN Lab

variable {K : LabelKit} {G : Geo K}

private theorem beam_ext {X : Type*} [MetricSpace X] [Zero X] {x y : RayBeam X}
    (h : ∀ t, x.point t = y.point t) : x = y := by
  have hv : x.variance = y.variance := by
    rw [x.variance_eq, y.variance_eq, h]
  have hp := funext h
  cases x; cases y; cases hp; cases hv; rfl

private def beamWeaver (G : Geo K) : Weaver (fun A => RayBeam (State G A)) where
  unit := 0
  mul := RayBeam.tens
  act g x := x.push g
  act_refl _ := beam_ext fun _ => G.act_refl _
  act_trans _ _ _ := beam_ext fun _ => G.act_trans _ _ _
  act_prod _ _ _ _ := beam_ext fun _ => G.act_prod _ _ _ _
  act_assoc _ _ _ := beam_ext fun _ => G.act_assoc _ _ _
  act_swap _ _ := beam_ext fun _ => G.act_swap _ _
  act_unit _ := beam_ext fun _ => G.act_unit _

private theorem beam_pi {ι : Type*} [Fintype ι] {A : Lab K} {D : ι → Lab K} (p : Parts A D)
    (x : ∀ i, RayBeam (State G (D i))) :
    RayBeam.pi p x = (beamWeaver G).weave p x := by
  symm
  refine beam_ext (fun t => ?_)
  exact ((beamWeaver G).weave_map G.weaver (fun a => a.point t) rfl
    (fun _ _ => rfl) (fun _ _ => rfl) p x).trans (G.weaver_weave ..)

namespace Vocal

open CategoryTheory.Langlands

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C]
    [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    {N : Ac.{0}} [Tensor N]

public theorem ge_tensor (F : TFun N (FG C)) {X Y : N}
    (x : F.wireSys.Flag X) (y : F.wireSys.Flag Y) (t : ℝ) :
    (F.wireSys.tensor x y).ge t =
      (F.mul X Y).sub ((FG.tensorFlag (P := F X) (Q := F Y) x y).ge t) := by
  let S := F.wireSys
  have e (u : ℝ) : (F.wireSys.tensor x y).gt u =
      (F.mul X Y).sub ((FG.tensorFlag (P := F X) (Q := F Y) x y).gt u) := by
    rw [S.score_tensor, IndepPair.gt_tensor, FG.gt_tensorFlag]
    simp only [map_iSup]
    exact iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ => F.wireSys_rect _ _
  rw [Score.ge_eq_iInf_gt, Score.ge_eq_iInf_gt]
  simp only [map_iInf, e]

omit [Subsingleton (Eval C)] in
private theorem tensIso (R : KitRep K N) (f : TFun N (FB C)) (A B : Lab K) :
    (KitRep.fiber (R.seq f.core)).tensIso A B =
      ((f.seq (genT C)).mul (R.wire A) (R.wire B)).trans
        ((f.seq (genT C)).iso (R.tensIso A B)) := by
  let g := genT C
  apply IsoA.ext
  change (g.mul ..).hom ≫ₐ g.map ((f.mul ..).hom ≫ₐ f.map (R.tensIso A B).hom) =
    ((g.mul ..).hom ≫ₐ g.map (f.mul ..).hom) ≫ₐ g.map (f.map (R.tensIso A B).hom)
  rw [g.map_seq, Mor.seq_assoc]

variable [VelocityKit.{0}] {R : KitRep K N} {f : TFun N (FB C)} {A B : Lab K}

/-- Vocal velocity score, as a flag on the system induced on the source. -/
public abbrev pennant (V : Vocal (R.seq f.core) G) (x : RayBeam (State G A)) :
    (f.seq (genT C)).wireSys.Flag (R.wire A) :=
  V.score x.dir

namespace Good

variable [BT.AptAPI.{0}] {V : Vocal (R.seq f.core) G} (h : V.Good)

include h

public theorem pennant_push (x : RayBeam (State G A)) (g : Gate A B) :
    V.pennant (x.push g) = (R.flags (f.seq (genT C)).wireSys).act g (V.pennant x) := by
  ext t
  exact h.score_push x g t

public theorem pennant_tens (x : RayBeam (State G A)) (y : RayBeam (State G B)) :
    V.pennant (x.tens y) =
      (R.flags (f.seq (genT C)).wireSys).mul (V.pennant x) (V.pennant y) := by
  rw [R.flags_mul]
  ext t
  rw [WireSys.ge_trans, ge_tensor]
  unfold pennant
  rw [h.score_tens, tensIso R f, IsoA.trans_sub]
  rfl

public theorem pennant_scale (x : RayBeam (State G A)) (t : ℝ) :
    V.pennant (x.scale t) = (V.pennant x).scale |t| :=
  h.score_scale x t

public theorem pennant_zero :
    V.pennant (0 : RayBeam (State G A)) = 0 := by
  have h0 : (0 : RayBeam (State G A)).dir = 0 := by
    apply dist_eq_zero.mp
    rw [← sq_eq_zero_iff, RayBeam.speed]
    rfl
  unfold pennant
  rw [h0, h.score_zero]

public theorem pennant_pi {ι : Type*} [Fintype ι] {D : ι → Lab K}
    (p : Parts A D) (x : ∀ i, RayBeam (State G (D i))) :
    V.pennant (RayBeam.pi p x) =
      (R.flags (f.seq (genT C)).wireSys).weave p (fun i => V.pennant (x i)) := by
  rw [beam_pi p x]
  refine (beamWeaver G).weave_map _ (fun x => V.pennant x) ?_
    (fun _ _ => h.pennant_tens _ _) (fun _ _ => h.pennant_push _ _) p x
  rw [R.flags_unit]
  exact h.pennant_zero

end Good
end Vocal
end OAI.NumberTheory.Langlands.LatticeModifications
