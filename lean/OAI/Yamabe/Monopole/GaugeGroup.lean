module
public import OAI.Yamabe.Monopole.GaugeQuotients
public import OAI.Yamabe.Monopole.QuotientCharts
public import OAI.Yamabe.Monopole.GaugeSmooth

namespace OAI

public section
noncomputable section
namespace Yamabe.Monopole
open Yamabe.Manifolds Function FiniteQuotient

namespace GaugeGroup

instance : Space GaugeGroup := space proj0_cover.isLocalHomeomorph
instance : Unparameterized GaugeGroup := plain _
theorem proj0_smoothCover : SmoothCover proj0 := smoothCover _ proj0_surjective
instance : SmoothGroup GaugeGroup := proj0_smoothCover.smoothGroup

@[expose] def proj : CoveringGaugeGroup →G GaugeGroup := ⟨proj0, proj0_smoothCover.smooth⟩

theorem proj_eq_one (x : CoveringGaugeGroup) : proj x = 1 ↔ x = 1 ∨ x = k1 ∨ x = k2 ∨ x = k1*k2 :=
  proj0_eq_one x

theorem proj_surjective : Surjective proj := proj0_surjective
theorem proj_cover : IsCoveringMap proj := proj0_cover
theorem proj_smoothCover : SmoothCover proj := proj0_smoothCover
theorem metric_proj : IsMetricQuotient proj := metric_proj0

@[elab_as_elim]
theorem ind {motive : GaugeGroup → Prop} (y : GaugeGroup) (proj : ∀ x, motive (proj x)) :
    motive y := ind0 y proj

section
variable {T : Type*} [Group T] [TopologicalSpace T] [Space T] (f : CoveringGaugeGroup →G T)
  (h : f k1 = 1) (h' : f k2 = 1)

def lift : GaugeGroup →G T :=
  ⟨lift0 f.toMonoidHom h h', proj0_smoothCover.descend <| by simpa using f.smooth⟩

@[simp] theorem lift_proj (x : CoveringGaugeGroup) : lift f h h' (proj x) = f x :=
  lift0_proj0 f.toMonoidHom h h' x
end

@[simp] theorem proj_k1 : proj k1 = 1 := proj0_k1
@[simp] theorem proj_k2 : proj k2 = 1 := proj0_k2
@[simp] theorem proj_zLift : proj zLift = z := proj0_zLift

def circle : Circle →G GaugeGroup := proj.comp CoveringGaugeGroup.circleG
def node (i : Fin 3) : Sp1 →G GaugeGroup := proj.comp (CoveringGaugeGroup.inclG i)

@[simp] theorem proj_circle (a : Circle) : proj (CoveringGaugeGroup.circle a) = circle a := by rfl
@[simp] theorem proj_incl (i : Fin 3) (a : Sp1) : proj (CoveringGaugeGroup.incl i a) = node i a := by rfl

theorem commute_circle (x : GaugeGroup) (a : Circle) : Commute x (circle a) := by
  induction x using ind with | proj x => exact (CoveringGaugeGroup.commute_circle x a).map proj

theorem circle_injective : Injective circle := by
  rw [injective_iff_map_eq_one]
  intro c hc
  rcases (proj_eq_one (CoveringGaugeGroup.circle c)).mp hc with h|h|h|h
  · simpa using congrArg CoveringGaugeGroup.last h
  · exact (minus.symm (by simpa [k1] using congrArg (CoveringGaugeGroup.pr 0) h)).elim
  · simpa [k2] using congrArg CoveringGaugeGroup.last h
  · exact (minus.symm (by simpa [k1,k2] using congrArg (CoveringGaugeGroup.pr 0) h)).elim

theorem circle_ne_z (a : Circle) : circle a ≠ z := by
  intro ha
  have h : proj (CoveringGaugeGroup.circle a * zLift) = 1 := by simp [ha]
  let e (i : Fin 3) (u : CoveringGaugeGroup) (hu : CoveringGaugeGroup.circle a * zLift = u) := congrArg (CoveringGaugeGroup.pr i) hu
  apply minus
  rcases (proj_eq_one _).mp h with h|h|h|h
  · simpa [zLift] using e 0 _ h
  · simpa [zLift, k1] using e 1 _ h
  · simpa [zLift, k2] using e 0 _ h
  · simpa [zLift, k1, k2] using e 2 _ h

theorem node_injective (i : Fin 3) : Injective (node i) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have d : (-1 : Circle) ≠ 1 := fun h => by
    have := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at this
  rcases (proj_eq_one (CoveringGaugeGroup.incl i g)).mp hg with h|h|h|h
  · simpa using congrArg (CoveringGaugeGroup.pr i) h
  · exact (d (by simpa [k1] using congrArg CoveringGaugeGroup.last h.symm)).elim
  · exfalso
    apply minus
    by_cases hi : 1 = i
    · subst i; simpa [k2] using congrArg (CoveringGaugeGroup.pr 2) h.symm
    simpa [hi,k2] using congrArg (CoveringGaugeGroup.pr 1) h.symm
  · exact (d (by simpa [k1,k2] using congrArg CoveringGaugeGroup.last h.symm)).elim

@[expose] def triFlip : GaugeGroup := z * circle (-1)

theorem commute_triFlip (x : GaugeGroup) : Commute x triFlip :=
  (commute_z _).mul_right (commute_circle ..)

@[simp] theorem triFlip_ne_one : triFlip ≠ 1 :=
  fun h => circle_ne_z _ (by simpa using (mul_eq_one_iff_inv_eq.mp h).symm)

@[simp] theorem triFlip_mul_triFlip : triFlip * triFlip = 1 := by
  rw [triFlip, mul_assoc, ← mul_assoc (circle _), ← (commute_circle z _).eq,
    mul_assoc z, ← mul_assoc, z_mul_z, ← map_mul]
  simp

@[simp] theorem inv_triFlip : triFlip⁻¹ = triFlip :=
  mul_eq_one_iff_inv_eq.mp triFlip_mul_triFlip

theorem node_neg_one (i : Fin 3) :
    node i (-1) = if i = 0 then z else triFlip := by
  have a : CoveringGaugeGroup.incl 0 (-1) = zLift * k2 := by
    apply CoveringGaugeGroup.ext
    · intro i; by_cases h : i = 0 <;> simp [zLift,k2,h]
    · simp [zLift,k2]
  have b : CoveringGaugeGroup.incl 1 (-1) = zLift * CoveringGaugeGroup.circle (-1) * k1 := by
    apply CoveringGaugeGroup.ext
    · intro i; by_cases h : i = 1 <;> simp [zLift,k1,h]
    · simp [zLift,k1]
  have c : CoveringGaugeGroup.incl 2 (-1) = CoveringGaugeGroup.incl 1 (-1) * k2 := by
    apply CoveringGaugeGroup.ext
    · intro i; fin_cases i <;> simp [k2]
    · simp [k2]
  rw [← proj_incl]
  fin_cases i <;> simp [c,b,a,triFlip]

def dSq : GaugeGroup →G Circle :=
  let f : CoveringGaugeGroup →G Circle := ⟨(powMonoidHom 2).comp CoveringGaugeGroup.last,
    CoveringGaugeGroup.lastG.smooth.gpow 2⟩
  lift f (by change (-1 : Circle)^2 = 1; simp) (by change (1 : Circle)^2 = 1; simp)

@[simp] theorem dSq_proj (x : CoveringGaugeGroup) : dSq (proj x) = CoveringGaugeGroup.last x ^ 2 := by
  simp [dSq]; rfl
@[simp] theorem dSq_circle (x : Circle) : dSq (circle x) = x ^ 2 := dSq_proj (CoveringGaugeGroup.circle x)
@[simp] theorem dSq_node (i : Fin 3) (x : Sp1) : dSq (node i x) = 1 := by
  rw [← proj_incl, dSq_proj, CoveringGaugeGroup.last_incl, one_pow]
@[simp] theorem dSq_z : dSq z = 1 := by
  rw [← proj_zLift, dSq_proj]; simp [zLift]

end GaugeGroup

namespace AdjointGaugeGroup

instance : Space AdjointGaugeGroup := space proj0_cover.isLocalHomeomorph
instance : Unparameterized AdjointGaugeGroup := plain _
theorem proj0_smoothCover : SmoothCover proj0 := smoothCover _ proj0_surjective
instance : SmoothGroup AdjointGaugeGroup := proj0_smoothCover.smoothGroup

@[expose] def proj : GaugeGroup →G AdjointGaugeGroup := ⟨proj0, proj0_smoothCover.smooth⟩

theorem proj_eq_one (x : GaugeGroup) : proj x = 1 ↔ x = 1 ∨ x = GaugeGroup.z :=
  proj0_eq_one x

theorem proj_surjective : Surjective proj := proj0_surjective
theorem proj_cover : IsCoveringMap proj := proj0_cover
theorem proj_smoothCover : SmoothCover proj := proj0_smoothCover
theorem metric_proj : IsMetricQuotient proj := metric_proj0

@[elab_as_elim]
theorem ind {motive : AdjointGaugeGroup → Prop} (y : AdjointGaugeGroup)
    (proj : ∀ x, motive (proj x)) :
    motive y := ind0 y proj

section
variable {T : Type*} [Group T] [TopologicalSpace T] [Space T] (f : GaugeGroup →G T)
  (h : f GaugeGroup.z = 1)

def lift : AdjointGaugeGroup →G T :=
  ⟨lift0 f.toMonoidHom h, proj0_smoothCover.descend <| by simpa using f.smooth⟩

@[simp] theorem lift_proj (x : GaugeGroup) : lift f h (proj x) = f x :=
  lift0_proj0 f.toMonoidHom h x
end

@[simp] theorem proj_z : proj GaugeGroup.z = 1 := (proj_eq_one _).mpr (.inr rfl)

def circle : Circle →G AdjointGaugeGroup := proj.comp GaugeGroup.circle
def node (i : Fin 3) : Sp1 →G AdjointGaugeGroup := proj.comp (GaugeGroup.node i)

@[simp] theorem proj_circle (a : Circle) : proj (GaugeGroup.circle a) = circle a := by rfl
@[simp] theorem proj_node (i : Fin 3) (a : Sp1) : proj (GaugeGroup.node i a) = node i a := by rfl

theorem commute_circle (x : AdjointGaugeGroup) (a : Circle) : Commute x (circle a) := by
  induction x using ind with | proj x => exact (GaugeGroup.commute_circle x a).map proj

theorem circle_injective : Injective circle := by
  rw [injective_iff_map_eq_one]
  intro a ha
  rcases (proj_eq_one (GaugeGroup.circle a)).mp ha with h|h
  · exact GaugeGroup.circle_injective (h.trans (map_one _).symm)
  · exact (GaugeGroup.circle_ne_z _ h).elim

def dSq : AdjointGaugeGroup →G Circle := lift GaugeGroup.dSq GaugeGroup.dSq_z

@[simp] theorem dSq_proj (x : GaugeGroup) : dSq (proj x) = GaugeGroup.dSq x := lift_proj _ _ _
@[simp] theorem dSq_circle (x : Circle) : dSq (circle x) = x ^ 2 := by
  rw [← proj_circle, dSq_proj, GaugeGroup.dSq_circle]
@[simp] theorem dSq_node (i : Fin 3) (x : Sp1) : dSq (node i x) = 1 := by
  rw [← proj_node, dSq_proj, GaugeGroup.dSq_node]

def conj : AdjointGaugeGroup →* MulAut GaugeGroup :=
  lift0 MulAut.conj (by
    ext x
    change GaugeGroup.z * x * GaugeGroup.z⁻¹ = x
    rw [← (GaugeGroup.commute_z x).eq, mul_inv_cancel_right])

@[simp] theorem conj_proj (x y : GaugeGroup) : conj (proj x) y = x * y * x⁻¹ := by
  change lift0 MulAut.conj _ (proj0 x) y = _
  rw [lift0_proj0]
  rfl

theorem smooth_conj : Smooth ⊤ (fun p : AdjointGaugeGroup × GaugeGroup => conj p.1 p.2) :=
  (proj_smoothCover.prodMap (.refl GaugeGroup)).descend (by
    simp only [conj_proj]
    exact ((smooth_fst.gmul smooth_snd).gmul smooth_fst.ginv))

theorem proj_conj (x : AdjointGaugeGroup) (y : GaugeGroup) : proj (conj x y) = x * proj y * x⁻¹ := by
  induction x using ind with | proj x => simp

end AdjointGaugeGroup

instance : PathConnectedSpace GaugeGroup :=
  GaugeGroup.proj0_surjective.pathConnectedSpace GaugeGroup.proj0_cover.continuous

instance : PathConnectedSpace AdjointGaugeGroup :=
  AdjointGaugeGroup.proj0_surjective.pathConnectedSpace AdjointGaugeGroup.proj0_cover.continuous

instance : PathConnectedSpace SpinGaugeGroup :=
  SpinGaugeGroup.proj0_surjective.pathConnectedSpace SpinGaugeGroup.proj0_cover.continuous

end Yamabe.Monopole

end

end

end OAI
