module

public import OAI.NumberTheory.Langlands.Rack.MarkGeo
public import OAI.NumberTheory.Langlands.Rack.RayLift
public import OAI.NumberTheory.Langlands.Rack.NatTransfer
public import OAI.NumberTheory.Langlands.Rack.TransferAPI
import OAI.NumberTheory.Langlands.Rack.Panel
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Marked geometry by panel tests

In a chosen maximal panel, membership can be tested by transfer of all
products with spectators (panel tests). This transports all the
segment and ray geometry from transfer laws, since tensoring with a
fixed spectator is an isometry.
-/

namespace OAI.NumberTheory.Langlands.Rack
universe u v

namespace MarkGeoProof

variable {C : Ac.{u}} [Tensor C] [Rows C] {Ω : Type v}
  {J : JensenTest Ω} {S : LMS C}
  (P : Panel J S) {A B : Row C} {x y z : Ω → S A}

lemma carries (hx : x ∈ P.m A)
    {w : Ω → S B} (hw : P.Test Set.univ w) :
    P.T.map _ (fun s ↦ S.mul (x s) (w s)) = S.mul (x J.center) (w J.center) :=
  ((P.face_of_mem hx).check hw).eq

variable [TransferAPI.{u, v}]

lemma approx (h : ∀ ε > 0, ∃ y ∈ P.m A, ∀ s, dist (x s) (y s) ≤ ε) :
    x ∈ P.m A := by
  have b : HasBound x := by
    obtain ⟨y, hy, d⟩ := h 1 one_pos
    exact (P.bounded hy).of_dist (HasBound.of_le (fun _ ↦ dist_nonneg) d)
  apply P.mem b
  intro B w hw
  apply dist_le_zero.mp
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨y, hy, d⟩ := h (ε / 2) (half_pos he)
  have l := (P.T.map _).law.dist_le (b.lmsMul hw.bounded) ((P.bounded hy).lmsMul hw.bounded)
    (J.const_mem (ε / 2)) (fun s ↦ (S.dist_mul_left ..).trans_le (d s))
  rw [carries P hy hw] at l
  apply (dist_triangle _ (S.mul (y J.center) (w J.center)) _).trans
  nth_rw 1 [zero_add, ← add_halves ε]
  refine add_le_add l ?_
  rw [S.dist_mul_left, dist_comm]
  exact d _

lemma patch (hx : x ∈ P.m A) (by' : HasBound y)
    (hc : x J.center = y J.center) (he : ∀ᶠ s in J.source.ae, x s = y s) :
    y ∈ P.m A := by
  apply P.mem by'
  intro B w hw
  rw [← hc, ← carries P hx hw]
  apply dist_le_zero.mp
  apply le_of_sq_le_sq _ le_rfl
  have b₁ := by'.lmsMul hw.bounded
  have b₂ := (P.bounded hx).lmsMul hw.bounded
  refine ((P.T.map _).law.dist_sq_le b₁ b₂).trans
    (J.source.le_const_ae ((b₁.dist b₂).pow 2) (he.mono fun s h ↦ ?_))
  rw [h, dist_self]

lemma segment (hx : x ∈ P.m A) (hy : y ∈ P.m A)
    (h : ∀ s, dist (x s) (z s) + dist (z s) (y s) = dist (x s) (y s))
    (hxz : (fun s ↦ dist (x s) (z s)) ∈ J.h)
    (hzy : (fun s ↦ dist (z s) (y s)) ∈ J.h) :
    z ∈ P.m A := by
  apply P.mem ((P.bounded hy).of_dist (J.bounded hzy))
  intro B w hw
  exact (P.T.map _).law.map_segment ((P.bounded hx).lmsMul hw.bounded)
    ((P.bounded hy).lmsMul hw.bounded) (carries P hx hw) (carries P hy hw)
    (by simpa) (by simpa) (by simpa)

lemma ray [RayLift.{u}] {ξ : Ω → Tits (S A)} {d} (speed : ∀ s, dist (ξ s) 0 = d)
    {o : Ω → S A}
    (ho : ∀ t : ℝ, 0 ≤ t → (fun s ↦ (ξ s).ray (o s) t) ∈ P.m A)
    (hx : x ∈ P.m A)
    (hb : J.source (fun s ↦ (ξ s).busemann (o s) (x s)) =
      (ξ J.center).busemann (o J.center) (x J.center)) (t : ℝ) :
    (fun s ↦ (ξ s).ray (x s) t) ∈ P.m A := by
  rcases le_total t 0 with ht | ht
  · simpa only [Tits.ray_nonpos _ _ ht]
  have om : o ∈ P.m A := by simpa using ho 0 le_rfl
  apply P.mem
  · refine (P.bounded hx).of_dist ((HasBound.const (|t| * d)).congr fun s ↦ ?_)
    simpa [speed s] using ((ξ s).dist_ray (x s) ht le_rfl).symm
  intro B w hw
  choose η d' r b using fun s ↦
    RayLift.carry (fun v ↦ S.mul v (w s)) (fun _ _ ↦ S.dist_mul_left ..) (ξ s)
  simp_rw [r]
  apply (P.T.map _).law.map_ray η (fun s ↦ (d' s).trans (speed s))
    ((P.bounded om).lmsMul hw.bounded) ((P.bounded hx).lmsMul hw.bounded)
  · intro u hu
    simp_rw [← r]
    exact carries P (ho u hu) hw
  · exact carries P hx hw
  · simp_rw [b]; exact hb

end MarkGeoProof

open MarkGeoProof in
public theorem markGeo_of [NatTransferWorks.{u, v}] [TransferAPI.{u, v}] [RayLift.{u}] :
    MarkGeoAPI.{u, v} where
  result := {
    approx := fun h ↦ mark_of_panel fun P m ↦ approx P fun ε he ↦ by
      obtain ⟨_, m', d⟩ := h ε he
      exact ⟨_, m'.panel P m, d⟩
    patch := fun hx b c e ↦ mark_of_panel fun P m ↦ patch P (hx.panel P m) b c e
    segment := fun hx hy d a b ↦ mark_of_panel fun P m ↦
      segment P (hx.panel P m) (hy.panel P m) d a b
    ray := fun _ _ d _ _ o x b t ↦ mark_of_panel fun P m ↦
      ray P d (fun t h ↦ (o t h).panel P m) (x.panel P m) b t
  }

end OAI.NumberTheory.Langlands.Rack
