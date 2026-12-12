module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Betti

/-!
# Polygonal paths, scaling and unscaled tables

We reduce the tables part of Screening to the unscaled version
in the original scene. Tables can pre-multiply vertices by scale.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement

open AlgebraicGeometry MumfordTate.M Curves Betti Tame FiniteMeasurement
open scoped unitInterval

variable {n r N : ℕ}

namespace Stroke

/-- Raw polygonal path. -/
def raw (v : Vertices N) : Path (v 0) (v (Fin.last N)) :=
  Path.concat v (fun _ => Path.segment _ _)

lemma raw_cont {X : Type} [TopologicalSpace X] (v : X → Vertices N)
    (h : Continuous v) :
    Continuous (fun x : X × I => raw (v x.1) x.2) := by
  unfold raw
  induction N with
  | zero =>
    simp only [Path.concat_zero]
    exact (continuous_apply 0).comp (h.comp continuous_fst)
  | succ N ih =>
    simp_rw [Path.concat_succ]
    let w (x) := v x ∘ Fin.castSucc
    refine Path.trans_continuous_family (fun x => raw (w x))
      (ih w (continuous_pi fun j => (continuous_apply _).comp h))
      (fun x => Path.segment (w x (Fin.last N)) (v x (Fin.last (N+1)))) ?_
    change Continuous (fun x : X × I =>
      Path.segment (v x.1 (Fin.last N).castSucc) (v x.1 (Fin.last (N+1))) x.2)
    simp_rw [Path.segment_apply]
    fun_prop

lemma raw_map {X : Type} [TopologicalSpace X]
    (v : Fin (N+1) → X)
    (p : (j : Fin N) → Path (v j.castSucc) (v j.succ))
    (f : X → ℂ)
    (h : ∀ j t, f (p j t) = Path.segment (f (v j.castSucc)) (f (v j.succ)) t)
    (t : I) :
    f (Path.concat v p t) = raw (f ∘ v) t := by
  unfold raw
  induction N generalizing t with
  | zero => rw [Path.concat_zero,Path.concat_zero]; rfl
  | succ N ih =>
    erw [Path.concat_succ,Path.concat_succ,Path.trans_apply,Path.trans_apply]
    split
    · exact ih (v ∘ Fin.castSucc) (fun j => p j.castSucc) (fun j => h _) _
    · exact h _ _

lemma raw_scale (c : ℂ) (v : Vertices N) (t : I) :
    raw (fun j => c * v j) t = c * raw v t := by
  symm
  refine raw_map v _ (c * ·) (fun j t => ?_) t
  rw [Path.segment_apply,Path.segment_apply]
  simp only [AffineMap.lineMap_apply_module,mul_add,mul_smul_comm]

variable {A : Finset ℂ} {x y : U A}

lemma draw_concat (v : Fin (N+1) → U A) (hv : Drawn v) (t : I) :
    (Path.concat v (fun j => segPathRep _ _ (hv j)) t : ℂ) = raw (fun j => (v j : ℂ)) t := by
  exact raw_map v _ Subtype.val (fun _ _ => rfl) t

abbrev route (v : Fin (N+1) → U A) (hv : Drawn v)
    (hx : x = v 0) (hy : y = v (Fin.last N)) : Path x y :=
  (Path.concat v (fun j => segPathRep _ _ (hv j))).cast hx hy

lemma route_eq (v : Fin (N+1) → U A) (hv : Drawn v)
    (hx : x = v 0) (hy : y = v (Fin.last N)) (t : I) :
    (route v hv hx hy t : ℂ) = raw (fun j => (v j : ℂ)) t :=
  draw_concat ..

lemma polygon_eq (v : Fin (N+1) → U A) (hv : Drawn v)
    (hx : x = v 0) (hy : y = v (Fin.last N)) :
    (Kernel.polygon v).cast hx hy = .mk (route v hv hx hy) := by
  rw [Kernel.polygon_eq_concat v hv]; rfl

end Stroke

variable {A A' : Type} [CommRing A] [CommRing A']
variable {S : Scene n r A} {S' : Scene n r A'}
variable {s : A →+* ℂ} {s' : A' →+* ℂ}

def Tiny {S : Scene n r A} (z : S.plane s) :=
  ∀ p ∈ S.poles s, p ≠ 0 → 2 * ‖(z : ℂ)‖ < ‖p‖

namespace Scene.Cart

variable {f : A →+* A'} {c : A'ˣ}
variable (u : Cart S S' f c) (hs : s'.comp f = s)
variable {z : S.plane s} {z' : S'.plane s'}
variable (hz : s' c * z' = (z : ℂ))

lemma brought_pull [StiffGeometry] {v : S.B s z ℤ}
    (h : Brought S s (2*‖(z : ℂ)‖) z v) :
    Brought S' s' (2*‖(z' : ℂ)‖) z' (u.pull hs hz ℤ v) := by
  obtain ⟨ε, hε, y, hy, w, hw, p, small, rfl⟩ := h
  let V := Metric.closedBall (0 : ℂ) (ε / ‖s' c‖)
  have e (t) : t ∈ V ↔ s' c * t ∈ Metric.closedBall (0 : ℂ) ε := by
    have hpos := norm_pos_iff.mpr (c.isUnit.map s').ne_zero
    dsimp [V]
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀' hpos,
      Metric.mem_closedBall, dist_zero_right, norm_mul]
  obtain ⟨y',g⟩ := u.pullOver_exists hs (fun t => (e t).mp) y
  let w' := (u.equiv hs).symm w
  have iw' : s' c * w' = (w : ℂ) :=
    congrArg Subtype.val ((u.equiv hs).apply_symm_apply w)
  obtain ⟨q,hq⟩ := u.exists_path' hs iw' hz p
  have hv : 0 ∈ V := by rwa [e, mul_zero]
  have hw' : (w' : ℂ) ∈ V := by rwa [e, iw']
  refine ⟨_, hv, y', ?_, w', hw', q, ?_, ?_⟩
  · change Spark s' _ (S'.eval s' ℤ hv y')
    rw [g 0 0 (mul_zero _) hε]
    exact u.spark_pull hs hy
  · intro t
    apply lt_of_mul_lt_mul_left _ (norm_nonneg (s' c))
    rw [mul_left_comm _ 2,← norm_mul,hq,← norm_mul,hz]
    exact small t
  · rw [u.pull_tr hs iw' hz ℤ p q hq, g _ _ iw' hw]

lemma tiny (h : Tiny z') : Tiny (u.equiv hs z') := by
  intro p hp hp0
  let q := (s' c)⁻¹ * p
  have e : s' c * q = p := mul_inv_cancel_left₀ (c.isUnit.map s').ne_zero _
  have qp : q ∈ S'.poles s' := by
    by_contra w
    have := (u.plane_iff hs q).mpr w
    rw [e] at this
    exact this hp
  rw [coe_equiv, norm_mul,mul_left_comm, ← e, norm_mul]
  exact mul_lt_mul_of_pos_left (h q qp (mul_ne_zero
    (inv_ne_zero (c.isUnit.map s').ne_zero) hp0))
    (norm_pos_iff.mpr (c.isUnit.map s').ne_zero)

variable (v : Fin (N+1) → S'.plane s')

lemma drawn (h : Drawn v) : Drawn (u.equiv hs ∘ v) := by
  intro j
  rintro _ ⟨a,b,h₁,h₂,h₃,rfl⟩
  dsimp only [Function.comp_apply]
  rw [coe_equiv,coe_equiv,← mul_smul_comm,← mul_smul_comm,← mul_add,
      u.plane_iff hs]
  exact h j ⟨a,b,h₁,h₂,h₃,rfl⟩

open Stroke

lemma routes (h : Drawn v)
    {x y : S.plane s} {x' y' : S'.plane s'}
    (hx : x' = v 0) (hy : y' = v (Fin.last N))
    (hx' : x = u.equiv hs (v 0)) (hy' : y = u.equiv hs (v (Fin.last N))) (t : I) :
    s' c * (route v h hx hy t : ℂ) =
      (route _ (u.drawn hs v h) hx' hy' t : ℂ) := by
  rw [route_eq,route_eq]
  exact (raw_scale ..).symm

end Scene.Cart

variable {i j : Type}

abbrev Grid.scaled {P : Shape} (g : Grid A P) : Grid A P where
  mon n m p := g.mon n m (p.1,1,(fun j => p.2.1 * p.2.2.1 j), fun j => p.2.1 * p.2.2.2 j)
  mark n p := g.mark n (p.1,1,fun j => p.2.1 * p.2.2 j)
  mon_step n m := (g.mon_step n m).comp (by sadef)
  mark_step n := (g.mark_step n).comp (by sadef)

open Stroke

lemma Grid.verify_scaled [StiffGeometry] {K : Key i j}
    {g : Grid A K.shape} {b : (Sp A).pt ℂ} {x : S.plane s}
    {D : Seat S K.shape s x} (h : (K.panel g).Verifies b 1 D)
    {f : A →+* A'} {c : A'ˣ}
    (u : S.Cart S' f c) (hs : s'.comp f = s)
    {x' : S'.plane s'} (hx : s' c * x' = (x : ℂ)) :
    (K.panel g.scaled).Verifies b (s' c) (u.seat hs hx D) := by
  let e := u.equiv hs
  have xx : x = e x' := Subtype.ext hx.symm
  constructor
  · intro N M v w hv hw z ax ay bx by'
    have ax' := xx.trans (congrArg e ax)
    have h' := h.mon _ _ (u.drawn hs v hv) (u.drawn hs w hw)
      (e z) ax' (congrArg e ay) (congrArg e bx) (congrArg e by')
    rw [polygon_eq _ (u.drawn hs v hv),polygon_eq _ (u.drawn hs w hw)] at h'
    have v' := u.routes hs v hv ax ay ax' (congrArg e ay)
    have w' := u.routes hs w hw bx by' (congrArg e bx) (congrArg e by')
    rw [polygon_eq _ hv,polygon_eq _ hw,← u.seat_tr hs hx rfl D _ _ v',
        u.seat_mon hs rfl _ _ _ w']
    exact h'
  · intro N v hv z ax ay small
    have ax' := xx.trans (congrArg e ax)
    obtain ⟨η,he,h'⟩ := h.mark _ (u.drawn hs v hv) (e z) ax' (congrArg e ay)
      (u.tiny hs small)
    refine ⟨_,u.brought_pull hs rfl he,?_⟩
    have v' := u.routes hs v hv ax ay ax' (congrArg e ay)
    rw [polygon_eq _ (u.drawn hs v hv)] at h'
    erw [polygon_eq _ hv, ← u.seat_tr hs hx rfl D _ _ v', u.seat_coords]
    exact h'

end OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement
