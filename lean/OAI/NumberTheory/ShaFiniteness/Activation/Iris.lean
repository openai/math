module

public import OAI.NumberTheory.ShaFiniteness.Activation.EyeMore
public import OAI.NumberTheory.ShaFiniteness.Activation.Route

/-!
# Seeing flags in an Eye
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits Function
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} {W : WC D.wt} {s : Stamp}

namespace Script
variable (D)

lemma safe_gates {H : Subgroup Gate} {g} (h : ∀ σ, g σ ∈ H) :
    (D.gates g).Safe H :=
  fun _ => (Op.supported_gate _).mono (Set.singleton_subset_iff.mpr (h _))

lemma valid_gates {p} (u : FinEmb D.K p) {H : Subgroup Gate} {g}
    (h : ∀ σ, g σ ∈ H) : (D.gates g).Valid u H :=
  (D.good_gates g).valid (D.safe_gates h) u

end Script

namespace Board.Eye
variable {P : Board D W s} (e : P.Eye) {g : D.Br → Gate}

lemma valid_gates (h : ∀ σ, g σ ∈ e.safe) : e.Valid (D.gates g) :=
  D.valid_gates _ h

variable [W.Sound]

lemma sees_gates (h : ∀ σ, g σ ∈ e.safe) : Bijective (e.see (D.gates g)) := by
  apply e.see_bijective_of_left_inverse (f := e.see (D.gates g⁻¹))
  rw [← e.see_mul (e.valid_gates (g := g⁻¹) (fun σ => e.safe.inv_mem (h σ))) (e.valid_gates h),
    ← map_mul, inv_mul_cancel, map_one, e.see_one]

lemma grade : Grade e.depth e.trace where
  nonneg := e.depth_nn
  mono := e.trace_mono
  top := e.trace_top
  len_eq := e.len_trace


variable [FlagTheory.{1}]

/-- Flag shown by the Eye. -/
abbrev iris (x : F P.obj.Cut) := pushF e.trace x

lemma cut_iris (x t) : cut (e.iris x) t = e.trace (cut x t) :=
  e.grade.toPush.cut_push ..

lemma dist_sq (x y) : dist (e.iris x) (e.iris y) ^ 2 ≤ e.depth * dist x y ^ 2 :=
  e.grade.toPush.dist_push_sq_le ..

lemma iris_warp {T} (h : e.Valid T) (hb : Bijective (P.act T)) (hs : Bijective (e.see T)) (x) :
    e.iris (warp (P.act T) x) = warp (e.see T) (e.iris x) := by
  apply cut_ext
  intro t
  rw [e.cut_iris, cut_warp hb, cut_warp hs, e.cut_iris, e.map_trace h hs]

lemma iris_unwarp {T} (h : e.Valid T) (hb : Bijective (P.act T)) (hs : Bijective (e.see T)) (x) :
    e.iris (unwarp (P.act T) x) = unwarp (e.see T) (e.iris x) := by
  apply (isometry_warp (e.see T)).injective
  rw [← e.iris_warp h hb hs, warp_unwarp, warp_unwarp]

lemma iris_route (h : ∀ σ, g σ ∈ e.safe) (x) :
    e.iris (P.route g x) = warp (e.see (D.gates g)) (e.iris x) :=
  e.iris_warp (e.valid_gates h) (P.gates_bijective g) (e.sees_gates h) x

end Board.Eye
end OAI.NumberTheory.ShaFiniteness
