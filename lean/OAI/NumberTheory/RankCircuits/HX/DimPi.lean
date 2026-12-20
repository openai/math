/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Weight
public import OAI.NumberTheory.RankCircuits.HX.Join
public import OAI.NumberTheory.RankCircuits.HX.Leak

/-!
# Dimensions of hyperproducts; leaks for meet/join
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {I : NSA.Obj.{0}} [G.Small I]
variable {s : Obs G}

namespace Zone
variable {W : I → kx.Wire}

theorem pi_inf (U V : ∀ i, C.Zone (W i))
    (hW : Legal W := by legal) (hU : Legal U := by legal) (hV : Legal V := by legal) :
    pi (fun i => U i ⊓ V i) = pi U ⊓ pi V := by
  ext
  simp (disch := licit) [forall_and]

theorem leak_pi (U V : ∀ i, C.Zone (W i))
    (hW : Legal W := by legal) (hU : Legal U := by legal) (hV : Legal V := by legal) :
    (pi U).leak (pi V) = Scale.sum (fun i => (U i).leak (V i)) := by
  unfold leak
  rw [← pi_inf U V, dim_pi U, dim_pi (fun i => U i ⊓ V i)]
  rw [Scale.sum_sub (I := I) (G := G)] <;> legal

end Zone

namespace Obj
variable {A : I → C.Obj}

namespace Sub

theorem leak_pi (U V : ∀ i, (A i).Sub)
    (hA : Legal A := by legal) (hU : Legal U := by legal) (hV : Legal V := by legal) :
    (pi U).leak (pi V) = Scale.sum (fun i => (U i).leak (V i)) := by
  rw [← leak_zone,zone_pi,zone_pi]
  simpa only [leak_zone] using Zone.leak_pi (fun i => (U i).zone) (fun i => (V i).zone)

theorem dim_pi (U : ∀ i, (A i).Sub)
    (hA : Legal A := by legal) (hU : Legal U := by legal) :
    (pi U).dim = Scale.sum (fun i => (U i).dim) := by
  simpa using leak_pi U (fun _ => ⊥)

variable {X : C.Obj}

theorem leak_meet_le (U V : I → X.Sub)
    (hU : Legal U := by legal) (hV : Legal V := by legal) :
    (⋀ₕ i, U i).leak (⋀ₕ i, V i) ≤ Scale.sum (fun i => (U i).leak (V i)) := by
  rw [← leak_pi U V]
  exact Hom.leak_preimage_le ..

theorem leak_join_le (U V : I → X.Sub)
    (hU : Legal U := by legal) (hV : Legal V := by legal) :
    (⋁ₕ i, U i).leak (⋁ₕ i, V i) ≤ Scale.sum (fun i => (U i).leak (V i)) := by
  rw [join_eq,join_eq,← leak_pi U V]
  exact Hom.leak_image_le ..

theorem leak_meet (W : X.Sub) (U : I → X.Sub) (hU : Legal U := by legal) :
    W.leak (⋀ₕ i, U i) ≤ Scale.sum (fun i => W.leak (U i)) :=
  (leak_mono_left (le_meet (fun _ => le_refl W)) _).trans (leak_meet_le (fun _ => W) U)

theorem join_leak (U : I → X.Sub) (W : X.Sub) (hU : Legal U := by legal) :
    (⋁ₕ i, U i).leak W ≤ Scale.sum (fun i => (U i).leak W) :=
  (leak_anti_right _ (join_le (fun _ => le_refl W))).trans (leak_join_le U (fun _ => W))

theorem dim_join_le (U : I → X.Sub) (hU : Legal U := by legal) :
    (⋁ₕ i, U i).dim ≤ Scale.sum (fun i => (U i).dim) := by
  simpa using join_leak U ⊥

end Sub

theorem dim_pi (A : I → C.Obj) (hA : Legal A := by legal) :
    (Πₕ i, A i).dim = Scale.sum (fun i => (A i).dim) := by
  unfold dim
  rw [← Sub.pi_top,Sub.dim_pi (fun i => (⊤ : (A i).Sub))]

end Obj

end OAI.NumberTheory.RankCircuits.HX
