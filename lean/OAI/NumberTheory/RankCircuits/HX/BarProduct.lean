/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Bar
public import OAI.NumberTheory.RankCircuits.HX.RollPi
public import OAI.NumberTheory.RankCircuits.HX.DimPi

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} [C.Rolls]
variable {X Y : C.Obj} {U V : X.Sub} {B m n k : G.R}

namespace Obj
namespace Sub

theorem roll_prod (U : X.Sub) (V : Y.Sub) (t : G.R) :
    (U.prod V).roll t = (U.roll t).prod (V.roll t) := by
  apply ext; rw [El.forall_pair]
  simp [mem_roll,El.exists_pair,El.pair_roll]
  intro x y
  exact ⟨by rintro ⟨_,_,⟨a,b⟩,c,d⟩; exact ⟨⟨_,a,c⟩,⟨_,b,d⟩⟩,
    by rintro ⟨⟨_,a,c⟩,⟨_,b,d⟩⟩; exact ⟨_,_,⟨a,b⟩,c,d⟩⟩

theorem Free.prod (u : U.Free B m) {V : Y.Sub} (v : V.Free B n) :
    (U.prod V).Free B (m+n) where
  nonneg := u.nonneg
  dim_roll t := by
    rw [roll_prod,dim_prod,u.dim_roll,v.dim_roll,mul_add]

end Sub

theorem rollIm_prod (X Y : C.Obj) (t : G.R) :
    (X ×ₕ Y).rollIm t = (X.rollIm t).prod (Y.rollIm t) :=
  Sub.roll_prod ⊤ ⊤ t

theorem Free.prod (x : X.Free B m) (y : Y.Free B n) :
    (X ×ₕ Y).Free B (m+n) := Sub.Free.prod x y

variable {I : NSA.Obj.{0}} [G.Small I] {A : I → C.Obj}
  {W : ∀ i, (A i).Sub} {r : I → G.R}

theorem Sub.free_pi (b : 0 ≤ B) (h : ∀ i, (W i).Free B (r i))
    (ha : Legal A := by legal) (hw : Legal W := by legal) (hr : Legal r := by legal) :
    (Sub.pi W).Free B (Scale.sum r) where
  nonneg := b
  dim_roll t := by
    rw [Sub.roll_pi, Sub.dim_pi (fun i => (W i).roll t), ← Scale.sum_mul _ hr]
    congr 1
    exact funext fun i => (h i).dim_roll t

theorem free_pi (b : 0 ≤ B) (h : ∀ i, (A i).Free B (r i))
    (ha : Legal A := by legal) (hr : Legal r := by legal) :
    (Πₕ i, A i).Free B (Scale.sum r) := by
  rw [Free, ← Sub.pi_top]
  exact Sub.free_pi b h

end Obj
end OAI.NumberTheory.RankCircuits.HX
