module

public import OAI.NumberTheory.Langlands.Rack.Debt
public import OAI.NumberTheory.Langlands.Rack.TransferAPI
public import OAI.NumberTheory.Langlands.Rack.RayLift
import OAI.NumberTheory.Langlands.Rack.Debt.DebtReduce
import OAI.NumberTheory.Langlands.Words
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles

/-! Proof of quantitative deletion using transfer and geometry interfaces. -/

namespace OAI.NumberTheory.Langlands.Rack.Debt

universe u v

variable {C : Ac.{u}} [Tensor C] [Rows C]

public structure Geo (S : LMS C) : Prop where
  rank {A} (ξ : Tits (S A)) : ∃ r, ∀ x, rk (ξ.ray x 1) = rk x + r
  scale {A} (ξ : Tits (S A)) {t : ℝ} (ht : 0 ≤ t) :
    ∃ η : Tits (S A), (∀ x, η.ray x 1 = ξ.ray x t) ∧
      ∀ x, η.busemann 0 x = t * ξ.busemann 0 x
  product {A B} (ξ : Tits (S A)) (η : Tits (S B)) :
    ∃ ζ : Tits (S (A*B)), ∃ r s : ℝ,
      (∀ x y, ζ.ray (S.mul x y) 1 = S.mul (ξ.ray x 1) (η.ray y 1)) ∧
      (∀ x y, ζ.busemann 0 (S.mul x y) =
        ξ.busemann 0 x + η.busemann 0 y - r * rk x - s * rk y)

variable {Ω : Type v} {J : JensenTest Ω} {S : LMS C} {m : Gens S Ω}
  {A B : Row C} {x : Ω → S A}

/-- Single heat of a word. -/
def Warm (J : JensenTest Ω) (m : Gens S Ω) (x : Ω → S A) (e : ℝ) : Prop :=
  ∃ z : Ω → S A, In J S m z ∧ ∃ ξ : Tits (S A), x = (fun s ↦ ξ.ray (z s) 1) ∧
    e = J.source (fun s ↦ ξ.busemann 0 (z s)) - ξ.busemann 0 (z J.center)

lemma warm (h : In J S m x) : Warm J m x 0 :=
  ⟨x,h,0,rfl,by simp⟩

lemma Warm.mul (j : Joint J S m) (g : Geo S) {y : Ω → S B} {d e}
    (hx : Warm J m x d) (hy : Warm J m y e) : Warm J m (fun s ↦ S.mul (x s) (y s)) (d+e) := by
  obtain ⟨z,hz,ξ,rfl,rfl⟩ := hx
  obtain ⟨w,hw,η,rfl,rfl⟩ := hy
  obtain ⟨ζ,r,s,ray,b⟩ := g.product ξ η
  refine ⟨_, .mul hz hw, ζ, funext fun _ ↦ (ray ..).symm, ?_⟩
  simp only [b,Mean.sub,Mean.add,Mean.const_mul,j.rank_word hz,j.rank_word hw]
  ring

variable [RayLift.{u}]

lemma Warm.act {e} (hx : Warm J m x e) (f : A.Iso B) :
    Warm J m (fun s ↦ S.act f (x s)) e := by
  obtain ⟨z,hz,ξ,rfl,rfl⟩ := hx
  obtain ⟨η,_,r,b⟩ := RayLift.carry (S.act f) (S.dist_act f) ξ
  refine ⟨_,.act f hz, η, funext fun _ ↦ r .., ?_⟩
  rw [← S.act_zero f]
  simp only [b]

variable [TransferWorks.{u,v}] [TransferAPI.{u,v}]

lemma fill (j : Joint J S m) (g : Geo S) : ∃ H : Boiler J S, H.Filled m := by
  choose T eq using TransferWorks.result j
  let H : Boiler J S :=
    { T := T
      has := Warm J m
      const := fun x ↦ warm (.const x)
      mul := Warm.mul j g
      act := Warm.act
      bound := by
        rintro A x e ⟨z,hz,ξ,rfl,rfl⟩
        obtain ⟨C,b⟩ := (j.bounded_word hz).dist_le 0
        exact HasBound.of_dist_le (fun s ↦ (ξ.ray_dist_le _ _ _).trans (b s))
      rank := by
        rintro A x e ⟨z,hz,ξ,rfl,rfl⟩
        obtain ⟨r,h⟩ := g.rank ξ
        simp only [h,Mean.add,j.rank_word hz,Mean.const]
      error := by
        rintro A x e ⟨z,hz,ξ,rfl,rfl⟩
        obtain ⟨C,b⟩ := (j.bounded_word hz).dist_le 0
        simpa using (T A).law.heat_estimate J.scale_one (fun _ ↦ ξ) (fun _ ↦ rfl)
          (.const 0) (C := C) (by simpa using b)
          (fun _ _ ↦ by simp) (eq A hz) zero_le_one }
  refine ⟨H, warm, ?_⟩
  intro A x hx ξ t ht
  obtain ⟨η,r,b⟩ := g.scale ξ ht
  exact ⟨x,hx,η,funext fun _ ↦ (r _).symm, by simp only [b]⟩

public theorem of_geo
    (g : ∀ {C : Ac.{u}} [Tensor C] [Rows C] (S : LMS C), [S.Pure] → Geo S) :
    DebtAPI.{u,v} :=
  of_filled (fun j ↦ fill j (g _))

end OAI.NumberTheory.Langlands.Rack.Debt
