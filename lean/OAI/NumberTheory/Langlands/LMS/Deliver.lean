module

public import OAI.NumberTheory.Langlands.LMS.Frame.Resolve
public import OAI.NumberTheory.Langlands.LMS.MaxAPI
public import OAI.NumberTheory.Langlands.LMS.HeightAPI
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# Reset of height; assembly of the stabilization theorem
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LMS

universe u v

variable {C : Ac.{u}} [Tensor C] [Rows C] {I : Type v} {n : I → ℝ}
  {A B : Row C}

namespace Reset

open Langlands

theorem cap_tensor (U : Stage C n) {x : U.G A} {y : U.G B} {a b : ℝ}
    (hx : U.ht.h x ≤ a) (hy : U.ht.h y ≤ b) :
    U.ht.h (U.G.mul x y) ≤ ↑(a + b) := by
  rw [Height.h, EReal.neg_le, ← EReal.coe_neg] at *
  rw [neg_add, EReal.coe_add]
  refine (add_le_add hx hy).trans ?_
  simpa [U.neutral.top_zero] using U.ht.le_d_mul x y

variable {U : Stage C n} {G : LMS C} (f : U.G.Embedding G)

theorem lift_split {m : G A} (h : G.Split m) :
    ∃ x, U.G.Split x ∧ f x = m := by
  induction h with
  | zero => exact ⟨_, .zero _, f.map_zero _⟩
  | shift _ t ih =>
      obtain ⟨x,g,rfl⟩ := ih
      exact ⟨_, g.shift t, f.map_shift x t⟩
  | act _ e ih =>
      obtain ⟨x,g,rfl⟩ := ih
      exact ⟨_, g.act e, f.map_act e x⟩
  | sum _ _ m ih ik =>
      obtain ⟨x,h,rfl⟩ := ih
      obtain ⟨y,k,rfl⟩ := ik
      exact ⟨_, h.sum k m, f.map_sum m x y⟩

def quotes [HaveHeight.{u,v}] : Quotes G where
  cap z c := ∃ x, f x = z ∧ U.ht.h x ≤ c
  split h := by
    obtain ⟨x,g,rfl⟩ := lift_split f h
    exact ⟨x, rfl, by simp [Height.h, U.ht.laws.split U.neutral g]⟩
  mul := by
    rintro A B _ _ a b ⟨x,rfl,h⟩ ⟨y,rfl,k⟩
    exact ⟨_, f.map_mul x y, cap_tensor U h k⟩

variable [G.Cone] {L : I → LMS C} {R : ∀ i, G.Solar (L i)}
  (g : ∀ i, (U.L i).Embedding (L i))
  (sq : ∀ i {A} (x : U.G A), g i (U.R i x) = R i (f x))

include g sq

theorem charge_eq (i) (x y : U.G A) :
    (R i).J (f x) (R i (f y)) - pairing (f x) (f y) =
      (U.R i).J x (U.R i y) - pairing x y := by
  have e : Isometry (f.toFun (A := A)) := Isometry.of_dist_eq f.dist_map
  rw [e.pairing (f.map_zero _)]
  have k : dist (f x) 0 = dist x 0 := by rw [← f.map_zero, f.dist_map]
  simp_rw [Solar.J, ← e.dilate (f.map_zero _), ← sq, (g i).dist_map, k]

theorem balanced [HaveHeight.{u,v}] : (quotes f).Balanced n R := by
  rintro A _ m c ⟨x,rfl,h⟩ hm s
  obtain ⟨y,hy,rfl⟩ := lift_split f hm
  simp_rw [charge_eq f g sq]
  exact EReal.coe_le_coe_iff.mp ((U.ht.laws.support U.neutral U.pos s x
    (U.ht.laws.split U.neutral hy)).trans h)

theorem reset [HaveHeight.{u,v}] [HaveMax.{u,v}] [G.Pure] :
    ∃ H : G.Height n L R, H.Exact ∧ H.Regular ∧ H.Neutral ∧
      ∀ {A} (x : U.G A), H.h (f x) ≤ U.ht.h x := by
  obtain ⟨H,a,b,d,e⟩ := HaveMax.neutral U.pos (balanced f g sq)
  refine ⟨H,a,b,d,fun x => ?_⟩
  by_contra! k
  obtain ⟨t,p,q⟩ := EReal.lt_iff_exists_real_btwn.mp k
  exact q.not_ge (e ⟨x,rfl,p.le⟩)

end Reset

namespace Frame

theorem stable_swap [CenterAPI.{u}] (S : LMS C) [Rules S] (v : HasSpectators C)
    [Rules (Stamp.sys S v)] : (Stamp.sys S v).Swap :=
  Resolve.swap v (Stamp.deletes v)

open Stamp

theorem deliver [HaveHeight.{u,v}] [HaveMax.{u,v}] [CenterAPI.{u}]
    (rules : ∀ {C : Ac.{u}} [Tensor C] [Rows C] (S : LMS C), Rules S) :
    HaveStabilize.{u,v} where
  extend v _ _ U := by
    obtain ⟨H,e,r,a,q⟩ := Reset.reset (emb U.G v) (fun i => emb (U.L i) v)
      (R := fun i => solar v (U.R i)) (fun i => emb_solar v (U.R i))
    exact ⟨⟨_, _, _, H, inferInstance, inferInstance, a, U.pos⟩,
      ⟨e, r, stable_swap _ v, fun _ => stable_swap _ v⟩,
      ⟨_, _, fun i => emb_solar v (U.R i), q⟩,
      framed v, fun _ => framed v⟩

end Frame
end OAI.NumberTheory.Langlands.LMS
