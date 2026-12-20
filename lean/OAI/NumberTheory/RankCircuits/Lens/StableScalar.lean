/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.VertAction

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

variable {z : Station} {X X₂ : z.C.Obj}
variable {P : RadialView X} {v : z.mat → X ⟶ₕ X} {U : X.Sub}
variable {g : Scale} {s : Slot}

open HX.Obj
namespace VertAction

theorem leak_scalar_multiply (h : VertAction z v)
    {c : z.k.K} (hc : z.Cheap (z.scalar c)) (p : c ≠ 0)
    (A : z.mat) (a : z.Cheap A) (U V : X.Sub) :
    ((v A).image U).leak V ≤
      ((v (c • A)).image U).leak V + ((v (z.scalar c)).image V).leak V := by
  have i := (h.scalar_bijective hc p).1
  rw [← i.leak_image _ V, ← Hom.image_comp,h.smul a hc]
  apply le_trans (Sub.leak_triangle _ V _)
  have e : V.leak ((v (z.scalar c)).image V) = ((v (z.scalar c)).image V).leak V := by
    rw [Sub.leak,Sub.leak,i.dim_image,inf_comm]
  rw [e]

/-- Any affordable scalar leakage costs at most twice the leakage
by some integral scalar of controlled house. -/
theorem leak_le_whole (h : VertAction z v)
    (x : z.k.K) (a : z.Cheap (z.scalar x)) (U : X.Sub) :
    ∃ c : z.k.K, NF.Whole c ∧
      NF.home c / z.n ≤ z.price (z.scalar x) + 1/z.n ∧
      ((v (z.scalar x)).image U).leak U ≤ 2 * ((v (z.scalar c)).image U).leak U := by
  obtain ⟨b, p, bw, bxw, bcost, bxcost⟩ := z.clear_scalar x
  have hc : z.Cheap (z.scalar b) := by trop [z.price_scalar bw]
  have t := h.leak_scalar_multiply hc p _ a U U
  rw [← z.scalar_mul_matrix,← z.scalar_mul] at t
  by_cases e : ((v (z.scalar x)).image U).leak U ≤ 2 * ((v (z.scalar b)).image U).leak U
  · exact ⟨b,bw,bcost,e⟩
  · exact ⟨b*x,bxw,bxcost,by cash only [t,e]⟩

end VertAction

namespace ScalarStableFor

theorem of_whole (h : VertAction z v) (gd : g ≤ z.d)
    (stable : ∀ c : z.k.K, NF.Whole c → g.Mod (NF.home c / z.n) →
      (v (z.scalar c)).image U ⊆ₐ[g] U) :
    ScalarStableFor z v g U := by
  intro x hx
  obtain ⟨c, cw, cost, leak⟩ := h.leak_le_whole x (by trop) U
  rw [Sub.leAt_eye]
  rtrop [((v (z.scalar x)).image U).leak_nonneg U,(stable c cw (by trop)).tiny]

theorem image_eq (s : ScalarStableFor z v g U)
    (h : VertAction z v) (gd : g ≤ z.d)
    {c : z.k.K} (m : g.Mod (z.price (z.scalar c))) (p : c ≠ 0) :
    (v (z.scalar c)).image U ≡ₐ[g] U := by
  refine (s c m).eq_of_approx_dim ?_
  rw [(h.scalar_bijective (by trop) p).1.dim_image]
  trop

theorem pow (s : ScalarStableFor z v g U)
    {p : HPrime} {e : ℤˢ} (m : g.Mod (z.fare p e)) :
    (v (z.powMat p e)).image U ⊆ₐ[g] U := by
  apply s
  change g.Mod (z.price (z.powMat p e))
  trop

theorem pow_eq (s : ScalarStableFor z v g U)
    (h : VertAction z v) (gd : g ≤ z.d)
    {p : HPrime} {e : ℤˢ} (m : g.Mod (z.fare p e)) :
    (v (z.powMat p e)).image U ≡ₐ[g] U := by
  refine (s.pow m).eq_of_approx_dim ?_
  rw [(h.pow_bijective (by trop)).1.dim_image]
  trop

theorem vert_image (s : ScalarStableFor z v g U)
    (h : VertAction z v) (gd : g ≤ z.d) {A} (a : z.Cheap A) :
    ScalarStableFor z v g ((v A).image U) :=
  s.image fun _ _ => h.scalar_comm a (by trop)

theorem vert_preimage (s : ScalarStableFor z v g U)
    (h : VertAction z v) (gd : g ≤ z.d) {A} (a : z.Cheap A) :
    ScalarStableFor z v g ((v A).preimage U) :=
  s.preimage fun _ _ => h.scalar_comm a (by trop)

theorem slice_image (s : ScalarStableFor z v g U)
    (h : RadialAction z P v) (gd : g ≤ z.d) (x y : ℝˢ) :
    ScalarStableFor z v g ((P.slice x y).image U) :=
  s.image fun _ _ => (h.slice_comm (by trop) x y).symm

theorem slice_inf (s : ScalarStableFor z v g U)
    (h : RadialAction z P v) (gd : g ≤ z.d) (x y : ℝˢ) :
    ScalarStableFor z v g (U ⊓ (P.slice x y).range) :=
  s.inf (by simpa using top.slice_image h gd x y)

end ScalarStableFor

namespace StableFor

theorem vert_image (s : StableFor z P v g U)
    (h : RadialAction z P v) (gd : g ≤ z.d) {A} (a : z.Cheap A) :
    StableFor z P v g ((v A).image U) :=
  ⟨s.split.image (h.comm a),s.scalar.vert_image h.toVertAction gd a⟩

theorem vert_preimage (s : StableFor z P v g U)
    (h : RadialAction z P v) (gd : g ≤ z.d) {A} (a : z.Cheap A) :
    StableFor z P v g ((v A).preimage U) :=
  ⟨s.split.preimage (h.comm a),s.scalar.vert_preimage h.toVertAction gd a⟩

theorem slice_image (s : StableFor z P v g U)
    (h : RadialAction z P v) (gd : g ≤ z.d) {a b}
    (on : P.On a b) (x y : ℝˢ) :
    StableFor z P v g ((P.slice x y).image U) :=
  ⟨s.split.slice on x y,s.scalar.slice_image h gd x y⟩

theorem slice_inf (s : StableFor z P v g U)
    (h : RadialAction z P v) (gd : g ≤ z.d) {a b}
    (on : P.On a b) (x y : ℝˢ) :
    StableFor z P v g (U ⊓ (P.slice x y).range) :=
  s.inf (by simpa using top.slice_image h gd on x y)

end StableFor
end OAI.NumberTheory.RankCircuits.Square
