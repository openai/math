module
public import OAI.NumberTheory.ShaFiniteness.Jets.Track
public import OAI.NumberTheory.RankCircuits.Place.Uniformizer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Polynomial

def pair {B : Type*} (a b : B) : Bool → B
  | false => a
  | true => b

def pairNode (p : Nat.Primes) : Bool → ℂ[X] :=
  pair X (X + C (p.val : ℂ))

variable {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]

theorem pair_track (A : Arena E u K) {e : ℂ ≃+* Cp A.p}
    {P Q} (hp : P ∈ Defined E K) (hq : Q ∈ Defined E K)
    (h : E.delta (.fin e) (P-Q) < 1) :
    ∃ a, (dial A e A.need hp).Track (pair P Q) (pairNode A.p) a := by
  let D := dial A e A.need hp
  have hm : Q ∈ D.disk := by
    rw [E.delta_good e A.p_good, E.rho_sub_swap] at h; exact h
  let r := D.coord.eval Q - D.coord.eval P
  have hr : (World.fin e).v r < 1 := (D.isometry hm D.mem).trans_lt hm
  have rk : r ∈ K :=
    sub_mem (D.clean.based.eval hq) (D.clean.based.eval hp)
  have hn : (A.p.val : ℂ) ≠ 0 := by exact_mod_cast A.p.prop.ne_zero
  have hb : (World.fin e).v (r / A.p.val) ≤ 1 := by
    rw [map_div₀, div_le_one ((World.fin e).v.pos hn)]
    change ‖e _‖ ≤ ‖e _‖
    rw [map_natCast, cp_norm_p]
    exact A.unram.le_inv_p (e.toRingHom.comp K.val.toRingHom) (x := ⟨_,rk⟩) hr
  have hf : C (D.coord.eval P) + X * C (r/A.p.val) ∈ polys (ball e) :=
    add_mem (polys.c (D.clean.le D.mem)) (mul_mem polys.x (polys.c hb))
  refine D.track (by rintro (_|_); exact D.mem; exact hm)
    (by rintro (_|_); exact hp; exact hq) ?_ ?_ hf ?_
  · rintro (_|_); exact polys.x; exact add_mem polys.x (polys.c (natCast_mem ..))
  · rintro (_|_) <;> simp [pairNode,pair]
  · rintro (_|_) <;> simp [pairNode,pair,r]

end OAI.NumberTheory.ShaFiniteness.Jets
