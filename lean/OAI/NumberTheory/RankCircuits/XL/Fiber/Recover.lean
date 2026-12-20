module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Switch

/-!
# Recovering a root from edge-compatible residues

At a point and a component incident to it, we use the local
edge ring R + N, with maximal ideal m + N (N the maximal
ideal on the generic component DVR). Thus root compatibility
at an edge just means that the ratio of the two root representatives
is in 1 + m + N.

Such a compatible family gives an actual root in the function
field. We glue locally along each branch and lift, apply rigidity
at the edge rings, and use section algebraization.
-/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Silk


namespace Fabric

variable {F : Type*} [Field F] {P V : Type*}
variable {T : Fabric F P V} {f : F} {n : ℕ}

/-- Formal vertical approximation at one point, after clearing
denominators by d. -/
private lemma approx_local (tame : T.Tame n)
    (uf : ∀ v, UnitAt (T.W v) f)
    {x c d} (hc : c ∈ T.K) (cr : f / c^n - 1 ∈ T.m x)
    (hd : d ∈ T.K) (mem : f*d^n ∈ T.R x)
    (k : ℕ) (r : V → F)
    (hr : ∀ v, f - r v ^ n ∈ T.W v * ⌜T.z ^ (k+1)⌝)
    (match_edge : ∀ v, T.R x ≤ T.W v → r v / c - 1 ∈ T.m x + T.W v * ⌜T.z⌝) :
    ∃ a ∈ T.R x, ∀ v, T.R x ≤ T.W v → r v*d-a ∈ T.W v * ⌜T.z ^ (k+1)⌝ := by
  classical
  have site := T.site x; have pos := tame.pos
  let u := f / c^n
  have uu : UnitAt (T.R x) u := by silk
  have nc : c ≠ 0 := by silk
  have pw (v) (inc : T.R x ≤ T.W v) :
      u - (r v/c)^n ∈ T.W v * ⌜T.z ^ (k+1)⌝ := by
    rw [div_pow]; unfold u; rw [← sub_div]
    silk [T.vertical v,uf v,hr v]
  have := T.finiteV
  let s := Set.toFinite {v | T.R x ≤ T.W v}
  let J v := T.R x ⊓ (T.W v * ⌜T.z⌝)
  have ideal (v) (hv : v ∈ s.toFinset) :
      Over (T.R x) (J v) ∧ J v ≤ T.m x := by
    have inc : T.R x ≤ T.W v := s.mem_toFinset.mp hv
    have m := T.vertical v
    exact ⟨by silk, fun a h => by silk [a⁻¹]⟩
  obtain ⟨h,hh,e⟩ := glue_powers (T.point x) (tame.region x) s.toFinset J ideal
    (f := u) (fun v hv => by
      have inc : T.R x ≤ T.W v := s.mem_toFinset.mp hv
      obtain ⟨a,ha,b,hb,q⟩ := Span.mem_add.mp (match_edge v inc)
      have : r v / c - (a+1) = b := by
        rw [add_comm,← sub_sub,← q,add_sub_cancel_left]
      refine ⟨a+1,by silk,?_⟩
      silk! [T.vertical v,pw v inc,(r v / c)^n - (a+1)^n])
  have seed : u - h^n ∈ T.R x * ⌜T.z⌝ := by
    rw [← pow_one T.z]
    refine T.detect _ (by silk) (fun v inc => ?_)
    silk [e v (s.mem_toFinset.mpr inc)]
  obtain ⟨b,hb,q⟩ := hensel_unit (T.point x) (tame.region x)
    (by silk) (T.rz x) seed (k+1)
  have cd : c*d ∈ T.R x := T.rroot x (by silk) pos (by rw [mul_pow]; silk)
  refine ⟨b * (c*d),by silk,fun v inc => ?_⟩
  have w := T.vertical v
  have diff : r v / c - b ∈ T.W v * ⌜T.z ^ (k+1)⌝ :=
    depower (edge_local (T.point x) w inc)
      (n := n) (by silk [tame.region x]) (by silk) (by silk)
      (by silk [match_edge v inc]) (by silk [pw v inc])
  have : (r v / c - b) * (c*d) ∈ T.W v * ⌜T.z ^ (k+1)⌝ := by silk
  rwa [sub_mul, ← mul_assoc, div_mul_cancel₀ _ nc] at this

theorem recover (tame : T.Tame n)
    (uf : ∀ v, UnitAt (T.W v) f)
    (b : V → F)
    (bk : ∀ v, b v ∈ T.K)
    (rt : ∀ v, f / b v ^ n - 1 ∈ T.W v * ⌜T.z⌝)
    (compatible : ∀ x, ∃ c ∈ T.K, f / c^n - 1 ∈ T.m x ∧
      ∀ v, T.R x ≤ T.W v → b v / c - 1 ∈ T.m x + T.W v * ⌜T.z⌝) :
    ∃ a ∈ T.K, f = a^n := by
  have pos := tame.pos
  have seed (v) : UnitAt (T.W v) (b v) ∧ f - b v ^ n ∈ T.W v * ⌜T.z⌝ := by
    have w := T.vertical v
    have u : UnitAt (T.W v) (f / b v ^ n) := by silk [rt v]
    have m := T.wroot v (bk v) pos (by silk [uf v])
    refine ⟨by silk [uf v],?_⟩
    have := rt v
    rw [div_sub_one (by silk)] at this
    silk
  choose r close hr using fun i v =>
    hensel_unit (T.vertical v) (tame.vert v) (seed v).1 (z := T.z)
      (by silk [T.vertical v]) (seed v).2 (i+1)
  have rv (i v) : UnitAt (T.W v) (r i v) := by
    silk [close i v,seed v,T.vertical v]
  obtain ⟨e,D,hD,u,k⟩ := T.clear (fun v => (uf v).mem)
  let d := max T.gap e
  have dk := T.lk _ hD
  have h : ∃ a ∈ T.L d, ∀ i v, a - r i v * D ∈ T.W v * ⌜T.z ^ i⌝ := by
    refine T.algebraize (le_max_left _ _) (fun i v => r i v * D)
      (fun i v => (T.vertical v).box.mul_mem (rv i v).mem (u v).mem) ?_ ?_
    · intro i v
      have w := T.vertical v
      have : r (i+1) v - r i v ∈ T.W v * ⌜T.z ^ i⌝ :=
        depower w (tame.vert v) (by silk) (rv i v)
          (by silk [close i v,close (i+1) v])
          (by silk [hr i v,hr (i+1) v])
      rw [← sub_mul]; silk [u v]
    intro i x
    obtain ⟨c,hc,cr,match_edge⟩ := compatible x
    have site := T.site x
    have mem : f * (D * T.t x ^ d) ^ n ∈ T.R x := by
      have le := T.mono (le_max_right T.gap e)
      rw [mul_pow, ← mul_assoc, ← pow_mul]
      exact (T.mem.mp (canvas (le hD) (le (by rwa [mul_comm])) pos)).2 x
    obtain ⟨a,ha,h⟩ := approx_local tame uf hc cr (by silk) mem i (r i) (hr i)
      (fun v inc => by
        have meter := T.meter v
        have inv : c⁻¹ ∈ T.W v :=
          T.wroot v (by silk) pos (by rw [inv_pow]; silk [uf v])
        have : r i v / c - b v / c ∈ T.W v * ⌜T.z⌝ := by
          rw [← sub_div]; silk [close i v]
        silk [match_edge v inc])
    refine ⟨a,ha,fun v inc => ?_⟩
    rw [mul_assoc]; silk [h v inc,T.vertical v]
  obtain ⟨a,ha,h⟩ := h
  refine ⟨a / D,by silk [T.safe,T.lk _ ha],?_⟩
  let v := T.existsV.some
  refine sub_eq_zero.mp (T.separated v (fun i => ?_))
  have meter := T.meter v
  have diff : a / D - r i v ∈ T.W v * ⌜T.z ^ i⌝ := by
    rw [div_sub' (u v).ne,mul_comm D]
    silk [h i v,u v]
  silk! [hr i v,rv i v,(a / D)^n - r i v ^ n]

end Fabric
end OAI.NumberTheory.RankCircuits.XL.Fiber
