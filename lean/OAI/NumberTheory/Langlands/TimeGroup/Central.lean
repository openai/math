module

public import OAI.NumberTheory.Langlands.TimeGroup.Beta
public import OAI.NumberTheory.Langlands.CompactBasic
import OAI.NumberTheory.Langlands.LieAlg.CentralLift
import OAI.GroupTheory.Langlands.LiftLine

/-! Central elements of nonzero time in closed stabilizers at Lie levels. -/

namespace OAI.NumberTheory.Langlands.TimeGroup

open GroupTheory.Langlands

open Set

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]

/-- Change a positive power by a commutator correction to make it central. -/
private theorem correct (N : Subgroup G) (hc : IsClosed (N : Set G))
    (ha : ∀ x y : G, x*y*x⁻¹*y⁻¹ ∈ N) :
    ∃ n : ℕ, 0 < n ∧ ∀ x : G, ∃ y ∈ N, x ^ n * y ∈ Subgroup.center G := by
  have : N.Normal := ⟨fun x hx y => by simpa using N.mul_mem (ha y x) hx⟩
  let q : G →ₜ* G ⧸ N := ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hq1 (g : G) : q g = 1 ↔ g ∈ N := QuotientGroup.eq_one_iff _
  have hab : ∀ x y : G ⧸ N, x*y = y*x := by
    rintro x y
    obtain ⟨x,rfl⟩ := hq x
    obtain ⟨y,rfl⟩ := hq y
    rw [← mul_inv_eq_one, ← map_mul, ← map_mul, ← map_inv, ← map_mul, hq1,
      mul_inv_rev, ← mul_assoc]
    exact ha _ _
  obtain ⟨n,hn,h⟩ := LieAlg.exists_pow_center q hq hab
  refine ⟨n,hn,fun x => ?_⟩
  obtain ⟨z,hz,e⟩ := h (q x)
  refine ⟨(x ^ n)⁻¹*z, (hq1 _).mp ?_, by simpa⟩
  simp [e]

variable (D : ClosedSubgroup (TimeGroup G))

private theorem central_pow :
    ∃ n : ℕ, 0 < n ∧ ∀ d : D, ∃ z ∈ Subgroup.center D, tau D z = n * tau D d := by
  let p : D →* G := (MonoidHom.snd _ _).comp D.toSubgroup.subtype
  let H := p.range.topologicalClosure
  have hc : IsClosed (H : Set G) := p.range.isClosed_topologicalClosure
  let u : H →* TimeGroup G := (MonoidHom.inr ..).comp H.subtype
  let N : Subgroup H := D.toSubgroup.comap u
  have hN : IsClosed (N : Set H) := D.isClosed'.preimage (continuous_const.prodMk continuous_subtype_val)
  have he : IsClosed {x : G × G | (1,x.1*x.2*x.1⁻¹*x.2⁻¹) ∈ D} :=
    D.isClosed'.preimage (by fun_prop)
  have hs : (p.range : Set G) ×ˢ p.range ⊆ {x | (1,x.1*x.2*x.1⁻¹*x.2⁻¹) ∈ D} := by
    rintro ⟨_,_⟩ ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
    have e : (x*y*x⁻¹*y⁻¹).val = (1,p x*p y*(p x)⁻¹*(p y)⁻¹) :=
      Prod.ext (by
        change x.val.1 * y.val.1 * x.val.1⁻¹ * y.val.1⁻¹ = 1
        rw [mul_comm x.val.1, mul_inv_cancel_right, mul_inv_cancel]) rfl
    exact (show (1,p x*p y*(p x)⁻¹*(p y)⁻¹) ∈ D by
      rw [← e]; exact (x*y*x⁻¹*y⁻¹).property)
  have hle := closure_minimal hs he
  rw [closure_prod_eq] at hle
  obtain ⟨n,hn,h⟩ := correct N hN (fun x y => hle (a := ((x:G),(y:G))) ⟨x.2,y.2⟩)
  refine ⟨n,hn,fun d => ?_⟩
  let q := p.codRestrict H (fun d => p.range.le_topologicalClosure ⟨d,rfl⟩)
  obtain ⟨y,hy,hc⟩ := h (q d)
  let b : D := ⟨u y, hy⟩
  refine ⟨d^n*b, Subgroup.mem_center_iff.mpr (fun e => ?_), ?_⟩
  · have hm : q (e*(d^n*b)) = q (d^n*b*e) := by
      rw [map_mul, map_mul q _ e, map_mul, map_pow]
      exact (Subgroup.mem_center_iff.mp hc _)
    exact Subtype.ext (Prod.ext (mul_comm _ _) (congrArg Subtype.val hm))
  · rw [tau_mul, show tau D b = 0 from rfl, add_zero]
    change ((d.val^n).1).toAdd = _
    simp [tau]

public lemma exists_center_pos (h : ∃ d, 0 < tau D d) :
    ∃ z ∈ Subgroup.center D, 0 < tau D z := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨n,hn,h⟩ := central_pow D
  obtain ⟨z,hz,e⟩ := h d
  exact ⟨z,hz,by rw [e]; positivity⟩

public lemma exists_center_line (h : Function.Surjective (tau D)) :
    ∃ c : ℝ → D, Continuous c ∧ (∀ t u, c (t + u) = c t * c u) ∧
      (∀ t, tau D (c t) = t) ∧ (∀ t, c t ∈ Subgroup.center D) := by
  have : IsLie D := inferInstanceAs (IsLie D.toSubgroup)
  let E := Subgroup.center D
  let p : E →ₜ* Multiplicative ℝ := {
    toFun := fun z => z.val.val.1
    map_mul' := fun _ _ => rfl
    map_one' := rfl
    continuous_toFun := by fun_prop }
  have he : IsClosed (E : Set D) := by
    rw [show (E : Set D) = ⋂ g : D, {x | g*x = x*g} by ext; simp [E,Subgroup.mem_center_iff]]
    exact isClosed_iInter (fun _ => isClosed_eq (by fun_prop) (by fun_prop))
  have hp : IsProperMap p :=
    (proper_tau D).comp (he.isClosedEmbedding_subtypeVal.isProperMap)
  have hs : Function.Surjective p := by
    obtain ⟨n,hn,hc⟩ := central_pow D
    intro t
    obtain ⟨d,hd⟩ := h (t.toAdd/n)
    obtain ⟨z,hz,e⟩ := hc d
    exact ⟨⟨z,hz⟩, show tau D z = t.toAdd by rw [e, hd]; field_simp⟩
  obtain ⟨s,hs⟩ := liftLine p hp hs
  exact ⟨_, continuous_subtype_val.comp s.continuous, fun t u =>
    congrArg Subtype.val (map_mul s (Multiplicative.ofAdd t) (Multiplicative.ofAdd u)), hs, fun t => (s t).2⟩

end OAI.NumberTheory.Langlands.TimeGroup
