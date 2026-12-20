module
public import OAI.NumberTheory.RankCircuits.EC.Twist
public import OAI.NumberTheory.RankCircuits.EC.BuildEnv

/-!
# Matching a short input with an environment

When no independent points are requested, we may use rank-one
seeds on a quadratic twist. We specify the twist by taking the
abscissa `1/4` before twisting: this dictates the square class,
unramified conditions aren't needed at 2, and we end up in the
disk at 2 beyond any torsion.
-/

public section

namespace OAI.NumberTheory.RankCircuits.EC
namespace Existence

variable {a b : ℤ}

lemma positive (hd : 4*a^3 + 27*b^2 ≠ 0) {r} (hr : 0 < r)
    (P : Fin r → Points a b ℚ) (hP : LinearIndependent ℤ P) :
    ∃ E : Env, E.Matches (shortCurve a b) r := by
  obtain ⟨T,h⟩ := exists_fits hd
  let M := h.model
  let D := standard.curve (F:=ℚ) (smooth_char_zero hd)
  let i := algebraMap ℚ ℂ
  let s := (D.map M.curve i).comp (Steps.combine P)
  have inj : Function.Injective s :=
    (D.map_injective ..).comp (Steps.injective hP)
  have rat x : M.Rational (s x) := by
    intro g
    unfold s
    rw [AddMonoidHom.comp_apply]
    apply M.curve.ext (by simp)
    · rw [Model.curve_x,M.auto_x,← M.curve_x,D.x_map M.curve]
      exact map_ratCast ..
    · rw [Model.curve_y,M.auto_y,← M.curve_y,D.y_map M.curve]
      exact map_ratCast ..
  obtain ⟨E,ha,hb,rank,rad⟩ := Model.env hr one_ne_zero inj rat
  refine ⟨E, .inr ⟨rank.symm,rad⟩, E.cos_twist ?_ ?_⟩
  · rw [rad,one_pow,one_mul]; exact ha
  · rw [rad,one_pow,one_mul]; exact hb

lemma quarter {d : ℤ} (h : d = 1 + 16*a + 64*b) :
    On (d^2*a) (d^3*b) ((d:ℂ) / 4) ((d:ℂ)^2 / 8) := by
  unfold On
  have hc : (d:ℂ) = 1 + 16*a + 64*b := by exact_mod_cast h
  push_cast
  linear_combination (d:ℂ)^3 / 64 * hc

lemma deep {M : Model} {d : ℤ} (odd : ¬2 ∣ d)
    {P} (ne : P ≠ 0) (hx : M.T.x P = d/4) :
    ¬ IsOfFinAddOrder P := by
  intro ht
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  obtain ⟨e⟩ := nonempty_ringEquiv_Cp p
  have unit := (World.v_int_unit e d).mpr (by exact_mod_cast odd)
  have x := M.rho_x (.fin e) ne
  rw [hx, show (4:ℂ) = (p.val:ℂ)^2 by norm_num [p]] at x
  mist only [unit,x,M.rho_tors e ne ht,p.prop.one_lt]

lemma rank_zero (hd : 4*a^3 + 27*b^2 ≠ 0) :
    ∃ E : Env, E.Matches (shortCurve a b) 0 := by
  let d := 1 + 16*a + 64*b
  have odd : ¬2 ∣ d := by unfold d; omega
  have dn : d ≠ 0 := by omega
  have smooth : 4*(d^2*a)^3 + 27*(d^3*b)^2 ≠ 0 := by
    rw [discr_twist]; exact mul_ne_zero (pow_ne_zero _ dn) hd
  obtain ⟨T,h⟩ := exists_fits smooth
  let M := h.model
  obtain ⟨P,ne,hx,hy⟩ := M.curve.exists_pt (quarter (a:=a) (b:=b) (d:=d) rfl)
  rw [Model.curve_x] at hx
  rw [Model.curve_y] at hy
  have rp : M.Rational P := by
    intro g
    apply M.curve.ext (by simp)
    · rw [Model.curve_x,M.auto_x,hx,map_div₀,map_intCast,map_ofNat]
    · rw [Model.curve_y,M.auto_y,hy,map_div₀,map_pow,map_intCast,map_ofNat]
  let s : Steps 1 →+ Pt :=
    { toFun := fun x => x 0 • P
      map_zero' := zero_smul _ _
      map_add' := fun _ _ => add_smul .. }
  have inj : Function.Injective s := by
    intro x y e
    ext i
    rw [Subsingleton.elim i 0]
    exact (injective_zsmul_iff_not_isOfFinAddOrder.mpr (deep odd ne hx)) e
  have rat x : M.Rational (s x) := by
    intro g
    change M.auto g (x 0 • P) = _
    rw [map_zsmul,rp g]
    rfl
  obtain ⟨E,ha,hb,_,rad⟩ := Model.env (by decide) dn inj rat
  refine ⟨E, .inl rfl, E.cos_twist ?_ ?_⟩
  · rw [rad]; exact ha
  · rw [rad]; exact hb

end Existence

/-- The environment existence theorem. -/
theorem existence : Existence := by
  intro W hw
  obtain ⟨a,b,rfl⟩ : ∃ a b, W = shortCurve a b :=
    ⟨W.a₄,W.a₆, by ext <;> simp [shortCurve,hw.1,hw.2.1,hw.2.2.1]⟩
  have hd := hw.2.2.2
  rw [shortCurve_delta] at hd
  have nd := right_ne_zero_of_mul hd
  intro r P h
  rcases r.eq_zero_or_pos with rfl|hp
  · exact Existence.rank_zero nd
  · exact Existence.positive nd hp P h

end OAI.NumberTheory.RankCircuits.EC
