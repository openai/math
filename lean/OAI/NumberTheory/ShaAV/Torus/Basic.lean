module
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Torus torsion

We use real circle coordinates for interpolation and the finite grids.
-/

@[expose] public section
noncomputable section

namespace SAV

abbrev Torus (g : ℕ) := Fin (2 * g) → AddCircle (1 : ℝ)

namespace Torus

variable {g : ℕ}

theorem small_root (n : ℕ) (hn : 0 < n) (x : Torus g) :
    ∃ y : Torus g, n • y = x ∧ ‖y‖ < 1 / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  choose z hz he using fun i => AddCircle.eq_coe_Ico (x i)
  refine ⟨fun i => ↑(z i / n), ?_, ?_⟩
  · funext i
    rw [Pi.smul_apply, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hn'.ne', he]
  · rw [pi_norm_lt_iff (by positivity)]
    intro i
    refine QuotientAddGroup.norm_mk_le_norm.trans_lt ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hz i).1 hn'.le)]
    exact div_lt_div_of_pos_right (hz i).2 hn'

theorem dense_torsion (g : ℕ) (ℓ : ℕ) (h : 1 < ℓ) :
    Dense {x : Torus g | ∃ k : ℕ, (ℓ ^ k) • x = 0} := by
  apply Metric.dense_iff.mpr
  intro x r hr
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/r) (show 1 < (ℓ : ℝ) by exact_mod_cast h)
  have hp : 0 < ℓ ^ k := pow_pos (by omega) _
  obtain ⟨y,hy,hy'⟩ := small_root _ hp ((ℓ ^ k) • x)
  refine ⟨x - y, ?_, k, by rw [smul_sub, hy, sub_self]⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm, sub_sub_cancel]
  apply hy'.trans
  rw [div_lt_comm₀ (by positivity) hr, Nat.cast_pow]
  exact hk

variable {A : Type*} [AddCommGroup A]

theorem nsmul_surjective (e : A ≃+ Torus g) (n : ℕ) (hn : 0 < n) :
    Function.Surjective fun x : A => n • x := by
  intro x
  obtain ⟨y,hy,_⟩ := small_root n hn (e x)
  exact ⟨e.symm y, e.injective <| by rw [map_nsmul, e.apply_symm_apply, hy]⟩

theorem pos_iff (e : A ≃+ Torus g) : 0 < g ↔ Nontrivial A := by
  constructor
  · intro h
    haveI : Nonempty (Fin (2*g)) := Fin.pos_iff_nonempty.mp (by omega)
    haveI : Nontrivial (AddCircle (1 : ℝ)) := (ZMod.toAddCircle_injective 2).nontrivial
    exact e.symm.injective.nontrivial
  · intro h
    obtain ⟨x,y,hxy⟩ := exists_pair_ne A
    by_contra! hz
    exact hxy <| e.injective <| funext fun i => by have := i.isLt; omega

def torsionEquiv (e : A ≃+ Torus g) (n : ℕ) (hn : 0 < n) :
    ((nsmulAddMonoidHom (α := A) n).ker) ≃+ (Fin (2*g) → ZMod n) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  let f : (Fin (2*g) → ZMod n) →+ Torus g :=
    AddMonoidHom.pi fun i => ZMod.toAddCircle.comp (Pi.evalAddMonoidHom _ i)
  have hf z : n • f z = 0 := by
    have : n • z = 0 := by
      funext i
      simp [nsmul_eq_mul]
    rw [← map_nsmul, this, map_zero]
  refine AddEquiv.symm (AddEquiv.ofBijective
    ((e.symm.toAddMonoidHom.comp f).codRestrict _ ?_) ⟨?_,?_⟩)
  · intro z
    change n • e.symm (f z) = 0
    rw [← map_nsmul, hf, map_zero]
  · intro x y he
    have he' : f x = f y := e.symm.injective (congr_arg Subtype.val he)
    funext i
    exact ZMod.toAddCircle_injective _ (congr_fun he' i)
  · rintro ⟨x,hx⟩
    change n • x = 0 at hx
    have he : n • e x = 0 := by rw [← map_nsmul, hx, map_zero]
    choose z _ hz using fun i => (AddCircle.nsmul_eq_zero_iff hn (u := e x i)).mp (congr_fun he i)
    refine ⟨fun i => z i, Subtype.ext ?_⟩
    change e.symm (f _) = x
    rw [e.symm_apply_eq]
    funext i
    change ZMod.toAddCircle (z i : ZMod n) = _
    rw [ZMod.toAddCircle_natCast]
    simpa only [mul_one] using hz i

end Torus

end SAV
