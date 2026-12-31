module

public import OAI.NumberTheory.Langlands.Near.Twist

/-!
# Raw samples

Before extending scalars to analytic and verifying boundedness.
We show boundedness by deck products.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open NearDisc

/-- Raw disc samples. -/
structure Raw (p : ℕ) [Fact p.Prime] (H : Type) [Group H] [TopologicalSpace H] where
  T : Subring (D p × H → Cp p)
  move (k : H) {f} : f ∈ T → (fun t => f (t.1,t.2*k)) ∈ T
  sep (x : D p) {h k : H} : h ≠ k → ∃ f ∈ T, f (x,h) ≠ f (x,k)
  smooth {f} : f ∈ T →
    ∃ U : Levels H, ∀ x h k, code U h = code U k → f (x,h) = f (x,k)
  desc {a : D p → Cp p} : (fun t => a t.1) ∈ T →
    ∃ b ∈ analytic p, (b : D p → Cp p) = a

variable {p : ℕ} [Fact p.Prime]
variable {H : Type} [Group H] [TopologicalSpace H]

namespace Raw

open scoped NNReal

/-- A finite set of scaled products controls all the values. -/
lemma product_trick {I : Type} [Fintype I] (z : I → Cp p) :
    ∃ i : Fin (Fintype.card I + 1), ∀ j, ‖z j‖₊ ≤
      ‖∏ k, (1 + (p : Cp p) ^ i.val * z k)‖₊ / ‖(p : Cp p)‖₊ ^ i.val := by
  have lo : 0 < ‖(p : Cp p)‖₊ :=
    nnnorm_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hi : ‖(p : Cp p)‖₊ < 1 := by
    change ‖(p : Cp p)‖ < 1
    rw [← map_natCast (algebraMap ℚ_[p] (Cp p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  obtain ⟨i, h⟩ : ∃ i : Fin (Fintype.card I + 1),
      ∀ k, ‖(p : Cp p)‖₊ ^ i.val * ‖z k‖₊ ≠ 1 := by
    by_contra! no
    choose k hk using no
    obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt k (by simp)
    apply ne
    apply Fin.ext
    apply (pow_right_strictAnti₀ lo hi).injective
    have nz : ‖z (k i)‖₊ ≠ 0 := right_ne_zero_of_mul (by rw [hk i]; exact one_ne_zero)
    exact mul_right_cancel₀ nz (by rw [hk i,e,hk j])
  have value (k) : ‖1 + (p : Cp p) ^ i.val * z k‖₊ =
      max 1 (‖(p : Cp p)‖₊ ^ i.val * ‖z k‖₊) := by
    rw [IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm]
    · simp
    · simpa using (h k).symm
  refine ⟨i, fun j => ?_⟩
  rw [le_div_iff₀' (pow_pos lo _), nnnorm_prod]
  simp only [value]
  apply (le_max_right 1 _).trans
  apply Finset.single_le_prod _ (Finset.mem_univ j)
  exact fun _ _ => le_max_left ..

variable [IsTopologicalGroup H] [CompactSpace H] (S : Raw p H)

/-- Boundedness is automatic: product of translates of
each 1 + p^i * f descends to analytic scalars. -/
lemma bounded {f} (hf : f ∈ S.T) : ∃ C, ∀ t, ‖f t‖ ≤ C := by
  obtain ⟨U,u⟩ := S.smooth hf
  let g (i : ℕ) (x : D p) :=
    ∏ k : Cell U, (1 + (p : Cp p) ^ i * f (x,rep U k))
  have gd (i) : ∃ b ∈ analytic p, (b : D p → Cp p) = g i := by
    apply S.desc
    let F (k : Cell U) : D p × H → Cp p :=
      1 + (p : D p × H → Cp p) ^ i * (fun t : D p × H => f (t.1,t.2 * rep U k))
    have mem (k) : F k ∈ S.T :=
      S.T.add_mem S.T.one_mem (S.T.mul_mem (S.T.pow_mem (natCast_mem S.T _) _) (S.move _ hf))
    have e : (∏ k, F k) = fun t => g i t.1 := by
      funext t
      simp only [Finset.prod_apply, F, Pi.add_apply, Pi.one_apply, Pi.mul_apply,
        Pi.pow_apply, Pi.natCast_apply, g]
      apply Fintype.prod_equiv (Equiv.mulLeft (code U t.2))
      intro k
      congr 2
      apply u
      simp
    rw [← e]
    exact S.T.prod_mem fun _ _ => mem _

  choose b _ eb using gd
  obtain ⟨C,hC⟩ := Finite.exists_le (fun i : Fin (Fintype.card (Cell U) + 1) =>
    ‖b i.val‖₊ / ‖(p : Cp p)‖₊ ^ i.val)
  refine ⟨C, ?_⟩
  rintro ⟨x,k⟩
  change ‖f (x,k)‖₊ ≤ C
  obtain ⟨i,h⟩ := product_trick (fun c => f (x,rep U c))
  rw [u x k (rep U (code U k)) (by simp)]
  apply (h (code U k)).trans
  refine le_trans ?_ (hC i)
  apply div_le_div_of_nonneg_right _ (by positivity)
  change ‖g i.val x‖ ≤ ‖b i.val‖
  rw [← eb]
  exact Row.le ..

def ring : Subring (Column (D p) H (Cp p)) where
  carrier := {f | (f : D p × H → Cp p) ∈ S.T}
  add_mem' := S.T.add_mem
  mul_mem' := S.T.mul_mem
  one_mem' := S.T.one_mem
  zero_mem' := S.T.zero_mem
  neg_mem' := S.T.neg_mem

def samples : DiskSamples p H :=
  Samples.generate (analytic p) S.ring
    (fun k _ hf => S.move k hf)
    (by
      intro f hf
      obtain ⟨U,u⟩ := S.smooth hf
      refine ⟨U, fun k hk => ?_⟩
      ext ⟨x,h⟩
      rw [deck_apply]
      apply u
      rw [map_mul, (code_one ..).mpr hk, mul_one])
    (by
      intro x h k ne
      obtain ⟨f,hf,e⟩ := S.sep x ne
      obtain ⟨_,b⟩ := S.bounded hf
      exact ⟨Row.of f b,hf,e⟩)
    (by
      intro f hf
      obtain ⟨b,hb,e⟩ := S.desc (a := f) hf
      exact (DFunLike.coe_injective e) ▸ hb)

/-- If raw samples are stable, the generated samples are too. -/
lemma stable (g : Gp p) (m : D p → H → H)
    (h : ∀ f ∈ S.T, (fun t => g⁻¹ • f (g • t.1, m t.1 t.2)) ∈ S.T)
    {f} (hf : f ∈ S.samples.A) :
    twistRow g (fun t => (g • t.1, m t.1 t.2)) f ∈ S.samples.A := by
  change Samples.Mix (analytic p) S.ring f at hf
  induction hf with
  | atom ha hf =>
    rw [map_mul]
    exact Samples.Mix.atom (analytic_twist g ha) (show twistRow g _ _ ∈ S.ring from h _ hf)
  | add _ _ i j => rw [map_add]; exact S.samples.A.add_mem i j

end Raw
