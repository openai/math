module

public import OAI.NumberTheory.Transcendence.MixedTate.Plane.Spec
import OAI.NumberTheory.Transcendence.Groups.RSys.Rational

/-!
# Distinguishing Hodge projectors on planes

For each plane i write the Galois conjugates σ of its projector onto
the first Hodge line in an original eigenbasis as [[a,b],[c,d]].
Then both b,c are nonvanishing somewhere. Furthermore the values
dσ−aσ, cσ bτ taken together separate indices.
-/

@[expose] public noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate.Plane

open Groups

variable {ι : Type}

abbrev M := Matrix (Fin 2) (Fin 2) ℂ

abbrev GL2 := GL (Fin 2) ℂ

def swap : GL2 where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by simp [one_fin_two]
  inv_val := by simp [one_fin_two]

def diag (t : HT) : GL2 where
  val := !![t.1, 0; 0, t.2]
  inv := !![((t.1 : ℂ)⁻¹), 0; 0, ((t.2 : ℂ)⁻¹)]
  val_inv := by simp [one_fin_two]
  inv_val := by simp [one_fin_two]

def bar : GalC := Complex.conjAe.toRingEquiv

structure Frame (X : ι → HSys (Fin 2)) where
  C : ι → GL2
  real i : twist bar (C i) = C i * swap
  u : HT → HT
  surj : Function.Surjective u
  spec i t : (X i).T (u t) = C i * diag t * (C i)⁻¹

variable {X : ι → HSys (Fin 2)}

theorem Independent.frame (h : Independent X) : Nonempty (Frame X) := by
  obtain ⟨u,hu,h⟩ := h.planes
  suffices ∀ i, ∃ C : GL2, twist bar C = C * swap ∧
      ∀ t, (X i).T (u t) = C * diag t * C⁻¹ by
    choose C r s using this
    exact ⟨⟨C, r, u, hu, s⟩⟩
  intro i
  obtain ⟨v,v0,hv,hw⟩ := h i
  let A : M := of fun k j => ![v, star v] j k
  have a : IsUnit A := by
    rw [← linearIndependent_cols_iff_isUnit, linearIndependent_fin2]
    change star v ≠ 0 ∧ ∀ c : ℂ, c • star v ≠ v
    refine ⟨by simpa, fun c eq => ?_⟩
    have e := hv (-1,1)
    conv_lhs at e => rw [← eq]
    rw [mulVec_smul, hw] at e
    simp [eq] at e
    exact v0 (neg_eq_self.mp e.symm)
  refine ⟨a.unit, Units.ext ?_, fun t => (eq_mul_inv_iff_mul_eq).mpr (Units.ext ?_)⟩
  · ext k j
    change star (A k j) = (A * swap.val) k j
    fin_cases j <;> simp [Matrix.mul_apply, A, swap]
  · change ((X i).T (u t)).val * A = A * (diag t).val
    ext k j
    fin_cases j
    · change (((X i).T (u t)).val *ᵥ v) k = _
      rw [hv]
      simp [Matrix.mul_apply, A, diag, mul_comm]
    · change (((X i).T (u t)).val *ᵥ star v) k = _
      rw [hw]
      simp [Matrix.mul_apply, A, diag, mul_comm]

lemma twist_swap (σ : GalC) : twist σ swap = swap := by
  apply Units.ext
  ext i j
  change σ (swap i j) = _
  fin_cases i <;> fin_cases j <;> simp [swap]

namespace Frame

variable (F : Frame X)

def opposite : Frame X where
  C i := F.C i * swap
  real i := by rw [twist_mul, F.real, twist_swap]
  u t := F.u t.swap
  surj := F.surj.comp (Function.Involutive.surjective Prod.swap_swap)
  spec i t := by
    rw [F.spec, _root_.mul_inv_rev]
    have e : diag t.swap = swap * diag t * swap⁻¹ := Units.ext (by
      rw [show swap⁻¹ = swap from Units.ext rfl]
      simp [swap, diag])
    rw [e]
    simp only [mul_assoc]

/-- Projector at i in the original rational coordinates. -/
def pr (i : ι) : M :=
  (F.C i).val * !![1, 0; 0, 0] * ((F.C i)⁻¹).val

lemma action (i : ι) (t : HT) :
    ((X i).T (F.u t)).val =
      (t.2 : ℂ) • (1 : M) + ((t.1 : ℂ) - t.2) • F.pr i := by
  rw [F.spec, Units.val_mul, Units.val_mul]
  rw [show (diag t).val =
    (t.2 : ℂ) • (1 : M) + ((t.1 : ℂ) - t.2) • !![1, 0; 0, 0] by
      ext a b; fin_cases a <;> fin_cases b <;> simp [diag]]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, pr, mul_one, Units.mul_inv]

variable {i j : ι}

def intertwine (i j : ι) : Submodule ℂ M where
  carrier := {f | ∀ σ, f * twist σ (F.pr i) = twist σ (F.pr j) * f}
  zero_mem' _ := by simp
  add_mem' hf hg σ := by rw [add_mul, hf, hg, mul_add]
  smul_mem' c _ hf σ := by rw [smul_mul_assoc, hf, mul_smul_comm]

lemma hom_orig (h : Independent X) {f : M}
    (hf : f ∈ F.intertwine i j) (ne : f ≠ 0) :
    i = j ∧ ∃ c : ℂ, c • (1 : M) = f := by
  have hd : DefinedOver ℚ (SetLike.coe (F.intertwine i j)) := by
    intro τ _ g hg σ
    simpa only [twist_mul, twist_trans, twist_twist_symm] using
      congrArg (twist τ) (hg (σ.trans τ.symm))
  have aux (g : M) (hg : g ∈ F.intertwine i j) (hr : IsRationalPoint ℚ g) :
      g ≠ 0 → i = j ∧ ∃ c : ℂ, g = c • (1 : M) := by
    apply h.hom i j g hr
    rintro t
    obtain ⟨s,rfl⟩ := F.surj t
    have ep : g * F.pr i = F.pr j * g := hg (.refl _)
    simp only [F.action, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, ep]
  rw [← hd.span_rat_matrix] at hf
  constructor
  · by_contra hne
    apply ne
    change f ∈ (⊥ : Submodule ℂ M)
    refine Submodule.span_le.mpr ?_ hf
    rintro g ⟨hg,hr⟩
    exact show g = 0 from by_contra fun en => hne (aux g hg hr en).1
  · apply Submodule.mem_span_singleton.mp
    refine Submodule.span_le.mpr ?_ hf
    rintro g ⟨hg,hr⟩
    by_cases hz : g = 0
    · rw [hz]; exact zero_mem _
    · obtain ⟨_, c, rfl⟩ := aux g hg hr hz
      exact Submodule.mem_span_singleton.mpr ⟨c,rfl⟩

/-- Conjugate projectors in eigenbasis. -/
def H (σ : GalC) (i : ι) : M :=
  ((F.C i)⁻¹).val * twist σ (F.pr i) * (F.C i).val

lemma hom (h : Independent X) {f : M}
    (hf : ∀ σ, f * F.H σ i = F.H σ j * f) (ne : f ≠ 0) :
    i = j ∧ ∃ c : ℂ, f = c • 1 := by
  let g := (F.C j).val * f * ((F.C i)⁻¹).val
  have eq : ((F.C j)⁻¹).val * g * (F.C i).val = f := by
    simp [g, mul_assoc]
  have hg : g ∈ F.intertwine i j := by
    intro σ
    simpa [g, H, mul_assoc] using
      congrArg (fun x => (F.C j).val * x * ((F.C i)⁻¹).val) (hf σ)
  obtain ⟨rfl,c,hc⟩ := F.hom_orig h hg (fun ez => ne (by rw [← eq, ez, mul_zero, zero_mul]))
  exact ⟨rfl,c,by rw [← eq, ← hc]; simp⟩

lemma trace (σ : GalC) (i : ι) :
    F.H σ i 0 0 + F.H σ i 1 1 = 1 := by
  have hp : F.pr i 0 0 + F.pr i 1 1 = 1 := by
    rw [← Matrix.trace_fin_two, pr, trace_mul_cycle, Units.inv_mul]
    simp
  rw [← Matrix.trace_fin_two, H, trace_mul_cycle, Units.mul_inv, one_mul, Matrix.trace_fin_two]
  change σ (F.pr i 0 0) + σ (F.pr i 1 1) = 1
  rw [← map_add, hp, map_one]

def b (σ : GalC) (i : ι) := F.H σ i 0 1
def c (σ : GalC) (i : ι) := F.H σ i 1 0
def w (σ : GalC) (i : ι) := F.H σ i 1 1 - F.H σ i 0 0

lemma real_H (σ : GalC) (i : ι) :
    twist bar (F.H σ i) = swap.val * F.H (σ.trans bar) i * swap.val := by
  unfold H
  simp only [twist_mul, show ∀ x : GL2, twist bar x.val = (twist bar x).val from fun _ => rfl, twist_inv, F.real, twist_trans,
    _root_.mul_inv_rev, show swap⁻¹ = swap from Units.ext rfl, Units.val_mul, mul_assoc]

lemma exists_b (h : Independent X) (i : ι) : ∃ σ, F.b σ i ≠ 0 := by
  by_contra! hn
  unfold b at hn
  let f : M := !![1,0; 0,0]
  have hf (σ : GalC) : f * F.H σ i = F.H σ i * f := by
    have hc : F.H σ i 1 0 = 0 := by
      apply bar.injective
      change twist bar (F.H σ i) 1 0 = _
      simp only [real_H, Matrix.mul_apply]
      simp [swap, hn]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [f, Matrix.mul_apply, hn, hc]
  have ne : f ≠ 0 := fun e => one_ne_zero (congrArg (fun g : M => g 0 0) e)
  obtain ⟨_, c, e⟩ := F.hom h hf ne
  have ec : c = 0 := by simpa [f] using congrArg (fun g : M => g 1 1) e.symm
  exact ne (by rw [e, ec, zero_smul])

lemma exists_c (h : Independent X) (i : ι) : ∃ σ, F.c σ i ≠ 0 := by
  obtain ⟨σ,hσ⟩ := F.exists_b h i
  refine ⟨σ.trans bar, ?_⟩
  have : twist bar (F.H σ i) 0 1 ≠ 0 := (map_ne_zero bar).mpr hσ
  simp only [real_H, Matrix.mul_apply] at this
  simpa [swap, c] using this

lemma separates (h : Independent X)
    (hw : ∀ σ, F.w σ i = F.w σ j)
    (hm : ∀ σ τ, F.c σ i * F.b τ i = F.c σ j * F.b τ j) : i = j := by
  obtain ⟨μ,hμ⟩ := F.exists_c h i
  let f : M := !![F.c μ i, 0; 0, F.c μ j]
  have ne : f ≠ 0 := fun e => hμ (congrArg (fun g : M => g 0 0) e)
  refine (F.hom h (i := i) (j := j) ?_ ne).1
  intro σ
  ext x y
  unfold w at hw
  fin_cases x <;> fin_cases y <;> simp [Matrix.mul_apply, f]
  · rw [mul_comm, show F.H σ i 0 0 = F.H σ j 0 0 by
      linear_combination (F.trace σ i - F.trace σ j - hw σ) / 2]
  · rw [mul_comm (F.H σ j 0 1)]
    exact hm μ σ
  · change F.c μ j * F.c σ i = F.c σ j * F.c μ i
    obtain ⟨τ,hτ⟩ := F.exists_b h i
    apply mul_right_cancel₀ hτ
    rw [mul_assoc, hm, mul_assoc (F.c σ j), hm, mul_left_comm]
  · rw [mul_comm, show F.H σ i 1 1 = F.H σ j 1 1 by
      linear_combination (F.trace σ i - F.trace σ j + hw σ) / 2]

end Frame
end OAI.NumberTheory.Transcendence.MixedTate.Plane
