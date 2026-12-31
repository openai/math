module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice.Audience
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.WarpTransfer

/-!
# Short tests: a harbor at intermediate mesh

For a wide short game, choose a pair whose rational trials admit also
a warped intermediate trial for the coarse message. Constructed with
an auxiliary rounding to intermediate mesh before choosing the pair.
Mesh much larger than τ; the inner shifts are therefore small even
in pulled-back mesh units.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice

open EN

open Canvas Budget

variable {ι B : Type} [Fintype ι] {d : Budget} {F C : Lab finiteKit}

variable [AddCommGroup B]
  {H : Geo finiteKit} {D : ALab finiteKit} {w T : ℝ}
  {s : Job ι B d F C}

/-- Intermediate stage (before its message is specified). -/
structure Harbor (g : Game s H D w T) (p : Pair s) where
  fit : p.Fit g
  mid : Stage ι B
  j : Mark ι B D
  valid : j.Valid
  ground : j.J ≤ grid (mid.b.mesh s.c.σ) B
  models : mid.a.Models j.J0 (grid (mid.b.mesh s.c.σ) B)
  L : V ι ≃ₗ[ℝ] V ι
  eq : j.push L (.refl B) = p.mark g
  atlas : Atlas s.c.σ L mid.b p.cb
  inside : atlas.InCell
  gentle : Gentle s.c.σ L mid.b d.δ
  ratio (i) : s.τ ≤ (2 * d.δ) * mid.b.mesh s.c.σ i

namespace Harbor

open _root_.Filter

private lemma ceil {x : ℝ} (h : 0 < x) (u : x ≤ 1) :
    ∃ n : ℕ+, 1 ≤ x * n.val ∧ x * n.val ≤ 2 := by
  refine ⟨⟨⌈x⁻¹⌉₊, by positivity⟩, ?_, ?_⟩
  · simpa [h.ne'] using mul_le_mul_of_nonneg_left (Nat.le_ceil x⁻¹) h.le
  · have := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (inv_nonneg.mpr h.le)).le h.le
    rw [mul_add, mul_inv_cancel₀ h.ne'] at this
    exact this.trans (by linarith)

omit [AddCommGroup B] in
private lemma sizes (s : Job ι B d F C) :
    ∃ b : Box ι, b.Good d.δ ∧
      (∀ i, d.δ * (b i).bins.val ≤ 2) ∧
      (∀ i, b.mesh s.c.σ i ≤ d.δ ^ 3 * s.c.σ i) ∧
      (∀ i, s.τ ≤ (2 * d.δ) * b.mesh s.c.σ i) := by
  have hp := d.δ_pos
  obtain ⟨k, k₁, k₂⟩ := ceil hp d.δ_le
  obtain ⟨n, n₁, n₂⟩ := ceil (pow_pos hp 3) (pow_le_one₀ hp.le d.δ_le)
  refine ⟨box ι ⟨k, n⟩, fun _ => ⟨k₁, n₁.trans ?_⟩, fun _ => k₂, ?_, ?_⟩
  · gcongr; exact pow_le_of_le_one hp.le d.δ_le (by decide)
  · rw [s.setup.coarse]
    intro _
    change s.σ / n.val ≤ d.δ ^ 3 * s.σ
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left n₁ s.σ_pos.le]
  · rw [s.setup.coarse]
    intro i
    refine s.setup.mesh_le.trans ?_
    change _ ≤ (2 * d.δ) * (s.σ / n.val)
    rw [← d.δ_four, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left n₂ (mul_nonneg hp.le s.σ_pos.le)
    linarith only [h]

private lemma gentle_of {b : Box ι} {σ : V ι} {K R : V ι ≃ₗ[ℝ] V ι} {δ : ℝ}
    (pos : Vpos σ) (hp : 0 < δ) (hu : δ ≤ 1)

    (good : b.Good δ) (side:∀ i, δ * (b i).bins.val ≤ 2)
    (k : NearId σ K (δ ^ 2 / 8)) (r : NearId σ R (δ ^ 2 / 8)) :
    Gentle σ (K.symm.trans R) b δ := by
  have sq : δ ^ 2 ≤ δ := by nlinarith
  have half : δ ^ 2 / 8 ≤ 1 / 2 := by linarith
  have near : NearId σ (K.symm.trans R) (δ ^ 2 / 2) :=
    ((k.symm (by positivity) half).trans r (by positivity)).mono (by
      nlinarith [mul_le_mul_of_nonneg_left half (sq_nonneg δ)])
  refine ⟨hp.le, hu, good, near.mono (by linarith),
    (near.symm (by positivity) (by linarith)).mono (by linarith), ?_⟩
  intro x
  have bd : ‖scaled σ (b.point σ x)‖ ≤ 2 / δ := by
    apply (b.point_inside pos x).scaled_le pos (by positivity)
    intro i
    change (b i).bins.val * σ i ≤ _
    refine mul_le_mul_of_nonneg_right ?_ (pos i).le
    rw [le_div_iff₀' hp]
    exact side i
  refine (near _).trans ((mul_le_mul_of_nonneg_left bd (by positivity)).trans ?_)
  field_simp
  nlinarith

variable [Subsingleton B] [RayAPI] [RealAPI] [ReadAPI]

lemma available (g : Game s H D w T) (ht : 0 < T)
    (wide : Wide g.J.J s.c.σ 1) (small : d.L * d.δ ≤ 1 / 8) :
    ∃ p : Pair s, Nonempty (Harbor g p) := by
  obtain ⟨b, good, side, mesh, ratio⟩ := sizes s
  have hp := d.δ_pos
  have hu := d.δ_le
  have pos := g.active.coarse.msg.pos
  have rnd : Nat.card ι * (d.δ ^ 3) * 1 ≤ d.δ ^ 2 / 8 := by
    rw [mul_one, pow_succ', ← mul_assoc]
    refine ((mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right s.setup.dim hp.le).trans small)
      (sq_nonneg d.δ))).trans ?_
    apply le_of_eq; ring
  obtain ⟨K, k, ground⟩ := wide.round_grid pos (b.mesh_pos pos) (by positivity) mesh rnd
    (by nlinarith)
  obtain ⟨R, r, pairs⟩ := Audience.abundance g ht (show 0 < d.δ ^ 2 / 8 by positivity)
  let j := g.J.push K (.refl B)
  let L := K.symm.trans R
  have push {p : Pair s} (e : p.change = R) : j.push L (.refl B) = p.mark g := by
    unfold j L Pair.mark
    rw [← Mark.push_trans, e]
    rw [show K.trans (K.symm.trans R)=R by ext; simp]; rfl
  have valid : j.Valid := g.active.coarse.mark.push ..
  obtain ⟨a, modl⟩ := valid.exists_models (b.mesh_pos pos) ground
  have := valid.lattice

  have tile : ∀ᶠ k in abundant, ∀ᶠ n in abundant, Tiling s.c.σ L b (homBox ι k n) := by
    obtain ⟨_, h⟩ := pairs.exists
    obtain ⟨_, p, f, e, _⟩ := h.exists
    have fine : j.J.push L (.refl B) ≤ grid (p.cb.mesh s.c.σ) B := by
      rw [← Mark.push_J, push e]
      exact f.c_valid.covers.le
    exact ev_tiling_pair pos (show j.J ≤ _ from ground) fine
  obtain ⟨k', h, t⟩ := (pairs.and tile).exists
  obtain ⟨_, ⟨p, f, e, c⟩, t⟩ := (h.and t).exists
  rw [← c] at t
  obtain ⟨atlas, i⟩ := t.exists_atlas
  exact ⟨p, ⟨{
    fit := f
    mid := ⟨a, b⟩
    j := j
    valid := valid
    ground := ground
    models := modl
    L := L
    eq := push e
    atlas := atlas
    inside := i
    gentle := gentle_of pos hp hu good side k r
    ratio := ratio
  }⟩⟩

end Harbor
end OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice
