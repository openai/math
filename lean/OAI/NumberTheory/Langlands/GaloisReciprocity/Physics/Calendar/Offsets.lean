module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar.Echo

/-!
# Semantic offset dictionary

An expansion realizes a marker with Stem coefficients. With the exact
scalar factors in dictionary validity, this also makes low-high
composites act by the exact inner products on marker space. Single
hits differ from the intended marker only by an overall Stem factor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar

open EN Probability.Langlands.Cov Noise Fwd Stem

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {s : Setup E K} {υ I : Type} [Fintype υ]
  (c : Calendar s υ I)


open _root_.Filter
open scoped Topology InnerProductSpace

variable {c} {n : ℕ}

def sided (b : Ori) (z : c.J) : c.J :=
  match b with
  | .low => star z
  | .high => z

@[simp] theorem sided_sided (b : Ori) (z : c.J) :
    sided b (sided b z) = z := by cases b <;> simp [sided]

@[simp] theorem sided_one (b : Ori) : sided b (1 : c.J) = 1 := by
  cases b <;> simp [sided]

@[simp] theorem std_sided (b : Ori) (z : c.J) :
    std (sided b z) = orient b (std z) := by cases b <;> rfl

section
variable [Fact c.Valid] [Thermal]

theorem Expansion.utters {r : c.Row} {R : c.Keys (Fin n)}
    {γ : c.Pane → Fin n → ℂ} (h : c.Expansion r R γ)
    (b : Ori) (m : c.Mark (Fin n))
    (hm : ∀ j, (sided b (m j)).Rep (fun a ↦ γ a j)) : c.Utters R b r m := by

  let P (a : c.Pane) (f : Fin n → E) :=
    (∀ j, (c.d a.1).Modest (f j) ∧ s.σ (f j) = γ a j) ∧
    r a = ∑ j, (c.d a.1).red (f j) • R j a
  let f a := Classical.epsilon (P a)
  have hf : ∀ᶠ a in c.all, P a (f a) :=
    (show ∀ᶠ a in c.all, ∃ f, P a f from h).mono fun _ ha ↦ Classical.epsilon_spec ha
  let z (j) : c.Scalar := fun a ↦ (c.d a.1).red (f a j)
  have hp : c.Plays r R z := hf.mono fun _ ha ↦ ha.2
  have ht j : c.Tuned (z j) (sided b (m j)) := by
    filter_upwards [hf, (hm j).rep_iff.mp (rep _)] with a ha he
    exact ⟨_, (ha.1 j).1, rfl, (ha.1 j).2.trans he⟩
  cases b
  · exact c.listen_plays R r z hp m ht
  · exact c.speak_plays R r z hp m ht

theorem Expansion.offset {r : c.Row} {R : c.Keys (Fin n)}
    {γ : c.Pane → Fin n → ℂ} (h : c.Expansion r R γ)
    (b : Ori) {v : Fin n → ℂ}
    (hv : ∀ j, Tendsto (fun a ↦ γ a j) c.all (𝓝 (orient b (v j)))) :
    ∃ m, c.Utters R b r m ∧ ∀ j, std (m j) = v j := by
  refine ⟨fun j ↦ sided b (Stem.mk _ _ (hv j)), h.utters b _ ?_, fun j ↦ ?_⟩
  · intro j
    rw [sided_sided]
    exact rep_mk ..

  · rw [std_sided, std_mk]
    cases b <;> simp [orient]

theorem utters_self (R : c.Keys (Fin n)) (b : Ori) (j : Fin n) :
    c.Utters R b (R j) (Pi.single j 1) := by
  cases b
  · exact AddMonoidHom.ext (c.listen_single R j)
  · exact AddMonoidHom.ext (c.speak_single R j)

end

namespace Dictionary.Valid

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {d : c.Dictionary V n} (hd : d.Valid)

def factor (b : Ori) (j : Fin n) : c.J := Stem.mk _ _ (hd.tends b j)

def correction (b : Ori) (j : Fin n) : c.J :=
  Stem.mk (fun a ↦ (d.factor b j a)⁻¹) 1 (by simpa using (hd.tends b j).inv₀ one_ne_zero)

theorem cancel (b : Ori) (j : Fin n) :
    hd.correction b j * hd.factor b j = 1 := by
  have hf : (hd.factor b j).Rep _ := rep_mk ..
  have hg : (hd.correction b j).Rep _ := rep_mk ..
  refine (hg.mul hf).eq rep_one (by simp [correction,factor]) ?_
  filter_upwards [(hd.tends b j).eventually (eventually_ne_nhds one_ne_zero)] with a ha
  exact inv_mul_cancel₀ ha

def marker (b : Ori) : V →ₗ[ℂ] c.Mark (Fin n) where
  toFun v j := algebraMap ℂ c.J (d.basis.repr v j) * sided b (hd.correction b j)
  map_add' _ _ := by funext j; simp [add_mul]
  map_smul' _ _ := by funext j; simp [Algebra.smul_def, mul_assoc]

theorem marker_apply (b : Ori) (v : V) (j : Fin n) :
    hd.marker b v j = algebraMap ℂ c.J (d.basis.repr v j) * sided b (hd.correction b j) :=
  rfl

theorem std_marker (b : Ori) (v : V) (j : Fin n) :
    std (hd.marker b v j) = d.basis.repr v j := by
  cases b <;> simp [marker_apply, correction, orient]

variable [Fact c.Valid] [Thermal]

theorem hit {b : Ori} {r : c.Row} {v : V} (h : d.Hit b r v) :
    ∃ a : c.J, std a = 1 ∧ c.Utters (d.row b) b r (a • hd.marker b v) := by
  obtain ⟨z,hz,he⟩ := h
  refine ⟨sided b (Stem.mk _ _ hz), ?_, he.utters b _ (fun j ↦ ?_)⟩
  · cases b <;> simp [orient]
  · rw [Pi.smul_apply, smul_eq_mul, marker_apply]
    have hm (x y : c.J) : sided b (x * y) = sided b x * sided b y := by
      cases b <;> simp [sided]
    have hc (u : ℂ) : sided b (algebraMap ℂ c.J u) = algebraMap ℂ c.J (orient b u) := by
      cases b
      · exact star_algebraMap u
      · rfl
    rw [hm,hm,sided_sided,sided_sided,hc,← mul_assoc]
    simp only [div_eq_mul_inv]
    exact ((rep_mk ..).mul (rep_algebraMap _)).mul (rep_mk ..)


theorem dual (v w : V) (t : c.Atom) :
    c.listen (d.row .low) (hd.marker .low v)
      (c.speak (d.row .high) (hd.marker .high w) t) =
        (algebraMap ℂ c.J ⟪v, w⟫_ℂ) • t := by
  let z j k := hd.factor .low j * hd.factor .high k *
    algebraMap ℂ c.J ⟪d.basis j, d.basis k⟫_ℂ
  rw [c.listen_speak _ _ _ _ z]
  · congr 1
    conv_rhs => rw [← d.basis.sum_repr v, ← d.basis.sum_repr w]
    rw [sum_inner]
    simp only [inner_sum]
    simp only [ inner_smul_left, inner_smul_right, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [z, marker_apply, sided, star_mul, star_star, star_algebraMap, Complex.star_def]
    conv_rhs =>
      rw [← one_mul (_ * _), ← hd.cancel .low j, ← one_mul (_ * _ * _), ← hd.cancel .high k]
    ring
  · intro j k
    have hz : (z j k).Rep _ := ((rep_mk ..).mul (rep_mk ..)).mul (rep_algebraMap _)
    filter_upwards [hd.gram j k, hz.rep_iff.mp (rep _)] with a ha he
    obtain ⟨x,hx,hσ,hr⟩ := ha
    exact ⟨x,hx,hr.symm,hσ.trans he⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar.Dictionary.Valid
