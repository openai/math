module

public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# The local ring of convergent scalars

Paired with their standard part, for arbitrary filters. We use all panes of
a scene here, not just one picked by an ultrafilter.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics

variable {A : Type} {F : Filter A}

def stemRing (F : Filter A) : Subring (ℂ × Germ F ℂ) where
  carrier := {z | ∃ f : A → ℂ, Tendsto f F (𝓝 z.1) ∧ (f : Germ F ℂ) = z.2}
  zero_mem' := ⟨fun _ ↦ 0, tendsto_const_nhds, rfl⟩
  one_mem' := ⟨fun _ ↦ 1, tendsto_const_nhds, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    exact ⟨_, hf.add hg, congrArg₂ (· + ·) ef eg⟩
  neg_mem' := by
    rintro _ ⟨f,hf,ef⟩
    exact ⟨_, hf.neg, congrArg (-·) ef⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    exact ⟨_, hf.mul hg, congrArg₂ (· * ·) ef eg⟩

def Stem (F : Filter A) := ↥(stemRing F)

namespace Stem

instance : CommRing (Stem F) := inferInstanceAs (CommRing (stemRing F))

/-- Standard part. -/
def std : Stem F →+* ℂ where
  toFun z := z.1.1
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def germ : Stem F →+* Germ F ℂ where
  toFun z := z.1.2
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[ext] theorem ext {z w : Stem F} (h : std z = std w) (e : germ z = germ w) :
    z = w := Subtype.ext (Prod.ext h e)

def mk (f : A → ℂ) (x : ℂ) (hf : Tendsto f F (𝓝 x)) : Stem F :=
  ⟨(x, f), _, hf, rfl⟩

@[simp] theorem std_mk (f : A → ℂ) (x : ℂ) (hf) :
    std (mk f x (F := F) hf) = x := rfl

def constHom (F : Filter A) : ℂ →+* Stem F where
  toFun x := mk (fun _ ↦ x) x tendsto_const_nhds
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

instance : Algebra ℂ (Stem F) := (constHom F).toAlgebra

@[simp] theorem std_algebraMap (x : ℂ) :
    std (algebraMap ℂ (Stem F) x) = x := rfl


variable {z w : Stem F} {f g : A → ℂ}

def Rep (z : Stem F) (f : A → ℂ) : Prop := germ z = f

theorem rep_mk (f : A → ℂ) (x : ℂ) (hf : Tendsto f F (𝓝 x)) :
    (mk f x hf).Rep f := rfl

def seq (z : Stem F) : A → ℂ := z.2.choose

theorem rep (z : Stem F) : z.Rep z.seq := z.2.choose_spec.2.symm

theorem Rep.rep_iff (h : z.Rep f) : z.Rep g ↔ f =ᶠ[F] g := by
  unfold Rep at *
  rw [h, Germ.coe_eq]

theorem Rep.tendsto (h : z.Rep f) : Tendsto f F (𝓝 (std z)) :=
  z.2.choose_spec.1.congr' ((rep z).rep_iff.mp h)

theorem Rep.eq (h : z.Rep f) (h' : w.Rep g) (e : std z = std w)
    (hfg : f =ᶠ[F] g) : z = w :=
  ext e (((h.rep_iff).mpr hfg).trans (Eq.symm h'))

theorem rep_zero : (0 : Stem F).Rep (fun _ ↦ 0) := rfl

theorem rep_one : (1 : Stem F).Rep (fun _ ↦ 1) := rfl

theorem rep_algebraMap (x : ℂ) : (algebraMap ℂ (Stem F) x).Rep (fun _ ↦ x) := rfl

theorem Rep.add (h : z.Rep f) (h' : w.Rep g) : (z + w).Rep (fun a ↦ f a + g a) :=
  congrArg₂ (· + ·) h h'

theorem Rep.neg (h : z.Rep f) : (-z).Rep (fun a ↦ -f a) :=
  congrArg (-·) h

theorem Rep.sub (h : z.Rep f) (h' : w.Rep g) : (z - w).Rep (fun a ↦ f a - g a) :=
  congrArg₂ (· - ·) h h'

theorem Rep.mul (h : z.Rep f) (h' : w.Rep g) : (z * w).Rep (fun a ↦ f a * g a) :=
  congrArg₂ (· * ·) h h'

theorem rep_sum {ι : Type} [Fintype ι] {v : ι → Stem F} {g : ι → A → ℂ}
    (h : ∀ i, (v i).Rep (g i)) :
    (∑ i, v i).Rep (fun a ↦ ∑ i, g i a) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using (rep_zero (F := F))
  | insert i s hi ih => simpa [hi] using (h i).add ih

instance : Star (Stem F) where
  star z := mk _ _ (rep z).tendsto.star

@[simp] theorem std_star (z : Stem F) : std (star z) = star (std z) := rfl

theorem Rep.star (h : z.Rep f) : (star z).Rep (fun a ↦ star (f a)) :=
  (rep_mk _ _ (rep z).tendsto.star).rep_iff.mpr
    (((rep z).rep_iff).mp h |>.mono fun _ e ↦ congrArg Star.star e)

instance : StarRing (Stem F) where
  star_involutive z := (rep z).star.star.eq (rep z) (by simp)
    (Eventually.of_forall fun a ↦ star_star _)
  star_mul z w := ((rep z).mul (rep w)).star.eq ((rep w).star.mul (rep z).star)
    (by simp [mul_comm])
    (Eventually.of_forall fun _ ↦ star_mul _ _)
  star_add z w := ((rep z).add (rep w)).star.eq ((rep z).star.add (rep w).star) (by simp)
    (Eventually.of_forall fun _ ↦ star_add _ _)

theorem star_algebraMap (x : ℂ) :
    star (algebraMap ℂ (Stem F) x) = algebraMap ℂ (Stem F) (star x) :=
  (rep_algebraMap x).star.eq (rep_algebraMap _) rfl .rfl

instance : StarModule ℂ (Stem F) where
  star_smul r x := by rw [Algebra.smul_def, star_mul, mul_comm, star_algebraMap,
    Algebra.smul_def]

theorem isUnit_of_std_ne_zero {z : Stem F} (h : std z ≠ 0) : IsUnit z := by
  let hz := (rep z).tendsto.inv₀ h
  refine isUnit_iff_exists_inv.mpr ⟨mk _ _ hz, ?_⟩
  refine ((rep z).mul (rep_mk _ _ hz)).eq rep_one (by simp [h]) ?_
  exact ((rep z).tendsto.eventually_ne h).mono fun _ ↦ mul_inv_cancel₀

/-- Factor an infinitesimal array by a single infinitesimal. -/
theorem factor {ι : Type} [Fintype ι] {z : ι → Stem F} (h : ∀ i, std (z i) = 0) :
    ∃ t : Stem F, ∃ w : ι → Stem F, std t = 0 ∧ (∀ i, std (w i) = 0) ∧
      ∀ i, z i = t * w i := by
  let v (a : A) (i : ι) := (z i).seq a
  let t (a : A) : ℂ := Real.sqrt ‖v a‖
  have ts (a) : ‖t a‖ ^ 2 = ‖v a‖ := by simp [t]
  have hv : Tendsto v F (𝓝 0) := tendsto_pi_nhds.mpr
    (fun i ↦ by simpa [h] using (rep (z i)).tendsto)
  have ht : Tendsto t F (𝓝 0) := by simpa using hv.norm.sqrt.ofReal
  have hv0 (a) (h : t a = 0) : v a = 0 := norm_eq_zero.mp (by rw [← ts a, h]; simp)
  have hw (i) : Tendsto (fun a ↦ v a i / t a) F (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun a ↦ ‖t a‖)
    · refine .of_forall fun a ↦ ?_
      by_cases h : t a = 0
      · simp [h]
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr h), ← sq, ts]
      exact norm_le_pi_norm _ _
    · simpa using ht.norm
  refine ⟨mk _ _ ht, fun i ↦ mk _ _ (hw i), rfl, fun _ ↦ rfl, fun i ↦ ?_⟩
  refine (rep _).eq ((rep_mk _ _ ht).mul (rep_mk _ _ (hw i))) (by simp [h]) ?_
  apply Eventually.of_forall
  intro a
  change v a i = t a * (v a i / t a)
  by_cases h : t a = 0
  · rw [h, hv0 _ h, zero_mul]
    rfl
  · exact (mul_div_cancel₀ _ h).symm

end Stem
end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics
