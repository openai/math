module

public import OAI.NumberTheory.Langlands.Harmonic.CohomUnary
public import OAI.NumberTheory.Langlands.Arena.Power
public import OAI.NumberTheory.Langlands.FundamentalCurve.Context

/-!
# The Künneth ring model and its substitutions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open Arena FundamentalCurve Context CategoryTheory

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)

/-- Künneth model `R₀` in §23. In particular:
`H.R 1` is `H.unary`, and
`H.R 2` is `H.unary.tensor H.unary`. -/
abbrev R (n : ℕ) := H.unary.pow n

lemma height_R (n) : (H.R n).gr.height = n * 2 := height_pow _

variable {n : ℕ}

/-- Form at a leg. -/
def formR (i : Fin n) : H →L[ℂ] H.R n :=
  (H.unary.leg i).L.comp H.q.form

/-- Orientation at a leg. -/
def e (i : Fin n) : H.R n := H.unary.leg i H.ornt

lemma formR_apply (i : Fin n) (u) : H.formR i u = H.unary.leg i (H.q.form u) := rfl

lemma homog_formR (i : Fin n) (u) : (H.R n).gr.Homog 1 (H.formR i u) :=
  (H.unary.leg i).homog (H.q.homog_form _)

lemma homog_e (i : Fin n) : (H.R n).gr.Homog 2 (H.e i) :=
  (H.unary.leg i).homog H.homog_ornt

lemma formR_mul (i : Fin n) (u v) :
    H.formR i u * H.formR i v = H.quat.omega u v • H.e i := by
  rw [formR_apply,formR_apply, ← map_mul,form_mul_form,map_smul]; rfl


section

variable {l m : ℕ}

/-- Substitution on the model. -/
def pullR (s : free (TimeGroup K) m ⟶ free (TimeGroup K) n) :
    (H.R n).Hom (H.R m) :=
  fromPow (fun i => (H.unary.leg (s.label i).leg).comp (H.unaryPull (s.label i).z))

variable (s : free (TimeGroup K) m ⟶ free (TimeGroup K) n)

@[simp] lemma pullR_leg (i : Fin n) (x) :
    H.pullR s (H.unary.leg i x) =
      H.unary.leg (s.label i).leg (H.unaryPull (s.label i).z x) :=
  fromPow_leg ..

@[simp] lemma pullR_id (m) :
    H.pullR (𝟙 (free _ m)) = SHom.id _ := by
  apply pow_ext; intro i x; simp

lemma pullR_comp (t : free (TimeGroup K) l ⟶ free (TimeGroup K) m) :
    H.pullR (t ≫ s) = (H.pullR t).comp (H.pullR s) := by
  apply pow_ext; intro i x; simp [unaryPull_mul]

lemma pullR_form (i : Fin n) (v) :
    H.pullR s (H.formR i v) =
      H.formR (s.label i).leg (H.pull (s.label i).z v) := by simp [formR_apply]

lemma pullR_e (i : Fin n) :
    H.pullR s (H.e i) =
      (TimeGroup.scale (s.label i).z : ℂ) • H.e (s.label i).leg := by
  rw [e,e,pullR_leg, unaryPull_ornt,map_smul]

lemma pullR_one (i : Label (free (TimeGroup K) m)) (x : H.unary) :
    H.pullR i.toOne x = H.unary.leg i.leg (H.unaryPull i.z x) :=
  H.pullR_leg i.toOne 0 x


lemma pullR_coord (i : Fin m) (x : H.unary) :
    H.pullR (coord (free (TimeGroup K) m) i).toOne x = H.unary.leg i x := by
  rw [pullR_one,leg_coord,z_coord,unaryPull_one]; rfl

lemma pullR_box (s : free (TimeGroup K) m ⟶ free (TimeGroup K) 2) (x y : H.unary) :
    H.pullR s (box x y) =
      H.unary.leg (s.label 0).leg (H.unaryPull (s.label 0).z x) *
        H.unary.leg (s.label 1).leg (H.unaryPull (s.label 1).z y) := by
  rw [← pullR_leg, ← pullR_leg, ← map_mul]
  exact congrArg (H.pullR s) (left_right x y).symm

lemma pullR_reindex (f : Fin n → Fin m) :
    H.pullR (toFree (fun i => coord (free (TimeGroup K) m) (f i))) = H.unary.reindex f := by
  apply pow_ext; intro i x; simp

end

/-- Signed real structure. -/
def jR (n : ℕ) : SHom (starRingEnd ℂ) (H.R n) (H.R n) :=
  powMap (fun _ => H.unaryJ)

@[simp] lemma jR_leg (i : Fin n) (x) :
    H.jR n (H.unary.leg i x) = H.unary.leg i (H.unaryJ x) :=
  powMap_leg ..

lemma jR_one : H.jR 1 = H.unaryJ := powMap_one ..

lemma jR_sq (x : H.R n) :
    H.jR n (H.jR n x) = (H.R n).gr.scale (-1) x := by
  have : (H.jR n).comp (H.jR n) = (H.R n).spin (-1) := by
    apply pow_ext
    intro i x
    rw [SHom.comp_apply,jR_leg,jR_leg,unaryJ_sq,spin_apply,(H.unary.leg i).scale]
  exact DFunLike.congr_fun this x

lemma jR_pull {m} (s : free (TimeGroup K) m ⟶ free (TimeGroup K) n) (x) :
    H.jR m (H.pullR s x) = H.pullR s (H.jR n x) := by
  have : (H.jR m).comp (H.pullR s) = (H.pullR s).comp (H.jR n) := by
    apply pow_ext; intro i x; simp [unaryJ_pull]
  exact DFunLike.congr_fun this x

lemma R_ext [Nontrivial H] {A : Arena} {σ : ℂ →+* ℂ}
    {f g : SHom σ (H.R n) A}
    (h : ∀ (i : Fin n) v, f (H.formR i v) = g (H.formR i v)) :
    f = g := by
  apply pow_ext
  intro i
  have : f.comp (H.unary.leg i) = g.comp (H.unary.leg i) :=
    H.unary_ext (h i)
  exact DFunLike.congr_fun this

end OAI.NumberTheory.Langlands.Harmonic
