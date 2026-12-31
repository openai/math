module

public import OAI.NumberTheory.Langlands.Harmonic.Model
public import OAI.NumberTheory.Langlands.Arena.Exterior

/-!
# The exterior base algebra and its map to the model
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

/-- Exterior cutoffs ≥2. -/
abbrev Cutoff := {n : ℕ // 2 ≤ n}

open Arena PTensor FundamentalCurve.Context CategoryTheory

variable {K : Type} [Group K] [TopologicalSpace K]
  (H : Harmonic K)
  {n m : ℕ}
  {M N : Cutoff}

variable (N)

/-- The base algebra B on n legs. -/
abbrev B (n : ℕ) : Arena := (exterior H N).pow n

/-- Degree-one generators. -/
def formB (i : Fin n) : H →L[ℂ] H.B N n :=
  ((exterior H N).leg i).L.comp (Exterior.form H N)

lemma B_generates : Generates (fun p : Fin n × H => H.formB N p.1 p.2) :=
  (Exterior.generates H N).powers n

lemma homog_formB (i : Fin n) (v) : (H.B N n).gr.Homog 1 (H.formB N i v) :=
  (H.B_generates N).homog (i,v)

lemma B_ext {A : Arena} {σ : ℂ →+* ℂ}
    {p q : SHom σ (H.B N n) A}
    (h : ∀ i v, p (H.formB N i v) = q (H.formB N i v)) : p = q :=
  (H.B_generates N).ext fun x => h x.1 x.2

/-- Single leg map to the model. -/
def modelOne : (exterior H N).Hom H.unary :=
  Exterior.lift (Exterior.eligible_of_height N H.q.form H.q.homog_form N.prop)

lemma modelOne_form (v) :
    H.modelOne N (Exterior.form H N v) = H.q.form v :=
  Exterior.lift_form ..

/-- The map P. -/
def toR (n) : (H.B N n).Hom (H.R n) :=
  powMap (fun _ => H.modelOne N)

lemma toR_leg (i : Fin n) (x) :
    H.toR N n ((exterior H N).leg i x) =
      H.unary.leg i (H.modelOne N x) :=
  powMap_leg ..

lemma toR_form (i : Fin n) (v) :
    H.toR N n (H.formB N i v) = H.formR i v := by
  simp [formB,toR_leg,modelOne_form,formR_apply]

lemma toR_one : H.toR N 1 = H.modelOne N := powMap_one _

lemma toR_succ (n) :
    H.toR N (n+2) = tensMap (H.modelOne N) (H.toR N (n+1)) :=
  powMap_succ _

variable {N}

/-- Substitution; also allows truncation. -/
def pullB (h : M ≤ N)
    (s : free (TimeGroup K) m ⟶ free (TimeGroup K) n) :
    (H.B N n).Hom (H.B M m) :=
  fromPow fun i =>
    ((exterior H M).leg (s.label i).leg).comp
      (Exterior.map h (H.pull (s.label i).z))

section
variable (h : M ≤ N) (s : free (TimeGroup K) m ⟶ free (TimeGroup K) n)

lemma pullB_leg (i : Fin n) (x) :
    H.pullB h s ((exterior H N).leg i x) =
      (exterior H M).leg (s.label i).leg (Exterior.map h (H.pull (s.label i).z) x) := by
  simp [pullB]

lemma pullB_form (i : Fin n) (v) :
    H.pullB h s (H.formB N i v) =
      H.formB M (s.label i).leg (H.pull (s.label i).z v) := by
  simp [formB,pullB_leg]

lemma toR_pull (x) :
    H.toR M m (H.pullB h s x) = H.pullR s (H.toR N n x) := by
  have : (H.toR M m).comp (H.pullB h s) = (H.pullR s).comp (H.toR N n) :=
    H.B_ext N fun i v => by simp [pullB_form,toR_form,pullR_form]
  exact DFunLike.congr_fun this x

lemma pullB_id (n) (N : Cutoff) :
    H.pullB (le_refl N) (𝟙 (free _ n)) = SHom.id _ :=
  H.B_ext N fun i v => by simp [pullB_form]

lemma pullB_comp {L} (g : L ≤ M) {k} (t : free (TimeGroup K) k ⟶ free (TimeGroup K) m) :
    H.pullB (g.trans h) (t ≫ s) = (H.pullB g t).comp (H.pullB h s) :=
  H.B_ext N fun i v => by simp [pullB_form,pull_mul]

end

variable (N)

def jB (n) : SHom (starRingEnd ℂ) (H.B N n) (H.B N n) :=
  powMap fun _ => Exterior.map le_rfl H.quat.J.toContinuousLinearEquiv.toContinuousLinearMap

lemma jB_form (i : Fin n) (v) :
    H.jB N n (H.formB N i v) = H.formB N i (H.quat.J v) := by
  simp [jB,formB]

lemma toR_j (n x) :
    H.toR N n (H.jB N n x) = H.jR n (H.toR N n x) := by
  have : (H.toR N n).comp (H.jB N n) = (H.jR n).comp (H.toR N n) :=
    H.B_ext N fun i v => by simp [jB_form,toR_form,formR_apply]
  exact DFunLike.congr_fun this x

lemma jB_sq (n x) :
    H.jB N n (H.jB N n x) = (H.B N n).gr.scale (-1) x := by
  have : (H.jB N n).comp (H.jB N n) = (H.B N n).spin (-1) := by
    apply H.B_ext N; intro i v
    rw [SHom.comp_apply,jB_form,jB_form,H.quat.sq, map_neg,spin_apply,H.homog_formB]
    simp
  exact DFunLike.congr_fun this x

variable {N}

lemma jB_pull (h : M ≤ N) (s : free (TimeGroup K) m ⟶ free (TimeGroup K) n) (x) :
    H.jB M m (H.pullB h s x) = H.pullB h s (H.jB N n x) := by
  have : (H.jB M m).comp (H.pullB h s) = (H.pullB h s).comp (H.jB N n) :=
    H.B_ext N fun i v => by simp [jB_form,pullB_form,pull_J]
  exact DFunLike.congr_fun this x

end OAI.NumberTheory.Langlands.Harmonic
