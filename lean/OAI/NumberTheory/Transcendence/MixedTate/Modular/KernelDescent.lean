module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.BetaForm
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.KugaOps

/-!
# Analytic regulator formula downstairs

We obtain descended flat volumes, descended Eisenstein forms and kernels,
and the descended beta form. We give compatibility with the relevant
morphisms on the Kuga varieties and the product formula there.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory UpperHalfPlane CongruenceSubgroup

namespace OAI.NumberTheory.Transcendence.MixedTate.Kernel

open Analytic Form Elliptic KCover

private theorem pullGlobal_comp {U V W : Type*}
    [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W]
    [Plots U] [Plots V] [Plots W]
    (f : U → V) (g : V → W) (hf : ∀ u, SmoothAt f u) (hg : ∀ v, SmoothAt g v)
    (b : Form W) :
    pullGlobal (g ∘ f) (fun u => (hg (f u)).comp (hf u)) b =
      pullGlobal f hf (pullGlobal g hg b) :=
  Form.pull_comp (U := ⊤) (V := ⊤) (W := ⊤) g (fun v _ => hg v) (fun _ _ => trivial)
    f (fun u _ => hf u) (fun _ _ => trivial) b

private theorem pullGlobal_congr {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] [Plots U] [Plots V]
    {f g : U → V} {hf : ∀ u, SmoothAt f u} {hg : ∀ u, SmoothAt g u}
    (e : ∀ u, f u = g u) (b : Form V) :
    pullGlobal f hf b = pullGlobal g hg b :=
  Form.pull_congr (f := f) (f' := g) (fun u _ => e u) b

abbrev QForm (X : SchFT ℚ) := Form (X.pt Qc)

section

variable {X Y Z : SchFT ℚ} (f : X ⟶ Y)

/-- Pull on smooth differential forms. -/
abbrev QPull : QForm Y →ₐ[ℂ] QForm X :=
  pullGlobal f.pt (fun _ =>
    regAt_subtype.mpr ((f.hom.regAt_pt _).comp regAt_subtype_val))

theorem QPull_d (x) : QPull f (d x) = d (QPull f x) :=
  (d_pull _).symm

theorem QPull_bar (x) : QPull f (bar x) = bar (QPull f x) :=
  (bar_pull _).symm

theorem QPull_comp (g : Y ⟶ Z) (x) : QPull (f ≫ g) x = QPull f (QPull g x) := by
  simp only [QPull, ← pullGlobal_comp]
  exact pullGlobal_congr (SFT.pt_comp f g) x

end

variable {M : ℕ} (X : Model M) {m : ℕ}

abbrev upBase : QForm X.Y →ₐ[ℂ] Form ℍ :=
  pullGlobal X.u (fun z => (X.chart_u_upper z).regAt)

theorem upBase_inj : Function.Injective (upBase X) :=
  ChartAt.pull_injective X.chart_u_upper X.surj_u

theorem unif_base (b) :
    X.unifPull (QPull (X.kBase m) b) = base m (upBase X b) := by
  simp only [Model.unifPull, QPull, base, upBase, ← pullGlobal_comp]
  exact pullGlobal_congr (X.unif_base (n := m)) b

theorem unif_scale (a : Fin m → ℤ) (b) :
    X.unifPull (QPull (X.kScale a) b) =
      rescalePull (fun i => a i) (X.unifPull b) := by
  simp only [Model.unifPull, QPull, rescalePull, ← pullGlobal_comp]
  apply pullGlobal_congr
  intro w
  simp [rescale]

theorem unif_diamond (γ : Gamma0 M) (b) :
    X.unifPull (QPull (X.kDiamond γ m) b) =
      (diamond m γ.val).pull (X.unifPull b) := by
  simp only [Model.unifPull, QPull, Transform.pull, ← pullGlobal_comp]
  exact pullGlobal_congr (X.kDiamond_unif γ) b

theorem unif_d (b : QForm (X.kuga m)) : X.unifPull (d b) = d (X.unifPull b) :=
  (d_pull _).symm

theorem unif_bar (b : QForm (X.kuga m)) : X.unifPull (bar b) = bar (X.unifPull b) :=
  (bar_pull _).symm

/-! ## Volumes downstairs -/

def flatSlot (i : Fin m) : QForm (X.kuga m) :=
  (X.exists_unifPull (ν i) (fun δ => (deck δ).pull_ν i)).choose

theorem unif_flatSlot (i : Fin m) : X.unifPull (flatSlot X i) = ν i :=
  (X.exists_unifPull _ (fun δ => (deck δ).pull_ν i)).choose_spec

theorem flatSlotDeg (i : Fin m) : (flatSlot X i).HasDeg 2 := by
  rw [← X.deg_unifPull_iff, unif_flatSlot]
  exact νDeg i

theorem d_flatSlot (i : Fin m) : d (flatSlot X i) = 0 := by
  apply X.unifPull_injective
  rw [unif_d, unif_flatSlot, d_ν, map_zero]

theorem diamond_flatSlot (γ : Gamma0 M) (i : Fin m) :
    QPull (X.kDiamond γ m) (flatSlot X i) = flatSlot X i := by
  apply X.unifPull_injective
  rw [unif_diamond, unif_flatSlot, Transform.pull_ν]

theorem scale_flatSlot (a : Fin m → ℤ) (i : Fin m) :
    QPull (X.kScale a) (flatSlot X i) = (a i : ℂ)^2 • flatSlot X i := by
  apply X.unifPull_injective
  rw [unif_scale, map_smul, unif_flatSlot, ν, map_mul, rescalePull_dX,
    rescalePull_dX, smul_mul_smul_comm, Complex.ofReal_intCast, pow_two]

theorem map_flatSlot {n : ℕ} (f : X.kuga m ⟶ X.kuga n) (j : Fin n → Fin m)
    (hf : ∀ w, f.pt (X.unif w) = X.unif (w.1, fun i => w.2 (j i))) (i : Fin n) :
    QPull f (flatSlot X i) = flatSlot X (j i) := by
  let g : KCover m → KCover n := fun w => (w.1, fun k => w.2 (j k))
  have hg (w) : SmoothAt g w := regAt_fst.prodMk (regAt_pi.mpr fun _ => regAt_snd.apply _)
  have he (b) : pullGlobal g hg (XForm i b) = XForm (j i) b := by
    apply ((XDeg ..).pull _ _).ext (XDeg ..)
    intro w hw
    have hv := value_pull (U := ⊤) (V := ⊤) (g := g) (hg := fun w _ => hg w)
      (mg := fun _ _ => trivial) (XForm i b) hw
    change (pullGlobal g hg (XForm i b)).value w = _ at hv
    rw [hv, value_XForm, value_XForm]
    rfl
  apply X.unifPull_injective
  rw [unif_flatSlot]
  trans pullGlobal g hg (X.unifPull (flatSlot X i))
  · simp only [Model.unifPull, QPull, ← pullGlobal_comp]
    exact pullGlobal_congr hf _
  · have hd (b : Form (KCover n)) : pullGlobal g hg (d b) = d (pullGlobal g hg b) :=
      (d_pull (U := ⊤) (V := ⊤) (f := g) (hf := fun w _ => hg w) (mf := fun _ _ => trivial) b).symm
    simp only [unif_flatSlot, ν, map_mul, dX, hd, he]

def flatVolume (m : ℕ) : QForm (X.kuga m) :=
  tupleProd (flatSlot X)

theorem unif_flatVolume : X.unifPull (flatVolume X m) = area m := by
  simp only [flatVolume, map_tupleProd, unif_flatSlot, area]

theorem flatVolumeDeg : (flatVolume X m).HasDeg (m * 2) :=
  hasDeg_tupleProd (flatSlotDeg X)

theorem d_flatVolume : d (flatVolume X m) = 0 :=
  d_tupleProd_closed (d_flatSlot X)

theorem flatVolume_zero : flatVolume X 0 = 1 := tupleProd_zero _

theorem flatVolume_succ (f : X.kuga (m+1) ⟶ X.kuga m)
    (hf : ∀ w, f.pt (X.unif w) = X.unif (w.1, fun i => w.2 i.castSucc)) :
    flatVolume X (m+1) = QPull f (flatVolume X m) * flatSlot X (Fin.last m) := by
  simp only [flatVolume, tupleProd_succ', map_tupleProd, map_flatSlot X f Fin.castSucc hf]

/-! ## Eisenstein forms downstairs -/

variable [NeZero M] (m) (R S : Rows M)

theorem exists_eisen : ∃ x, X.unifPull x = E m R :=
  X.exists_unifPull _ (fun δ => (deck δ).pull_E (R.slash δ.mem))

theorem exists_primitive : ∃ x, X.unifPull x = P m R :=
  X.exists_unifPull _ (fun δ => (deck δ).pull_P (R.slash δ.mem))

def eisen : QForm (X.kuga m) := (exists_eisen X m R).choose

def primitive : QForm (X.kuga m) := (exists_primitive X m R).choose

theorem unif_eisen : X.unifPull (eisen X m R) = E m R := (exists_eisen X m R).choose_spec
theorem unif_primitive : X.unifPull (primitive X m R) = P m R :=
  (exists_primitive X m R).choose_spec

theorem eisenDeg : (eisen X m R).HasDeg (m+1) := by
  rw [← X.deg_unifPull_iff, unif_eisen]
  exact EDeg m R

theorem scale_eisen (a : ℤ) :
    QPull (X.kScale (fun _ => a)) (eisen X m R) = (a : ℂ)^m • eisen X m R := by
  apply X.unifPull_injective
  rw [unif_scale, map_smul, unif_eisen, E_rescale]
  simp

theorem diamond_eisen (γ : Gamma0 M) (h : Slash R S γ.val) :
    QPull (X.kDiamond γ m) (eisen X m R) = eisen X m S := by
  apply X.unifPull_injective
  rw [unif_diamond, unif_eisen, unif_eisen, Transform.pull_E _ h]

theorem sub_eisen {R S T : Rows M} (h : SubRows R S T) :
    eisen X m R - eisen X m S = eisen X m T := by
  apply X.unifPull_injective
  rw [map_sub, unif_eisen, unif_eisen, unif_eisen, E_sub m h]

theorem primitiveDeg : (primitive X m R).HasDeg m := by
  rw [← X.deg_unifPull_iff, unif_primitive]
  exact PDeg m R

theorem scale_primitive (a : ℤ) :
    QPull (X.kScale (fun _ => a)) (primitive X m R) = (a : ℂ)^m • primitive X m R := by
  apply X.unifPull_injective
  rw [unif_scale, map_smul, unif_primitive, P_rescale]
  simp

theorem diamond_primitive (γ : Gamma0 M) (h : Slash R S γ.val) :
    QPull (X.kDiamond γ m) (primitive X m R) = primitive X m S := by
  apply X.unifPull_injective
  rw [unif_diamond, unif_primitive, unif_primitive, Transform.pull_P _ h]

theorem sub_primitive {R S T : Rows M} (h : SubRows R S T) :
    primitive X m R - primitive X m S = primitive X m T := by
  apply X.unifPull_injective
  rw [map_sub, unif_primitive, unif_primitive, unif_primitive, P_sub m h]

theorem d_eisen : d (eisen X m R) = 0 := by
  apply X.unifPull_injective
  rw [unif_d, unif_eisen, d_E, map_zero]

theorem d_primitive : d (primitive X m R) = eisen X m R - bar (eisen X m R) := by
  apply X.unifPull_injective
  rw [unif_d, map_sub, unif_bar, unif_eisen, unif_primitive, d_P]

theorem eisen_neg : eisen X m (-R) = (-1 : ℂ)^m • eisen X m R := by
  apply X.unifPull_injective
  rw [map_smul, unif_eisen, unif_eisen, E_neg]

theorem eisen_mul : eisen X m R * eisen X m S = 0 := by
  apply X.unifPull_injective
  rw [map_mul, unif_eisen, unif_eisen, E_mul, map_zero]

/-! ## The beta form downstairs -/

theorem exists_branch : ∃ a, upBase X a = beta m R S := by
  apply ChartAt.exists_form X.chart_u_upper X.surj_u
  intro z w he
  obtain ⟨γ, h, rfl⟩ := X.u_eq_iff.mp he
  exact ⟨(γ • ·), fun _ => regAt_smul_SL .., rfl,
    fun t => (X.u_eq_iff.mpr ⟨γ, h, rfl⟩).symm, pull_beta m R S γ h⟩

/-- The beta form downstairs. -/
def branch := (exists_branch X m R S).choose

theorem up_branch : upBase X (branch X m R S) = beta m R S :=
  (exists_branch X m R S).choose_spec

theorem branchDeg : (branch X m R S).HasDeg 1 := by
  rw [← proj_eq_self_iff]
  apply upBase_inj
  refine (proj_pull ..).symm.trans ?_
  rw [up_branch]
  exact (betaDeg ..).proj_self

theorem d_branch : d (branch X m R S) = 0 := by
  apply upBase_inj
  refine (d_pull _).symm.trans ?_
  rw [up_branch, d_beta, map_zero]

theorem branch_eqn :
    primitive X m R * bar (eisen X m S) +
        (-1 : ℂ)^(m+1) • (eisen X m R * primitive X m S) =
      (signVolume m : ℂ) • (QPull (X.kBase m) (branch X m R S) * flatVolume X m) := by
  apply X.unifPull_injective
  simp only [map_add, map_smul, map_mul, unif_bar, unif_primitive, unif_eisen,
    unif_base, unif_flatVolume, up_branch, beta_eqn]

end OAI.NumberTheory.Transcendence.MixedTate.Kernel
