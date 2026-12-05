module
public import OAI.Analysis.Fredholm.LocalIndex
public import OAI.Yamabe.Fredholm.DeterminantConvergence
public import OAI.Yamabe.Fredholm.ContinuousTransport
public import OAI.Yamabe.Fredholm.KernelOrientation
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace OAI

/-!
# Basics of determinant convergence

Kernel trivializations, preliminary continuity tools, and orientation convergence lemmas not
requiring coherence.
-/

noncomputable section
public section
namespace Yamabe.Fredholm
open ContinuousLinearMap Function Filter Topology

variable {X : Type*} {l : Filter X} {E F E' F' V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {f : X → E →L[ℝ] F} {L : E →L[ℝ] F}

theorem tendsto_applyL (hf : Tendsto f l (𝓝 L))
    {x : X → E} {y} (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun i => f i (x i)) l (𝓝 (L y)) := by
  have h := ((continuous_fst.clm_apply continuous_snd).tendsto (L, y)).comp (hf.prodMk_nhds hx)
  exact h

theorem tendsto_prodMapL (hf : Tendsto f l (𝓝 L))
    {g : X → E' →L[ℝ] F'} {M} (hg : Tendsto g l (𝓝 M)) :
    Tendsto (fun i => (f i).prodMap (g i)) l (𝓝 (L.prodMap M)) :=
  (hf.clmCompBlock tendsto_const_nhds).clmProdBlock (hg.clmCompBlock tendsto_const_nhds)

theorem tendsto_clm_inverse [CompleteSpace E] [CompleteSpace F]
    (hf : Tendsto f l (𝓝 L)) (hb : Bijective L) :
    Tendsto (fun i => (f i).inverse) l (𝓝 L.inverse) :=
  ((bijective_isInvertible_real hb).contDiffAt_map_inverse (n := 0)).continuousAt.tendsto.comp hf

namespace DetOrientation

theorem defaultColumn_spec (hL : L.IsFredholm) :
    Surjective (L.coprod (defaultColumn L).2) := by
  obtain ⟨n, c, hc⟩ := hL.exists_column
  exact Classical.epsilon_spec
    (p := fun c : Σ n, (Fin n → ℝ) →L[ℝ] F => Surjective (L.coprod c.2)) ⟨⟨n, c⟩, hc⟩

theorem defaultRow_apply (hL : L.IsFredholm) (x : L.ker) :
    defaultRow L x = x :=
  Classical.epsilon_spec (exists_ker_retraction hL.ker_finiteDimensional) x

theorem prod_defaultRow (hL : L.IsFredholm) (hs : Surjective L) :
    Bijective (L.prod (defaultRow L)) := by
  rw [bijective_prod_iff]
  exact ⟨hs, (funext (defaultRow_apply hL)).symm ▸ bijective_id⟩

/-- Restrict row to kernel. -/
abbrev row (L : E →L[ℝ] F) (r : E →L[ℝ] W) : L.ker →ₗ[ℝ] W :=
  (r.comp L.ker.subtypeL).toLinearMap

variable {r : E →L[ℝ] W}

theorem bijective_row (hb : Bijective (L.prod r)) : Bijective (row L r) :=
  ((bijective_prod_iff _).mp hb).2

variable [CompleteSpace E] [CompleteSpace F]

theorem row_tendsto [CompleteSpace W] (hb : Bijective (L.prod r))
    (hf : Tendsto f l (𝓝 L)) {g : X → E →L[ℝ] W} (hg : Tendsto g l (𝓝 r))
    (x : ∀ i, (f i).ker) (v : L.ker)
    (hx : Tendsto (fun i => g i (x i)) l (𝓝 (r v))) :
    Tendsto (fun i => (x i).val) l (𝓝 v.val) := by
  have he : (L.prod r) v = (0, r v) := Prod.ext v.property rfl
  have e : Tendsto (fun i => ((f i).prod (g i)) (x i)) l (𝓝 ((L.prod r) v)) := by
    rw [he]
    refine (tendsto_const_nhds.prodMk_nhds hx).congr fun i => ?_
    exact Prod.ext ((x i).property : f i (x i) = 0).symm rfl
  have hp := hf.clmProdBlock hg
  have t := tendsto_applyL (tendsto_clm_inverse hp hb) e
  rw [(bijective_isInvertible_real hb).inverse_apply_self] at t
  apply t.congr'
  filter_upwards [hp.eventually (bijective_eventually hb)] with i hi
  exact (bijective_isInvertible_real hi).inverse_apply_self _

theorem row_chart [CompleteSpace W] (hL : L.IsFredholm) (hb : Bijective (L.prod r))
    (hf : Tendsto f l (𝓝 L)) {g : X → E →L[ℝ] W} (hg : Tendsto g l (𝓝 r)) :
    ∃ c : SubspaceFrame l (fun i => (f i).ker) L.ker,
      ∀ᶠ i in l, (row (f i) (g i)).comp (c.map i) = row L r := by
  classical
  let a (i) : L.ker →ₗ[ℝ] (f i).ker :=
    if h : Bijective (row (f i) (g i)) then
      (LinearEquiv.ofBijective _ h).symm.toLinearMap.comp (row L r)
    else 0
  have e : ∀ᶠ i in l, Bijective (a i) ∧ (row (f i) (g i)).comp (a i) = row L r := by
    filter_upwards [(hf.clmProdBlock hg).eventually (bijective_eventually hb)] with i hi
    have h := bijective_row hi
    dsimp only [a]
    rw [dite_eq_left h]
    let m := LinearEquiv.ofBijective _ h
    have hai := m.symm.bijective.comp (bijective_row hb)
    exact ⟨hai, LinearMap.ext fun x => m.apply_symm_apply (row L r x)⟩
  refine ⟨⟨hL.ker_finiteDimensional, a, e.mono fun _ => And.left, ?_⟩, e.mono fun _ => And.right⟩
  intro v
  apply row_tendsto hb hf hg
  exact tendsto_const_nhds.congr' <| e.mono fun _ h => LinearMap.congr_fun h.2.symm v

theorem has_chart (hL : L.IsFredholm) (hs : Surjective L)
    (hf : Tendsto f l (𝓝 L)) : Nonempty (SubspaceFrame l (fun i => (f i).ker) L.ker) := by
  obtain ⟨c, -⟩ := row_chart hL (prod_defaultRow hL hs) hf tendsto_const_nhds
  exact ⟨c⟩

end DetOrientation

/-- Along-convergent-vectors convergence (weaker than norm convergence). -/
@[expose]
def JointConvergence (l : Filter X) (f : X → E →L[ℝ] F) (L : E →L[ℝ] F) : Prop :=
  ∀ ⦃x : X → E⦄ ⦃y⦄, Tendsto x l (𝓝 y) → Tendsto (fun i => f i (x i)) l (𝓝 (L y))

theorem jointCL (hf : Tendsto f l (𝓝 L)) : JointConvergence l f L :=
  fun _ _ => tendsto_applyL hf

theorem JointConvergence.const : JointConvergence l (fun _ => L) L :=
  jointCL tendsto_const_nhds

theorem JointConvergence.comp (hf : JointConvergence l f L) {g : X → V →L[ℝ] E} {G}
    (hg : JointConvergence l g G) :
    JointConvergence l (fun i => (f i).comp (g i)) (L.comp G) :=
  fun _ _ h => hf (hg h)

theorem JointConvergence.prodMap (hf : JointConvergence l f L)
    {g : X → E' →L[ℝ] F'} {G} (hg : JointConvergence l g G) :
    JointConvergence l (fun i => (f i).prodMap (g i)) (L.prodMap G) := by
  intro x y hx
  have h := (hf hx.fst_nhds).prodMk_nhds (hg hx.snd_nhds)
  exact h

section
variable [FiniteDimensional ℝ V] {c : X → V →L[ℝ] F} {C : V →L[ℝ] F}

theorem tendsto_clm_finiteDimensional (h : ∀ v, Tendsto (fun i => c i v) l (𝓝 (C v))) :
    Tendsto c l (𝓝 C) := by
  let b := Module.finBasis ℝ V
  let a j := smulRightL ℝ V F (b.coord j).toContinuousLinearMap
  have eq (D : V →L[ℝ] F) : ∑ j, a j (D (b j)) = D := by
    apply ContinuousLinearMap.ext
    intro v
    rw [sum_apply]
    have he := congrArg D (b.sum_repr v)
    simp only [map_sum, map_smul] at he
    exact he
  have ht : Tendsto (fun i => ∑ j, a j (c i (b j))) l (𝓝 (∑ j, a j (C (b j)))) :=
    tendsto_finsetSum _ fun j _ => ((a j).continuous.tendsto _).comp (h (b j))
  simpa only [eq] using ht

theorem JointConvergence.tendsto_finiteDimensional (h : JointConvergence l c C) : Tendsto c l (𝓝 C) :=
  tendsto_clm_finiteDimensional fun _ => h tendsto_const_nhds

end

theorem eventually_fredholm [CompleteSpace E] [CompleteSpace F] (hL : L.IsFredholm)
    (hf : Tendsto f l (𝓝 L)) : ∀ᶠ i in l, (f i).IsFredholm :=
  hf.eventually (hL.eventually.mono fun _ => And.left)

theorem DetOrientation.frameIdentification_self (L : E →L[ℝ] F) (o : DetOrientation L) :
    DetOrientation.frameIdentification L L o = o := by
  simp [DetOrientation.frameIdentification]

namespace DeterminantLimit

variable {s t : ∀ i, DetOrientation (f i)} {o p : DetOrientation L}

theorem fred (h : DeterminantLimit l f s L o) : L.IsFredholm := h.admissible

theorem ev_fredholm (h : DeterminantLimit l f s L o) : ∀ᶠ i in l, (f i).IsFredholm :=
  h.eventually_admissible

theorem ev_rel (h : DeterminantLimit l f s L o) :
    ∀ᶠ i in l, DetOrientation.frameIdentification L (f i) (s i) = o :=
  h.agrees

theorem const (hL : L.IsFredholm) (l : Filter X) (o : DetOrientation L) :
    DeterminantLimit l (fun _ => L) (fun _ => o) L o :=
  ⟨hL, Eventually.of_forall fun _ => hL, tendsto_const_nhds,
    Eventually.of_forall fun _ => DetOrientation.frameIdentification_self _ _⟩

theorem scale (h : DeterminantLimit l f s L o) (a : ℤˣ) :
    DeterminantLimit l f (fun i => a • s i) L (a • o) :=
  { h with
    agrees := h.ev_rel.mono fun i hi => by
      change DetOrientation.frameIdentification L _ (a • s i) = _
      rw [SignEquiv.map_smul, hi] }

theorem ev_ratio (h : DeterminantLimit l f s L o) (ht : DeterminantLimit l f t L p) :
    ∀ᶠ i in l, s i /ₛ t i = (o /ₛ p : ℤˣ) := by
  filter_upwards [h.ev_rel, ht.ev_rel] with i hs ht
  rw [← hs, ← ht, SignEquiv.sdiv_apply]

theorem ev_eq (h : DeterminantLimit l f s L o) (ht : DeterminantLimit l f t L o) :
    ∀ᶠ i in l, s i = t i :=
  (h.eventually_eq_iff ht).mono fun _ e => e.mpr rfl

theorem converges_iff (h : DeterminantLimit l f s L o) :
    DeterminantLimit l f t L o ↔ ∀ᶠ i in l, s i = t i :=
  ⟨h.ev_eq, h.congr⟩

variable {g : X → E →L[ℝ] F} {M : E →L[ℝ] F}

theorem cast_detOrientation (h : DeterminantLimit l f s L o) (e : ∀ i, f i = g i) (e' : L = M) :
    DeterminantLimit l g (fun i => DetOrientation.cast (e i) (s i)) M (DetOrientation.cast e' o) := by
  have eq := funext e
  subst g; subst M
  exact h

theorem congr_cast_detOrientation {t : ∀ i, DetOrientation (g i)}
    (h : DeterminantLimit l f s L o)
    (e : ∀ᶠ i in l, ∃ he : f i = g i, DetOrientation.cast he (s i) = t i) :
    DeterminantLimit l g t L o :=
  h.congr_cast e

variable [CompleteSpace E] [CompleteSpace F]

theorem rel (hL : L.IsFredholm) (hf : Tendsto f l (𝓝 L))
    (h : ∀ᶠ i in l, DetOrientation.frameIdentification L (f i) (s i) = o) : DeterminantLimit l f s L o :=
  ⟨hL, eventually_fredholm hL hf, hf, h⟩

theorem of_rel (hL : L.IsFredholm) (hf : Tendsto f l (𝓝 L)) (o : DetOrientation L) :
    DeterminantLimit l f (fun i => (DetOrientation.frameIdentification L (f i)).symm o) L o :=
  rel hL hf (Eventually.of_forall fun _ => SignEquiv.apply_symm_apply _ _)

theorem exists_lim (hL : L.IsFredholm) (hf : Tendsto f l (𝓝 L)) (o : DetOrientation L) :
    ∃ s, DeterminantLimit l f s L o :=
  ⟨_, of_rel hL hf o⟩

theorem ev_index (h : DeterminantLimit l f s L o) : ∀ᶠ i in l, (f i).index = L.index :=
  (h.tends.eventually h.fred.eventually).mono fun _ => And.right

/-- To establish equivalence of convergence before and after applying an injective
assignment, it suffices to check preservation. -/
theorem action_iff {f' : X → E' →L[ℝ] F'} {L' : E' →L[ℝ] F'} {o' : DetOrientation L'}
    (hL : L.IsFredholm) (hf : Tendsto f l (𝓝 L))
    (A : ∀ i, DetOrientation (f i) →ₛ DetOrientation (f' i))
    (h : ∀ t, DeterminantLimit l f t L o → DeterminantLimit l f' (fun i => A i (t i)) L' o') :
    DeterminantLimit l f' (fun i => A i (s i)) L' o' ↔ DeterminantLimit l f s L o := by
  refine ⟨fun hs => ?_, h _⟩
  obtain ⟨t, ht⟩ := exists_lim hL hf o
  exact ht.congr (((h _ ht).ev_eq hs).mono fun i e => (A i).injective e)

end DeterminantLimit

namespace SignBundle.Converges

export DeterminantLimit (fred ev_fredholm ev_rel ev_ratio ev_eq ev_index scale converges_iff
  cast_detOrientation congr_cast_detOrientation)

end SignBundle.Converges

end Yamabe.Fredholm

end

end

end OAI
