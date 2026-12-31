module

public import OAI.NumberTheory.Langlands.HilbRep.Flath.FlathMoment
import OAI.Analysis.Langlands.TotalSets
import OAI.NumberTheory.Langlands.MGL.Maps
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Realizing the pure tensors from a factorizable matrix coefficient

We have a vector whose diagonal coefficient factors, and a baseline
tuple of local vectors. Put a Gram kernel on local tuples. Say a tuple
is realized by a vector if the Gram formula holds against the orbit
of the given vector (weak), or even against any weakly realized tuple
(strong).

Then the baseline tuple is strongly realized; and all tuples are,
by an induction varying one place. At that place the orbit of the
baseline vector spans densely; extend the realization to the local
Hilbert space via the Gram identity.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HilbRep.Flath

open Filter Function MGL
open scoped InnerProductSpace ComplexConjugate

/- Variant of `OAI.Analysis.Langlands.extend_gram`. -/
private theorem extend_scaled {E H : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type} {f : ι → E} {g : ι → H} (c : ℂ)
    (hf : Dense (Submodule.span ℂ (Set.range f) : Set E))
    (he : ∀ i j, ⟪g i,g j⟫_ℂ = c * ⟪f i,f j⟫_ℂ) :
    ∃ T : E →L[ℂ] H, ∀ i, T (f i) = g i := by
  let p := Finsupp.linearCombination ℂ f
  let q := Finsupp.linearCombination ℂ g
  have hd : DenseRange p := by
    rwa [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination]
  have hn x : ‖q x‖ ≤ Real.sqrt ‖c‖ * ‖p x‖ := by
    have h : ⟪q x,q x⟫_ℂ = c * ⟪p x,p x⟫_ℂ := by
      simp only [p,q,Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
        inner_smul_left,inner_smul_right,he,Finset.mul_sum]
      simp only [mul_left_comm c]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (norm_nonneg c)]
    have ht := congrArg norm h
    simp [inner_self_eq_norm_sq_to_K] at ht
    exact ht.le
  refine ⟨q.extendOfNorm p,fun i => ?_⟩
  simpa [p,q] using LinearMap.extendOfNorm_eq hd ⟨_,hn⟩ (Finsupp.single i 1)


variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {π : HilbDual (AGroup F n)}

structure Seed (π : HilbDual (AGroup F n)) where
  u : π.loc.Vectors
  unit (v) : ‖u v‖ = 1
  sph : ∀ᶠ v in cofinite, u v ∈ (π.loc v).rep.fixed (maxK n v.Comp)
  x : π.rep
  nz : x ≠ 0
  coeff (g) : ⟪x,π.rep.ρ g x⟫_ℂ = factCoeff π.loc u g

namespace Seed

open Analysis.Langlands

def act (g : AGroup F n) (q : π.loc.Vectors) : π.loc.Vectors :=
  fun v => (π.loc v).rep.ρ (eval v g) (q v)

lemma act_one (q : π.loc.Vectors) : act 1 q = q := by
  funext v
  rw [act,map_one,ρ_one]

lemma act_mul (g h) (q : π.loc.Vectors) : act (g*h) q = act g (act h q) := by
  funext v
  rw [act,map_mul,ρ_mul]
  rfl

variable (s : Seed π)

def Good (q : π.loc.Vectors) : Prop := ∀ᶠ v in cofinite, q v = s.u v

lemma base : s.Good s.u := Eventually.of_forall fun _ => rfl

lemma good_act (g q) : s.Good (act g q) ↔ s.Good q := by
  apply eventually_congr
  filter_upwards [s.sph, eventually_maxK g] with v hv hg
  nth_rw 1 [← hv _ hg]
  exact ((π.loc v).rep.ρ_injective _).eq_iff

lemma good_update [DecidableEq (Place F)] (q v a) :
    s.Good (update q v a) ↔ s.Good q := by
  apply eventually_congr
  filter_upwards [eventually_cofinite_ne v] with w hw
  rw [update_of_ne hw]

open scoped Classical in
def κ (q r : π.loc.Vectors) : ℂ := if s.Good q ∧ s.Good r then ∏ᶠ v, ⟪q v,r v⟫_ℂ else 0

lemma covar (q r g) : s.κ (act g q) r = s.κ q (act g⁻¹ r) := by
  classical
  simp only [κ, good_act]
  split
  · exact finprod_congr fun v => by rw [act,act,map_inv,(π.loc v).unitary.inner_left]
  · rfl

lemma finite {q r} (hq : s.Good q) (hr : s.Good r) :
    HasFiniteMulSupport (fun v => ⟪q v,r v⟫_ℂ) := by
  suffices ∀ᶠ v in cofinite, ⟪q v,r v⟫_ℂ = 1 from eventually_cofinite.mp this
  unfold Good at *
  filter_upwards [hq,hr] with v hv hw
  simp [hv,hw,inner_self_eq_norm_sq_to_K,s.unit]

lemma symmetry (q r) : conj (s.κ q r) = s.κ r q := by
  unfold κ
  split
  · rename_i h
    rw [map_finprod _ (s.finite h.1 h.2),ite_eq_left h.symm]
    exact finprod_congr fun _ => inner_conj_symm ..
  · rename_i h
    rw [ite_eq_right (fun he => h he.symm),map_zero]

lemma slot [DecidableEq (Place F)] (v q r) :
    ∃ c, ∀ a b, s.κ (update q v a) (update r v b) = c * ⟪a,b⟫_ℂ := by
  classical
  simp only [κ, good_update]
  by_cases h : s.Good q ∧ s.Good r
  · refine ⟨∏ᶠ (w) (_ : w ≠ v), ⟪q w,r w⟫_ℂ,fun a b => ?_⟩
    rw [ite_eq_left h, ← mul_finprod_cond_ne v (s.finite
      ((s.good_update ..).mpr h.1) ((s.good_update ..).mpr h.2))]
    rw [update_self,update_self,mul_comm]
    exact congrArg (· * _) (finprod_congr fun w => finprod_congr fun hw => by
      rw [update_of_ne hw,update_of_ne hw])
  · exact ⟨0, fun _ _ => by rw [ite_eq_right h,zero_mul]⟩

def Weak (q : π.loc.Vectors) (y : π.rep) : Prop :=
  ∀ g, ⟪π.rep.ρ g s.x,y⟫_ℂ = s.κ (act g s.u) q

def Strong (q : π.loc.Vectors) (y : π.rep) : Prop :=
  ∀ r z, s.Weak r z → ⟪z,y⟫_ℂ = s.κ r q

lemma orbit (h) : s.Weak (act h s.u) (π.rep.ρ h s.x) := by
  intro g
  rw [π.unitary.inner_left,← ρ_mul,s.coeff,covar,← act_mul,κ,
    ite_eq_left ⟨s.base,(s.good_act ..).mpr s.base⟩]
  rfl

lemma initial : s.Strong s.u s.x := by
  intro r z hz
  have h := hz 1
  rw [ρ_one,act_one] at h
  rw [← inner_conj_symm,h,symmetry]

lemma bad {q} (h : ¬ s.Good q) : s.Strong q 0 := by
  intro r z _
  rw [inner_zero_right,κ,ite_eq_right (fun he => h he.2)]

variable {s} {q r : π.loc.Vectors} {y z : π.rep}

lemma Strong.weak (h : s.Strong q y) : s.Weak q y := fun g =>
  h _ _ (s.orbit g)

lemma Strong.unique (h : s.Strong q y) (h' : s.Strong q z) : y = z :=
  ext_inner_of_total_left (𝕜 := ℂ) (fun g => π.rep.ρ g s.x)
    (π.irred.dense_cyclic s.nz) (fun g => (h.weak g).trans (h'.weak g).symm)

lemma Strong.gram (h : s.Strong q y) (h' : s.Strong r z) :
    ⟪y,z⟫_ℂ = s.κ q r := h' _ _ h.weak

lemma Weak.move (h : s.Weak q y) (g) : s.Weak (act g q) (π.rep.ρ g y) := by
  intro a
  rw [π.unitary.inner_right,← ρ_mul,h,act_mul,covar,inv_inv]

lemma Strong.move (h : s.Strong q y) (g) : s.Strong (act g q) (π.rep.ρ g y) := by
  intro r z hz
  rw [π.unitary.inner_right,h _ _ (hz.move g⁻¹),covar,inv_inv]

variable (s)

/-- The extension step. -/
lemma vary [DecidableEq (Place F)] (v q y) (hy : s.Strong (update q v (s.u v)) y) :
    ∃ T : (π.loc v).rep →L[ℂ] π.rep, ∀ a, s.Strong (update q v a) (T a) := by
  let f g := (π.loc v).rep.ρ g (s.u v)
  let w g := π.rep.ρ (single v g) y
  have hw g : s.Strong (update q v (f g)) (w g) := by
    have e : update q v (f g) = act (single v g) (update q v (s.u v)) := by
      funext v'
      rw [act]
      rcases eq_or_ne v' v with rfl|hne
      · rw [eval_single,update_self,update_self]
      · rw [eval_single_of_ne hne,update_of_ne hne,update_of_ne hne,ρ_one]
    rw [e]
    exact hy.move _
  have hd : Dense (Submodule.span ℂ (Set.range f) : Set (π.loc v).rep) :=
    (π.loc v).irred.dense_cyclic
      (norm_ne_zero_iff.mp ((s.unit v).symm ▸ one_ne_zero))
  obtain ⟨c,hc⟩ := s.slot v q q
  obtain ⟨T,hT⟩ := extend_scaled c hd fun g h => ((hw g).gram (hw h)).trans (hc ..)
  refine ⟨T,fun a r z hz => ?_⟩
  obtain ⟨b,hb⟩ := s.slot v r q
  specialize hb (r v)
  rw [update_eq_self] at hb
  have he : (innerSL ℂ z).comp T = b • innerSL ℂ (r v) := by
    apply ContinuousLinearMap.ext_on hd
    rintro _ ⟨g,rfl⟩
    change ⟪z,T (f g)⟫_ℂ = b * ⟪r v,f g⟫_ℂ
    rw [hT,hw g _ _ hz,hb]
  rw [hb]
  exact DFunLike.congr_fun he a

lemma reach_aux (t : Finset (Place F)) (q : π.loc.Vectors)
    (hq : ∀ v ∉ t, q v = s.u v) : ∃ y, s.Strong q y := by
  classical
  induction t using Finset.induction generalizing q with
  | empty =>
    have : q = s.u := funext fun v => hq v (Finset.notMem_empty v)
    exact this.symm ▸ ⟨_,s.initial⟩
  | @insert v t _ ih =>
    have h (v') (hn : v' ∉ t) : update q v (s.u v) v' = s.u v' := by
      rcases eq_or_ne v' v with rfl|hne
      · exact update_self ..
      · rw [update_of_ne hne]
        exact hq v' (by simp [hne,hn])
    obtain ⟨y,hy⟩ := ih _ h
    obtain ⟨T,hT⟩ := s.vary v q y hy
    refine ⟨T (q v),?_⟩
    simpa only [update_eq_self] using hT (q v)

lemma reach (q) : ∃ y, s.Strong q y := by
  by_cases h : s.Good q
  · have hf := eventually_cofinite.mp h
    exact s.reach_aux hf.toFinset q fun v hv =>
      Classical.byContradiction fun hn => hv (hf.mem_toFinset.mpr hn)
  · exact ⟨_,s.bad h⟩

include s in
lemma realize : Nonempty (FlathData π) := by
  choose f hf using s.reach
  have lin [DecidableEq (Place F)] (q v) :
      ∃ T : (π.loc v).rep →L[ℂ] π.rep, ∀ a, f (update q v a) = T a := by
    obtain ⟨T,hT⟩ := s.vary v q _ (hf _)
    exact ⟨T,fun a => (hf _).unique (hT a)⟩
  let p : MultilinearMap ℂ (fun v => (π.loc v).rep) π.rep := {
    toFun := f
    map_update_add' := by
      intro _ q v a b
      obtain ⟨T,hT⟩ := lin q v
      rw [hT,hT,hT,map_add]
    map_update_smul' := by
      intro _ q v c a
      obtain ⟨T,hT⟩ := lin q v
      rw [hT,hT,map_smul]
  }
  exact ⟨{
    base := s.u
    norm_base := s.unit
    eventually_base := s.sph
    pure := p
    pure_bad := fun h => (hf _).unique (s.bad h)
    inner_pure := fun {x y} hx hy =>
      ((hf x).gram (hf y)).trans (ite_eq_left (show s.Good x ∧ s.Good y from ⟨hx,hy⟩))
    ρ_pure := fun g q => ((hf q).move g).unique (hf _)
  }⟩

end Seed

public theorem data [HasSphericalLine] (h : Isotypic π) : Nonempty (FlathData π) := by
  obtain ⟨u,hu⟩ := exists_preferred π.loc
  obtain ⟨hs,x,hx,hc⟩ := moment h hu
  exact Seed.realize ⟨u,fun v => (hu v).1, hs, x,
    norm_ne_zero_iff.mp (hx.symm ▸ one_ne_zero),hc⟩

end OAI.NumberTheory.Langlands.HilbRep.Flath
