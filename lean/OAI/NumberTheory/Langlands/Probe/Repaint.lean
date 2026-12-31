module

public import OAI.NumberTheory.Langlands.Probe.Reach
public import OAI.NumberTheory.Langlands.Probe.Stamp
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.Comparison
import OAI.NumberTheory.Langlands.DG.Exact
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Uniqueness, displays, joint continuity by grid comparison
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open CategoryTheory Euler DG Filter Topology

variable {ι : Type} {d : ι → ℕ}

lemma continuous_tint (j : BoxPt d) :
    Continuous (fun z => tint d z j) := by
  unfold tint
  simp only [palette_apply]
  exact (MvPolynomial.continuous_eval _).comp continuous_neg

variable [Fintype ι]

section

variable {C A : TriCat.{0}} {Γ : (ι → ℚ) → C ⥤ A}
  {P : Price A} {V : (ι → ℂ) → Price C}

lemma View.stamp (s : View d Γ P V) (X : C) :
    Stamp d (fun x : ℚ => (x : ℂ)) (fun x => P.Z ((Γ x).obj X))
      upper (fun z => (V z).Z X) :=
  s.charge X

/-- Sampling width. -/
def sample (j : BoxPt d) : ι → ℚ := fun i => (j i : ℕ)

lemma View.palette (s : View d Γ P V) {z} (hz : z ∈ upper) (X) :
    (V z).Z X = Probe.palette d z (fun j => P.Z ((Γ (sample j)).obj X)) :=
  (s.stamp X).formula Rat.cast_natCast hz

lemma View.charge_eq {D B : TriCat.{0}} {Δ : (ι → ℚ) → D ⥤ B} {Q W}
    (s : View d Γ P V) (t : View d Δ Q W) {X Y}
    (h : ∀ x, P.Z ((Γ x).obj X) = Q.Z ((Δ x).obj Y)) {z} (hz : z ∈ upper) :
    (V z).Z X = (W z).Z Y := by
  simp only [s.palette hz, t.palette hz, h]

end

section

variable [ComparisonAPI]
  {C D : DGCat.{0}} [Stable C] [Stable D] {A B : TriCat.{0}}
  {Γ : (ι → ℚ) → C.triCat ⥤ A} {Δ : (ι → ℚ) → D.triCat ⥤ B}
  {P : Price A} {Q : Price B} {V : (ι → ℂ) → Price C.triCat}
  {W : (ι → ℂ) → Price D.triCat} {z : ι → ℂ}

lemma View.display (s : View d Γ P V) (t : Model d Δ Q W)
    (F : C.triCat ⥤ D.triCat) (enh : ∃ G : Enh C D, Nonempty (G.h ≅ F))
    (h : ∀ x X, Tuned P ((Γ x).obj X) Q ((Δ x).obj (F.obj X)))
    (hz : z ∈ upper) :
    (V z).Display (W z) F := by
  obtain ⟨G,⟨e⟩⟩ := enh
  have r : Relay Γ Δ P Q G.h 0 0 := Relay.of_tuned fun x X =>
    (h x X).trans (Tuned.of_iso ⟨(Δ x).mapIso (e.app X).symm⟩)
  have a := ComparisonAPI.reach G s t r hz
  refine ⟨TriCat.Exact.of_iso G.exact e, fun X =>
    (s.charge_eq t.toView (fun x => (h x X).charge) hz).symm, ?_,?_⟩
  · intro p X hx
    simpa using (W z).high_iso (a.high hx) (e.app X)
  · intro p X hx
    simpa using (W z).low_iso (a.low hx) (e.app X)

lemma Square.display {F : C.triCat ⥤ D.triCat} {G : A ⥤ B}
    (sq : Square Γ Δ F G)
    (enh : ∃ F' : Enh C D, Nonempty (F'.h ≅ F))
    (g : P.Display Q G)
    (s : View d Γ P V) (t : Model d Δ Q W) (hz : z ∈ upper) :
    (V z).Display (W z) F :=
  s.display t F enh (sq.tuned g) hz

lemma View.eq_of_tuned {Δ : (ι → ℚ) → C.triCat ⥤ B} {W}
    (s : View d Γ P V) (t : Model d Δ Q W)
    (h : ∀ x X, Tuned P ((Γ x).obj X) Q ((Δ x).obj X)) (hz : z ∈ upper) :
    V z = W z :=
  (s.display t (𝟭 _) ⟨_, ⟨eqToIso C.eta_h⟩⟩ h hz).unique
    ⟨TriCat.exact_id _, fun _ => rfl, fun _ _ a => a, fun _ _ a => a⟩

lemma View.eq {W} (s : View d Γ P V) (t : Model d Γ P W) (hz : z ∈ upper) :
    V z = W z := s.eq_of_tuned t (fun _ _ => Tuned.refl ..) hz

end

variable {ι' : Type*} {l : Filter ι'}

section
variable {C A : TriCat.{0}} {P : Price A} {R : Price C}

/-- A general finite-sampling criterion. Small displacement plus
pointwise charge sampling with bounded cost gives price convergence. -/
lemma tendsto_mixture {p : ι' → Price A} {q : ι' → Price C}
    {J : Type*} [Fintype J]
    (g : J → C → A)
    {w : J → ℂ} {v : ι' → J → ℂ}
    (base : ∀ X, R.Z X = ∑ j, w j * P.Z (g j X))
    (charge : ∀ᶠ i in l, ∀ X, (q i).Z X = ∑ j, v i j * (p i).Z (g j X))
    (mass : ∀ j, ∃ K : ℝ, 0 < K ∧ ∀ X, P.mass (g j X) ≤ K * R.mass X)
    (coeff : Tendsto p l (𝓝 P)) (weight : Tendsto v l (𝓝 w))
    {a : ℝ} (lt : a < 1) (disp : ∀ᶠ i in l, R.Disp (q i) a) :
    Tendsto q l (𝓝 R) := by
  choose K pos cost using mass
  refine Price.tendsto_of_error lt disp (fun ε e => ?_)
  let b (z : (J → ℂ) × ℝ) := ∑ j, (‖z.1 j‖ * z.2 + ‖z.1 j - w j‖) * K j
  have cb : Continuous b := by unfold b; fun_prop
  have small : ∀ᶠ z in 𝓝 w ×ˢ 𝓝 (0:ℝ), b z < ε := by
    rw [← nhds_prod_eq]
    exact cb.continuousAt.eventually (gt_mem_nhds (by simpa [b]))
  obtain ⟨U,hU,V,hV,k⟩ := mem_prod_iff.mp small
  have : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t ∈ V :=
    (eventually_mem_nhdsWithin).and (nhdsWithin_le_nhds hV)
  obtain ⟨δ,dp,dv⟩ := this.exists
  filter_upwards [charge, coeff.eventually (Price.eventually_error _ dp), weight hU]
    with i h e' iU
  have bound : b (v i, δ) < ε := k ⟨iU,dv⟩
  intro X
  rw [h X, base, ← Finset.sum_sub_distrib]
  refine ((norm_sum_le _ _).trans ?_).trans
    (mul_le_mul_of_nonneg_right bound.le (R.mass_nonneg X))
  unfold b
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cost j X)
    (add_nonneg (mul_nonneg (norm_nonneg _) dp.le) (norm_nonneg _)))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (v i j * P.Z (g j X)) _).trans ?_
  rw [← mul_sub, ← sub_mul, norm_mul, norm_mul, add_mul, mul_assoc]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (e' _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (P.norm_Z_le_mass _) (norm_nonneg _))

end

variable [ComparisonAPI]
  {C : DGCat.{0}} [Stable C] {A : TriCat.{0}}
  {Γ : (ι → ℚ) → C.triCat ⥤ A}

/-- Joint continuity for probe pricing. -/
lemma View.tendsto {P V} (s : View d Γ P V)
    {p : ι' → Price A} {W : ι' → (ι → ℂ) → Price C.triCat}
    (m : ∀ᶠ i in l, Model d Γ (p i) (W i))
    (coeff : Tendsto p l (𝓝 P))
    {u : ι' → ι → ℂ} {z : ι → ℂ}
    (hz : z ∈ upper) (mem : ∀ᶠ i in l, u i ∈ upper)
    (param : Tendsto u l (𝓝 z)) :
    Tendsto (fun i => W i (u i)) l (𝓝 (V z)) := by
  classical
  refine tendsto_mixture (fun j : BoxPt d => (Γ (sample j)).obj)
    (w := tint d z) (v := fun i => tint d (u i)) ?_ ?_
    (fun _ => s.eval_mass hz _) coeff ?_
    (by norm_num : (1:ℝ)/3 + 1/3 < 1) ?_
  · intro X
    rw [s.palette hz, palette_sum]
  · filter_upwards [m, mem] with i t hi
    intro X
    rw [t.toView.palette hi, palette_sum]
  · exact tendsto_pi_nhds.mpr fun j => (continuous_tint j).continuousAt.tendsto.comp param
  · have a : Tendsto (fun i => V (u i)) l (𝓝 (V z)) :=
      (s.continuousOn z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨param,mem⟩)
    have pos : 0 < (1:ℝ)/3 := by norm_num
    filter_upwards [Price.tendsto_iff.mp a _ pos, m, mem, Price.tendsto_iff.mp coeff _ pos]
      with i close t hi cp
    exact close.disp.trans (s.disp t cp hi)

namespace Priced

variable (h : Priced d Γ)

lemma continuousOn_price :
    ContinuousOn (fun x => h.price x.1 x.2) (Prod.snd ⁻¹' upper) := by
  rintro ⟨P,z⟩ hz
  exact (h.model P).toView.tendsto (l := 𝓝[Prod.snd ⁻¹' upper] (P,z)) (u := Prod.snd)
    (Eventually.of_forall fun x => h.model x.1)
    (continuous_subtype_val.comp continuous_fst).continuousWithinAt.tendsto
    hz self_mem_nhdsWithin continuous_snd.continuousWithinAt.tendsto

lemma continuousOn_run :
    ContinuousOn (fun x => h.run x.1 x.2) (Prod.snd ⁻¹' upper) :=
  IsInducing.subtypeVal.continuousOn_iff.mpr h.continuousOn_price

end Priced

end OAI.NumberTheory.Langlands.Probe
