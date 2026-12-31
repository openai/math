module

public import OAI.Probability.Langlands.Amal.Probe
public import OAI.Probability.Langlands.Amal.IID
import OAI.Probability.Langlands.Amal.Split
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Ranks on disjoint colors
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

open scoped Ac

open Slots Alg

variable {Λ : Type} {A : Ac.{0}}
local notation "S" => Slots Λ ℕ
local notation "Rtr" => Rotor Λ

variable [Abel A] [Measured A] [Tensor A] [TensorMeasured A]
local notation "K" => Cube S A

/-- Symmetry and factorization at raw rank level. -/
structure Dispersal (raw : K) : Prop where
  symmetry (e : ℕ ↪ ℕ) : project e raw = raw
  factor {e d : ℕ ↪ ℕ} (h : Disjoint (Set.range e) (Set.range d)) (t u : Test S A) :
    obs ((t.push (color e)).zip (u.push (color d))) raw = obs t raw * obs u raw

omit [Abel A] [Measured A] [TensorMeasured A] in
private theorem colors_pair {X Y X' Y' : A} {s : Set ℕ} {f : Arr S X X'} {g : Arr S Y Y'}
    (h : Colors s f) (k : Colors s g) : Colors s (pair f g) := by
  induction h with
  | add _ _ h h' => rw [add_pair]; exact .add h h'
  | atom h =>
    induction k with
    | add _ _ k k' => rw [pair_add]; exact .add k k'
    | atom k => rw [pair_atom]; exact .atom ((colors_mul ..).trans (Set.union_subset h k)) _

namespace Env

theorem IID.rk_disjoint {T : Env S A} {R : Env Rtr A}
    (h : IID R Set.univ T) {e d : ℕ ↪ ℕ}
    (he : Disjoint (Set.range e) (Set.range d))
    {X Y X' Y' : A} (f : Arr S X X') (g : Arr S Y Y') :
    T.rk (.self A) (pair (push (Slots.color e) f) (push (Slots.color d) g)) =
      T.rk (.self A) f * T.rk (.self A) g := by
  have h' := (h.read e).tensor (h.read d) he
  rw [← h'.rk_full h (colors_pair
    ((colors_push _ (colors_color_range _) _).mono Set.subset_union_left)
    ((colors_push _ (colors_color_range _) _).mono Set.subset_union_right))]
  apply Carries.rk (i := IsoA.refl _)
  apply carries
  · intro x
    have v := (h.read d).uses.outside (he.mono_left (colors_color_range _ x))
    rw [act_tensor,v]
    simp
  · intro y
    have v := (h.read e).uses.outside (he.symm.mono_left (colors_color_range _ y))
    rw [act_tensor,v]
    simp

end Env

theorem iid_dispersal {T : Env S A} {R : Env Rtr A}
    (h : Env.IID R Set.univ T) : Dispersal (T.law (.self A)) where
  symmetry e := by
    apply cube_ext
    intro t
    rw [obs_project,T.obs_law (.self A) h.norm,T.obs_law (.self A) h.norm,Test.f_push,h.rk_color]
  factor {e d} he t u := by
    simp only [T.obs_law (.self A) h.norm]
    change T.rk (.self A) (zip _ _) = _
    rw [zip,Test.f_push,Test.f_push,push_push,push_push,
      show (ev : S →* S).comp (color e) = (color e).comp ev from
        MonoidHom.ext fun _ => place_color ..,
      show (od : S →* S).comp (color d) = (color d).comp od from
        MonoidHom.ext fun _ => place_color ..,
      ← push_push,← push_push,h.rk_disjoint he,Env.rk_ev,Env.rk_od]

open MeasureTheory Filter MeasurableSpace

@[instance_reducible] def probed : MeasurableSpace K := generateFrom {E | ∃ p, Probe E p}

omit [TensorMeasured A] in
theorem probed_le : (probed : MeasurableSpace K) ≤ cubeMeas :=
  generateFrom_le (by rintro _ ⟨p,h⟩; exact h.measurable)

theorem obs_measurable (c : Compression Λ ℕ A) (t : Test S A) :
    Measurable[probed] (obs t) := by
  apply measurable_of_Ici
  intro u
  rcases le_or_gt u 0 with h|h
  · rw [Set.eq_univ_of_forall (fun z => show z ∈ obs t ⁻¹' Set.Ici u from
      h.trans (obs_nonneg _ _))]
    exact .univ
  rcases le_or_gt u 1 with g|g
  · exact GenerateMeasurable.basic _ (c.threshold t h g)
  · rw [Set.eq_empty_of_forall_notMem (fun z => show z ∉ obs t ⁻¹' Set.Ici u from
      ((obs_le_one _ _).trans_lt g).not_ge)]
    exact @MeasurableSet.empty _ probed

private theorem extend_probed (μ ν : Measure K) [IsFiniteMeasure μ]
    (h : ∀ E p, Probe E p → μ E = ν E) {E} (he : MeasurableSet[probed] E) : μ E = ν E := by
  refine ext_on_measurableSpace_of_generate_finite _ _ ?_ probed_le rfl ?_
    (h _ _ Probe.univ) he
  · rintro _ ⟨p,hp⟩; exact h _ _ hp
  · rintro _ ⟨p,hp⟩ _ ⟨q,hq⟩ _
    exact ⟨_,hp.inter hq⟩

structure Shower (Λ : Type) (A : Ac.{0}) [Abel A] [Measured A] [Tensor A] [TensorMeasured A] where
  raw : Cube (Slots Λ ℕ) A
  s : Spectrum raw
  disp : Dispersal raw
  compr : Compression Λ ℕ A

namespace Shower

variable (d : Shower Λ A)

theorem same (e : ℕ ↪ ℕ) {E : Set K} (he : MeasurableSet[probed] E) :
    d.s.μ (project e ⁻¹' E) = d.s.μ E := by
  have m := (continuous_project (Λ := Λ) (A := A) e).measurable
  rw [← Measure.map_apply m (probed_le E he)]
  refine extend_probed _ _ (fun U p h => ?_) he
  rw [Measure.map_apply m h.measurable]
  rw [← ofReal_measureReal (μ := d.s.μ) (s := U),
      ← ofReal_measureReal (μ := d.s.μ) (s := project e ⁻¹' U)]
  congr 1
  have hl := d.s.capture (h.lift e)
  simp_rw [← obs_project,d.disp.symmetry] at hl
  exact tendsto_nhds_unique hl (d.s.capture h)

private theorem step (e : ℕ ↪ ℕ) (G : Set K) (c : ENNReal)
    (h : ∀ E p, Probe E p → d.s.μ (project e ⁻¹' E ∩ G) = d.s.μ E * c)
    {E} (he : MeasurableSet[probed] E) : d.s.μ (project e ⁻¹' E ∩ G) = d.s.μ E * c := by
  have m := (continuous_project (Λ := Λ) (A := A) e).measurable
  rw [← Measure.restrict_apply ((probed_le E he).preimage m),
    ← Measure.map_apply m (probed_le E he),mul_comm]

  change _ = (c • d.s.μ) E
  refine extend_probed _ _ (fun U p hp => ?_) he
  rw [Measure.map_apply m hp.measurable,
    Measure.restrict_apply (hp.measurable.preimage m),h U p hp,mul_comm]
  rfl

theorem independent {e f : ℕ ↪ ℕ} (h : Disjoint (Set.range e) (Set.range f))
    {E F : Set K} (he : MeasurableSet[probed] E) (hf : MeasurableSet[probed] F) :
    d.s.μ (project e ⁻¹' E ∩ project f ⁻¹' F) = d.s.μ E * d.s.μ F := by
  refine d.step _ _ _ (fun U p hp => ?_) he
  rw [Set.inter_comm,mul_comm]
  refine d.step _ _ _ (fun V q hq => ?_) hf
  have hl := d.s.capture ((hq.lift f).inter (hp.lift e))
  simp_rw [d.disp.factor h.symm] at hl
  rw [← ofReal_measureReal (μ := d.s.μ) (s := project f ⁻¹' V ∩ _),
    tendsto_nhds_unique hl ((d.s.capture hq).mul (d.s.capture hp)),
    ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal,ofReal_measureReal]

end Shower

end OAI.Probability.Langlands.Amal
