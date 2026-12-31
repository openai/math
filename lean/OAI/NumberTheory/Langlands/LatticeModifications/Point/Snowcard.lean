module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Icicle

/-!
# Snowcards

Finite menu for slope diversion. The cards are fixed before choosing
microscope or actual annual data.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Terrain Supply Rates _root_.Filter _root_.Topology EN

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
  {D : Dress} {m : Micro}


/-- Near-bank prescription. -/
structure Snowcard (S : FieldSetup F) where
  mass : S.clock.Osc → ℝ
  nonneg : 0 ≤ mass

namespace Snowcard

variable (c : Snowcard S)

instance : Zero (Snowcard S) := ⟨⟨0,le_rfl⟩⟩

abbrev I := {i // 0 < c.mass i}
abbrev panel (i : c.I) := i.val.1

instance : IsEmpty (I (0 : Snowcard S)) :=
  ⟨fun i => (lt_irrefl (0:ℝ)) i.property⟩

lemma sum (w : S.clock.Osc → ℝ) (hw : ∀ i, c.mass i = 0 → w i = 0) :
    ∑ i : c.I, w i.val = ∑ i, w i :=
  by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < c.mass i) w]
    symm
    exact add_eq_left.mpr (Finset.sum_eq_zero fun i _ =>
      hw _ (le_antisymm (not_lt.mp i.property) (c.nonneg _)))

def loss (θ α : ℝ) (i : S.clock.Osc) := θ * α * c.mass i

end Snowcard

namespace Antenna

variable [GenericKit.{0}] (a : Antenna S B b f t)

def pulseWeight (i : S.clock.Osc) := a.s.blot.w i.1

def feeCap (θ α : ℝ) (c : Snowcard S) (i : S.clock.Osc) :=
  α * c.mass i / (S.clock.speed a.finalColor i.1 * θ)

lemma feeCap_zero (θ α : ℝ) : a.feeCap θ α 0 = 0 := by
  ext
  simp [feeCap,show (0:Snowcard S).mass = 0 from rfl]


def insurance (θ α : ℝ) (c : Snowcard S) :=
  ∑ i : c.I, θ^3 * (a.span (c.panel i) * c.loss θ α i.val)

lemma insurance_eq {θ : ℝ} (hθ : 0 < θ) (α : ℝ) (c : Snowcard S) :
    a.insurance θ α c = θ^5 * (a.pulseWeight ⬝ᵥ a.feeCap θ α c) := by
  unfold insurance Snowcard.panel dotProduct
  rw [c.sum (fun i => θ^3 * (a.span i.1 * c.loss θ α i)), Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro i _
    have := a.speed_pos i.1
    rw [pulseWeight, ← a.span_speed, feeCap, Snowcard.loss]
    field_simp
  · intro i e
    simp [Snowcard.loss,e]

lemma card_for {θ α} (hθ : 0 < θ) (hα : 0 < α) {q} (hq : 0 ≤ q) :
    ∃ c, a.feeCap θ α c = q := by
  let c : Snowcard S := ⟨fun i => q i * (S.clock.speed a.finalColor i.1 * θ) / α,
    fun i => div_nonneg (mul_nonneg (hq i) (mul_pos (a.speed_pos _) hθ).le) hα.le⟩
  refine ⟨c, funext fun i => ?_⟩
  have := a.speed_pos i.1
  simp only [feeCap,c]
  field_simp

lemma pocket_margin {μ} (h : a.s.u < μ) :
    ∃ θ ∈ Set.Ioo (0:ℝ) 1, a.s.u < θ^6 * μ := by
  have lim : Tendsto (fun θ : ℝ => θ^6 * μ) (𝓝[<] 1) (𝓝 μ) := by
    have t : Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1) := nhdsWithin_le_nhds
    simpa using (t.pow 6).mul_const μ
  exact ((eventually_mem_set.mpr (Ioo_mem_nhdsLT zero_lt_one)).and
    (lim.eventually (lt_mem_nhds h))).exists

lemma pocket {μ} (h : a.s.u < μ) {θ α} (hθ : θ ∈ Set.Ioo (0:ℝ) 1)
    (margin : a.s.u < θ^6 * μ) (hα : 0 < α) :
    ∃ F : Finset (Snowcard S),
      (∀ c ∈ F, a.s.u < a.insurance θ α c) ∧
      ∀ k, 0 ≤ k → μ ≤ a.pulseWeight ⬝ᵥ k → ∃ c ∈ F, a.feeCap θ α c ≤ k := by
  let w := a.pulseWeight
  have hw (i) : 0 < w i := a.w_pos _
  have hm := a.s.pos.trans h
  let K := {k | 0 ≤ k ∧ w ⬝ᵥ k = μ}
  have hc : IsCompact K := by
    have hK : IsClosed K := isClosed_Ici.inter
      (isClosed_eq (by unfold dotProduct; fun_prop) continuous_const)
    refine (isCompact_Icc (a := 0) (b := fun i => μ / w i)).of_isClosed_subset hK ?_
    rintro k ⟨hk,hk'⟩
    refine ⟨hk,fun i => (le_div_iff₀' (hw i)).mpr ?_⟩
    rw [← hk']
    exact Finset.single_le_sum (f := fun i => w i * k i)
      (fun j _ => mul_nonneg (hw j).le (hk j)) (Finset.mem_univ i)
  let I := {c // a.s.u < a.insurance θ α c}
  let U (c : I) :=
    ⋂ i : {i // 0 < a.feeCap θ α c.val i},
      {x : S.clock.Osc → ℝ | a.feeCap θ α c.val i.val < x i.val}
  have cover : K ⊆ ⋃ c, U c := by
    rintro k ⟨hk,hk'⟩
    obtain ⟨c,e⟩ := a.card_for hθ.1 hα (smul_nonneg hθ.1.le hk)
    have hi : a.s.u < a.insurance θ α c := by
      rw [a.insurance_eq hθ.1,e,dotProduct_smul,show a.pulseWeight = w from rfl,hk',
        smul_eq_mul,← mul_assoc,← pow_succ]
      exact margin
    refine Set.mem_iUnion.mpr ⟨⟨c,hi⟩,Set.mem_iInter.mpr fun i => ?_⟩
    have hp : 0 < a.feeCap θ α c i.val := i.property
    change a.feeCap θ α c i.val < k i.val
    rw [show a.feeCap θ α c i.val = θ * k i.val from congrFun e i.val] at hp ⊢
    exact mul_lt_of_lt_one_left (pos_of_mul_pos_right hp hθ.1.le) hθ.2
  classical
  obtain ⟨G,hG⟩ := hc.elim_finite_subcover U
    (fun _ => isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_apply _)) cover
  refine ⟨G.image Subtype.val,?_,?_⟩
  · intro c hc
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hc
    exact c.property
  intro k hk fee
  change μ ≤ w ⬝ᵥ k at fee
  let t := μ/(w ⬝ᵥ k)
  have hd := hm.trans_le fee
  have htk : t • k ∈ K :=
    ⟨smul_nonneg (div_nonneg hm.le hd.le) hk,
      by rw [dotProduct_smul]; exact div_mul_cancel₀ _ hd.ne'⟩
  obtain ⟨c,hc,mem⟩ := Set.mem_iUnion₂.mp (hG htk)
  refine ⟨c.val,Finset.mem_image_of_mem _ hc,fun i => ?_⟩
  rcases lt_or_ge 0 (a.feeCap θ α c.val i) with hp | hp
  · have hs : a.feeCap θ α c.val i < t * k i :=
      Set.mem_iInter.mp mem ⟨i,hp⟩
    exact hs.le.trans (mul_le_of_le_one_left (hk i) ((div_le_one hd).mpr fee))
  · exact hp.trans (hk i)

end Antenna
end OAI.NumberTheory.Langlands.LatticeModifications.Point
