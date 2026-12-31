module

public import OAI.NumberTheory.Langlands.Flath
public import OAI.NumberTheory.Langlands.HilbRep.Slice
public import OAI.NumberTheory.Langlands.SphericalLine
import OAI.NumberTheory.Langlands.MGL.Topology
import OAI.NumberTheory.Langlands.HilbRep.HilbRepAverage

/-!
# A factorizable matrix coefficient

Suppose the restriction to each factor is isotypic. Choose local
unit vectors, spherical when possible. Begin with a vector fixed by
tail K's; then by spherical multiplicity one, it lies in the chosen
slice at almost all places. Impose finitely many more slice conditions
successively and get a global unit vector with factorizable coefficient.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.HilbRep.Flath

open Filter Topology MGL
open scoped InnerProductSpace

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

abbrev AGroup (F : Type) [Field F] [NumberField F] (n : ℕ) := MGL n (Adele F)

variable (π : HilbDual (AGroup F n))

abbrev atPlace (v : Place F) := π.rep.comp (single v) (continuous_single v)

def Isotypic : Prop :=
  ∀ v, (atPlace π v).SpannedBy (π.loc v).rep

def Preferred (A : AutoFamily F n) (u : A.Vectors) : Prop :=
  ∀ v, ‖u v‖ = 1 ∧ ((A v).rep.fixed (maxK n v.Comp) ≠ ⊥ →
    u v ∈ (A v).rep.fixed (maxK n v.Comp))

def factCoeff (A : AutoFamily F n) (u : A.Vectors) (g : AGroup F n) : ℂ :=
  ∏ᶠ v, ⟪u v, (A v).rep.ρ (eval v g) (u v)⟫_ℂ

private lemma norm_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Nontrivial E] : ∃ x : E, ‖x‖ = 1 :=
  letI := NormedSpace.restrictScalars ℝ ℂ E
  exists_norm_eq E zero_le_one

theorem exists_preferred (A : AutoFamily F n) : ∃ u, Preferred A u := by
  suffices ∀ v, ∃ x : (A v).rep, ‖x‖ = 1 ∧ ((A v).rep.fixed (maxK n v.Comp) ≠ ⊥ →
      x ∈ (A v).rep.fixed (maxK n v.Comp)) from Classical.skolem.mp this
  intro v
  let V := (A v).rep.fixed (maxK n v.Comp)
  by_cases h : V ≠ ⊥
  · have := (Submodule.nontrivial_iff_ne_bot (p := V)).mpr h
    obtain ⟨x,hx⟩ := norm_one (E := V)
    exact ⟨x,hx,fun _ => x.property⟩
  · obtain ⟨x,hx⟩ := norm_one (E := (A v).rep)
    exact ⟨x,hx,fun he => (h he).elim⟩

private theorem exists_tail :
    ∃ x : π.rep, x ≠ 0 ∧
      ∀ᶠ v in cofinite, x ∈ (atPlace π v).fixed (maxK n v.Comp) := by
  obtain ⟨x,hx⟩ := norm_one (E := π.rep)
  have ht : Tendsto (fun g => π.rep.ρ g x) (𝓝 1) (𝓝 x) := by
    simpa only [ρ_one] using (π.rep.continuous_ρ x).tendsto 1
  obtain ⟨s,hs⟩ := exists_finset_tail (ht (Metric.closedBall_mem_nhds x
    (by norm_num : (0:ℝ) < 1/2)))
  let J := adelK n F ⊓ away n (s : Set _)
  have : CompactSpace J := isCompact_iff_compactSpace.mp
    ((isCompact_adelK n F).inter_right (isClosed_away _))
  let y := (π.rep.res J).avg x
  have hd : dist y x ≤ 1/2 := (π.rep.res J).dist_avg_le
    (fun g => hs _ g.property.1 (mem_away.mp g.property.2))
  refine ⟨y,fun he => ?_,?_⟩
  · rw [he,dist_zero_left,hx] at hd
    norm_num at hd
  · have hs : ∀ᶠ v in cofinite, v ∉ s := s.finite_toSet.eventually_cofinite_notMem
    filter_upwards [hs] with v hv
    intro a ha
    refine π.rep.avg_mem_fixed J x (single v a)
      ⟨mem_adelK.mpr ?_, mem_away.mpr ?_⟩
    · intro w
      rcases eq_or_ne w v with rfl|hne
      · rwa [eval_single]
      · rw [eval_single_of_ne hne]
        exact (maxK ..).one_mem
    · intro w hw
      exact eval_single_of_ne (fun e : w = v => hv (e ▸ hw)) _

variable {π} {u : π.loc.Vectors}

private abbrev sliceAt (u : π.loc.Vectors) (v : Place F) : Submodule ℂ π.rep :=
  (atPlace π v).slice (π.loc v) (u v)

private theorem preferred_ne (hu : Preferred π.loc u) (v) : u v ≠ 0 :=
  norm_ne_zero_iff.mp ((hu v).1.symm ▸ one_ne_zero)

private theorem tail [HasSphericalLine] (h : Isotypic π) (hu : Preferred π.loc u) :
    ∃ x : π.rep, x ≠ 0 ∧
      ∀ᶠ v in cofinite, u v ∈ (π.loc v).rep.fixed (maxK n v.Comp) ∧ x ∈ sliceAt u v := by
  obtain ⟨x,hx,ht⟩ := exists_tail π
  refine ⟨x,hx,?_⟩
  rw [Place.eventually_iff_finite] at ht ⊢
  filter_upwards [ht] with w hw
  let v := w.toPlace
  let V := (π.loc v).rep.fixed (maxK n v.Comp)
  have mem (L : π.rep →L[ℂ] (π.loc v).rep) (hL : (atPlace π v).Intertwines (π.loc v).rep L) :
      L x ∈ V := fun g hg => (hL g x).symm.trans (congrArg L (hw g hg))
  have hm : u v ∈ V := by
    obtain ⟨L,hL,hn⟩ := h v x hx
    exact (hu v).2 (fun he => hn (he.le (mem L hL)))
  refine ⟨hm, Slice.mem.mpr fun L hL => ?_⟩
  obtain ⟨c,hc⟩ := (π.loc v).spherical_line hm (mem L hL) (preferred_ne hu v)
  exact ⟨c,hc.symm⟩

private theorem slice_stable {x : π.rep} {v : Place F} (hx : x ∈ sliceAt u v)
    {g : AGroup F n} (hg : eval v g = 1) : π.rep.ρ g x ∈ sliceAt u v := by
  refine Slice.stable (fun a y => ?_) hx
  have he : g * single v a = single v a * g := by
    apply ext_eval
    intro w
    rw [map_mul,map_mul]
    rcases eq_or_ne w v with rfl|hne
    · rw [hg,one_mul,mul_one]
    · rw [eval_single_of_ne hne,one_mul,mul_one]
  change π.rep.ρ g (π.rep.ρ (single v a) y) = π.rep.ρ (single v a) (π.rep.ρ g y)
  rw [← ρ_mul,he,ρ_mul]

private theorem impose_all (h : Isotypic π) (hu : Preferred π.loc u)
    (s : Finset (Place F)) (h0 : (⨅ v ∉ s, sliceAt u v) ≠ ⊥) :
    (⨅ v, sliceAt u v) ≠ ⊥ := by
  classical
  induction s using Finset.induction with
  | empty => simpa using h0
  | @insert v s _ ih =>
    let V := ⨅ w ∉ insert v s, sliceAt u w
    have hc : IsClosed (V : Set π.rep) := by
      simp only [V,Submodule.coe_iInf]
      exact isClosed_iInter fun _ => isClosed_iInter fun _ => Slice.closed
    have hv : (atPlace π v).Stable V := by
      intro a x hx
      simp only [V,Submodule.mem_iInf] at hx ⊢
      intro w hw
      have hne : w ≠ v := ne_of_mem_of_not_mem (Finset.mem_insert_self v s) hw |>.symm
      exact slice_stable (hx w hw) (eval_single_of_ne hne a)
    have hn : V ⊓ sliceAt u v ≠ ⊥ := Slice.impose (π.unitary.comp _ (continuous_single v)) (h v)
      (preferred_ne hu v) V hc hv h0
    have hle : V ⊓ sliceAt u v ≤ ⨅ w ∉ s, sliceAt u w := by
      refine le_iInf₂ fun w hw => ?_
      rcases eq_or_ne w v with rfl|hne
      · exact inf_le_right
      · have : w ∉ insert v s := by simp [hne,hw]
        exact inf_le_left.trans (iInf₂_le w this)
    exact ih (fun he => hn (le_bot_iff.mp (hle.trans he.le)))

private theorem cut_coeff (h : Isotypic π) (hu : Preferred π.loc u)
    {x : π.rep} (hx : ‖x‖ = 1) (hm : ∀ v, x ∈ sliceAt u v)
    (s : Finset (Place F)) (g : AGroup F n) :
    ⟪x, π.rep.ρ (cut s g) x⟫_ℂ =
      ∏ v ∈ s, ⟪u v, (π.loc v).rep.ρ (eval v g) (u v)⟫_ℂ := by
  classical
  induction s using Finset.induction with
  | empty => simp [inner_self_eq_norm_sq_to_K,hx]
  | @insert v s hv ih =>
    rw [Finset.prod_insert hv,Finset.coe_insert,cut_insert hv,ρ_mul,← ih]
    exact Slice.coeff (π.unitary.comp _ (continuous_single v)) (h v) (hu v).1 (hm v)
      (slice_stable (hm v) (eval_cut_of_notMem g hv)) _

private theorem eventually_finprod {ι : Type} {f : ι → ℂ}
    (h : ∀ᶠ i in cofinite, f i = 1) :
    ∀ᶠ s : Finset ι in atTop, ∏ i ∈ s, f i = ∏ᶠ i, f i := by
  have hf : (Function.mulSupport f).Finite := eventually_cofinite.mp h
  filter_upwards [eventually_ge_atTop hf.toFinset] with s hs
  exact (finprod_eq_prod_of_mulSupport_subset _ (fun _ hi => hs (hf.mem_toFinset.mpr hi))).symm

theorem moment [HasSphericalLine] (h : Isotypic π) (hu : Preferred π.loc u) :
    (∀ᶠ v in cofinite, u v ∈ (π.loc v).rep.fixed (maxK n v.Comp)) ∧
    ∃ x : π.rep, ‖x‖ = 1 ∧ ∀ g, ⟪x,π.rep.ρ g x⟫_ℂ = factCoeff π.loc u g := by
  obtain ⟨y,hy,ht⟩ := tail h hu
  refine ⟨ht.mono (fun _ hv => hv.1), ?_⟩
  let V := ⨅ v, sliceAt u v
  have hn : V ≠ ⊥ := by
    have hf : {v | y ∉ sliceAt u v}.Finite :=
      eventually_cofinite.mp (ht.mono fun _ hv => hv.2)
    refine impose_all h hu hf.toFinset (fun he => hy (he.le ?_))
    simp only [Submodule.mem_iInf]
    exact fun v hv => Classical.byContradiction (fun h => hv (hf.mem_toFinset.mpr h))
  have := Submodule.nontrivial_iff_ne_bot.mpr hn
  obtain ⟨x,hx⟩ := norm_one (E := V)
  have hm := Submodule.mem_iInf _ |>.mp x.property
  refine ⟨x,hx,fun g => ?_⟩
  have htend : Tendsto (fun s : Finset (Place F) => ⟪x.val,π.rep.ρ (cut s g) x⟫_ℂ)
      atTop (𝓝 ⟪x.val,π.rep.ρ g x⟫_ℂ) :=
    ((continuous_const.inner (π.rep.continuous_ρ x)).tendsto g).comp (tendsto_cut g)
  refine tendsto_nhds_unique htend (tendsto_const_nhds.congr' ?_)
  apply EventuallyEq.symm
  simp only [cut_coeff h hu (x := x.val) hx hm]
  apply eventually_finprod
  filter_upwards [ht,eventually_maxK g] with v hv hg
  rw [hv.1 _ hg,inner_self_eq_norm_sq_to_K,(hu v).1]
  simp

end OAI.NumberTheory.Langlands.HilbRep.Flath
