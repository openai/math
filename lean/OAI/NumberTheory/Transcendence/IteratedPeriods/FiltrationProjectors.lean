module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.ComparisonFamily
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Sum
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Tens

/-!
# Projectors of de Rham filtrations

A projector for a step of a tensor filtration can be built from finitely
many projectors of the factors. Local projector families also control
the ranks and boundedness of the de Rham filtration.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Groups Matrix MumfordTate.Spec
open scoped Kronecker

variable {n m : Type} [Fintype n] [Fintype m]

namespace FiltrationProjectors

section

variable {A : Matrix n n ℂ} {S : Submodule ℂ (n → ℂ)}

lemma fromBlocks_sumSub (h : Projects A S) {B : Matrix m m ℂ} {T : Submodule ℂ (m → ℂ)}
    (g : Projects B T) :
    Projects (fromBlocks A 0 0 B) (sumSub S T) where
  mem v := by
    rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add, mem_sumSub]
    exact ⟨h.mem _, g.mem _⟩
  fix v hv := by
    obtain ⟨hl, hr⟩ := mem_sumSub.mp hv
    rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add, h.fix _ hl, g.fix _ hr]
    ext (_ | _) <;> rfl

lemma transpose_complement_dotPerp [DecidableEq n] (h : Projects A S) :
    Projects (1 - Aᵀ) (dotPerp S) where
  mem v := mem_dotPerp.mpr fun w hw => by
    rw [sub_mulVec, one_mulVec, sub_dotProduct, mulVec_transpose, ← dotProduct_mulVec,
        h.fix _ hw, sub_self]
  fix v hv := by
    have h' : Aᵀ *ᵥ v = 0 := by
      ext i
      have := mem_dotPerp.mp hv _ (h.mem (Pi.single i 1))
      rw [dotProduct_mulVec, ← mulVec_transpose] at this
      simpa using this
    rw [sub_mulVec, one_mulVec, h', sub_zero]

end

/-- Given (not necessarily compatible) projectors onto the steps of two
filtrations, build a projector onto the tensor step using only finitely many
input projectors and polynomial operations. -/
lemma sum_kronecker_convSub {F : ℤ → Submodule ℂ (n → ℂ)} {G : ℤ → Submodule ℂ (m → ℂ)}
    {A : ℤ → Matrix n n ℂ} {B : ℤ → Matrix m m ℂ} {l u p : ℤ} (hlu : l ≤ u)
    (hF : Antitone F) (hG : Antitone G) (hl : F l = ⊤) (hu : F u = ⊥)
    (hA : ∀ i ∈ Finset.Icc l u, Projects (A i) (F i))
    (hB : ∀ i ∈ Finset.Icc l u, Projects (B (p - i)) (G (p - i))) :
    Projects
      (∑ i ∈ Finset.range (u - l).toNat,
        (A (l + i) - A (l + (i + 1 : ℕ))) ⊗ₖ B (p - (l + i)))
      (convSub vecTensor F G p) := by
  let N := (u - l).toNat
  let d (i : ℕ) := l + i
  let T := ∑ i ∈ Finset.range N, (A (d i) - A (d (i + 1))) ⊗ₖ B (p - d i)
  have hd : ∀ i ≤ N, d i ∈ Finset.Icc l u := by
    simp only [d, N, Finset.mem_Icc]
    omega
  change Projects T _
  constructor
  -- Each summand has image in the tensor step.
  · intro v
    induction v using (isTensorProduct_vecTensor (R := ℂ) (m := n) (n := m)).inductionOn with
    | add x y hx hy =>
      rw [mulVec_add]
      exact Submodule.add_mem _ hx hy
    | tmul x y =>
      unfold T
      rw [sum_mulVec]
      refine Submodule.sum_mem _ fun i hi => ?_
      rw [kronecker_mulVec_vecTensor, sub_mulVec]
      rw [Finset.mem_range] at hi
      have hx : A (d i) *ᵥ x - A (d (i + 1)) *ᵥ x ∈ F (d i) :=
        Submodule.sub_mem _ ((hA _ (hd i hi.le)).mem x)
          (hF (by unfold d; omega) ((hA _ (hd (i + 1) hi)).mem x))
      have := apply_mem_convSub vecTensor hx ((hB _ (hd i hi.le)).mem y)
      rwa [add_sub_cancel] at this
  -- On x ⊗ y of total degree p, telescope in A. This works since
  -- every B acts as identity on y unless both adjacent A's fix x.
  · suffices Groups.convSub vecTensor F G p ≤ T.mulVecLin.eqLocus .id from fun _ hv => this hv
    refine convSub_le fun a b hab => Submodule.map₂_le.mpr fun x hx y hy => ?_
    change T *ᵥ vecTensor x y = vecTensor x y
    have hi : A (d N) *ᵥ x = 0 := by
      have := (hA _ (hd N le_rfl)).mem x
      rw [show F (d N) = ⊥ by rw [show d N = u by unfold d N; omega, hu]] at this
      exact this
    have lo : A (d 0) *ᵥ x = x := (hA _ (hd 0 (Nat.zero_le _))).fix _ (by simp [d, hl])
    have tel := Finset.sum_range_sub' (fun i => vecTensor (A (d i) *ᵥ x) y) N
    rw [hi, lo, map_zero, LinearMap.zero_apply, sub_zero] at tel
    unfold T
    rw [sum_mulVec]
    refine Eq.trans ?_ tel
    refine Finset.sum_congr rfl fun i h => ?_
    rw [kronecker_mulVec_vecTensor, sub_mulVec, map_sub, LinearMap.sub_apply]
    rw [Finset.mem_range] at h
    rcases le_or_gt a (d i) with hle | hlt
    · rw [(hB _ (hd i h.le)).fix _ (hG (by omega) hy)]
    · have hstep : d (i + 1) ≤ a := by unfold d at *; omega
      rw [(hA _ (hd i h.le)).fix _ (hF hlt.le hx),
          (hA _ (hd (i + 1) h)).fix _ (hF hstep hx), sub_self, sub_self]

end FiltrationProjectors

open Filter Topology

section persistence

variable [DecidableEq n]

private lemma finrank_le_of_projects {A B : Matrix n n ℂ} {S T : Submodule ℂ (n → ℂ)}
    (hA : Projects A S) (hB : Projects B T)
    (h : IsUnit (1 + (B - A))) :
    Module.finrank ℂ S ≤ Module.finrank ℂ T := by
  let f : S →ₗ[ℂ] T := B.mulVecLin.restrict (fun v _ => hB.mem v)
  refine LinearMap.finrank_le_finrank_of_injective (f := f) ?_
  refine (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_))
  rintro ⟨v, hv⟩ eq
  have hz : B *ᵥ v = 0 := congrArg Subtype.val eq
  apply Subtype.ext
  change v = 0
  apply (mulVec_injective_of_isUnit h)
  rw [mulVec_zero, add_mulVec, sub_mulVec, one_mulVec, hA.fix v hv, hz, add_sub_cancel]

omit [DecidableEq n] in
/-- Continuous families of projectors have locally constant rank. -/
lemma eventually_finrank_eq_of_continuous_projectors {X : Type*} [TopologicalSpace X] {x : X}
    {A : X → Matrix n n ℂ} {S : X → Submodule ℂ (n → ℂ)}
    (hc : ContinuousAt A x) (h : ∀ᶠ y in 𝓝 x, Projects (A y) (S y)) :
    ∀ᶠ y in 𝓝 x, Module.finrank ℂ (S y) = Module.finrank ℂ (S x) := by
  classical
  have unit {f : X → Matrix n n ℂ} (hf : ContinuousAt f x) (hz : f x = 0) :
      ∀ᶠ y in 𝓝 x, IsUnit (1 + f y) := by
    have hd : ContinuousAt (fun y => (1 + f y).det) x :=
      continuous_id.matrix_det.continuousAt.comp (continuousAt_const.add hf)
    filter_upwards [hd.eventually_ne (y := 0) (by simp [hz])] with y hy
    exact (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hy)
  have cx : ContinuousAt (fun _ => A x) x := continuousAt_const
  filter_upwards [h, unit (cx.sub hc) (sub_self _), unit (hc.sub cx) (sub_self _)]
    with y hy hxy hyx
  exact le_antisymm (finrank_le_of_projects hy h.self_of_nhds hxy)
    (finrank_le_of_projects h.self_of_nhds hy hyx)

end persistence

namespace ComparisonFamily.IsAnalytic

open scoped Matrix.Norms.Elementwise

variable [DecidableEq n] {ι : Type} [Fintype ι] {U : Set (ι → ℂ)}
  {P : ComparisonFamily U n} {x : ι → ℂ}

lemma eventually_finrank_deRhamFiltration (h : P.IsAnalytic) (hx : x ∈ U) (p : ℤ) :
    ∀ᶠ y in 𝓝 x,
      Module.finrank ℂ ((P.fiber y).FdR id p) = Module.finrank ℂ ((P.fiber x).FdR id p) := by
  obtain ⟨_, ha, hb⟩ := h.filt hx p
  exact eventually_finrank_eq_of_continuous_projectors ha.analyticAt.continuousAt hb

/-- Local boundedness of the de Rham filtration. -/
lemma eventually_bounded_deRhamFiltration (h : P.IsAnalytic) (hx : x ∈ U) :
    ∃ l u, l ≤ u ∧ ∀ᶠ y in 𝓝 x, (P.fiber y).FdR id l = ⊤ ∧ (P.fiber y).FdR id u = ⊥ := by
  obtain ⟨l, hl⟩ := (h.isMHS hx).opposed.topF
  obtain ⟨u, hu⟩ := (h.isMHS hx).opposed.botF
  have top : (P.fiber x).FdR id l = ⊤ := by
    rw [RSys.FdR, hl, RSys.dRSub_eq_glSub, TopHomClass.map_top]
  have bot : (P.fiber x).FdR id u = ⊥ := by
    rw [RSys.FdR, hu, RSys.dRSub_eq_glSub, BotHomClass.map_bot]
  refine ⟨l, max l u, le_max_left .., ?_⟩
  filter_upwards [h.eventually_finrank_deRhamFiltration hx l, h.eventually_finrank_deRhamFiltration hx u]
    with y hy hy'
  constructor
  · exact Submodule.eq_of_le_of_finrank_le le_top (by rw [hy, top])
  · have e : (P.fiber y).FdR id u = ⊥ :=
      (Submodule.eq_of_le_of_finrank_le bot_le (by rw [hy', bot])).symm
    exact bot_unique (((P.fiber y).anti_FdR id (le_max_right ..)).trans e.le)

end ComparisonFamily.IsAnalytic

end OAI.NumberTheory.Transcendence.IteratedPeriods
