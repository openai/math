module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.UniformRecovery
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PanelEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.RecoveryEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.GridChange
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.StrongLimits
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.UniformUltralimits
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SmoothMetrics
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Metric
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Ascoli


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.Recovery

open SurfaceMetric MetricMesh MeshCosts OAI.NumberTheory.Transcendence.Schanuel.CAT Set Filter Family
open scoped Topology NNReal

universe u v w

-- As in TransferProof.frame
lemma frame {g} (h : Good g) : Frame g patch := ⟨h.1, h.2⟩

-- As in MeshCosts.PanelConvergence.charge, MetricVelocity.consequences, etc.
public lemma tendsto_total {A : Type} [Finite A]
    {J : Type*} {l : Filter J} {Y : J → Type*} [∀ j, MetricSpace (Y j)]
    {X : Type*} [MetricSpace X] {g : Cloth A}
    {b : ∀ j, A → ℂ → Y j} {s : A → ℂ → X}
    (h : ∀ i, Tendsto (fun j => energy (g i) (b j i) patch) l (𝓝 (energy (g i) (s i) patch))) :
    Tendsto (fun j => total patch g (b j)) l (𝓝 (total patch g s)) := by
  let := Fintype.ofFinite A
  simp only [total, tsum_fintype]
  exact tendsto_finsetSum _ fun i _ => h i

section Ultra

variable {J : Type u} {U : Ultrafilter J}
variable {Y : J → Type v} [∀ j, MetricSpace (Y j)] {o : ∀ j, Y j}
variable {P : TestPiece} {τ : ∀ j, deck P.q →* (Y j ≃ᵢ Y j)}
  {ρ : deck P.q →* (UL U o ≃ᵢ UL U o)}
  {f : P.T → UL U o} {a r : ∀ j, P.T → Y j} {L K : ℝ≥0}

/-! ### Upstairs convergence criterion -/

lemma upstairs (h : Induces τ ρ) (hf : Equivariant ρ f)
    (ha : ∀ᶠ j in U, Equivariant (τ j) (a j))
    (he : Ends (fun j i => a j ∘ P.lift i) (fun i => f ∘ P.lift i)) :
    UL.LimC a f := by
  intro s t ht
  have hq : IsLocalHomeomorph P.q :=
    P.regular.elim (fun r => r.cover.isLocalHomeomorph) (fun h => h.homeomorph.isLocalHomeomorph)
  -- Following MeshCosts.Warp (Ends.descends) for the selection of a
  -- single face accounting for the converging sequence.
  choose k w hw e using fun j => P.presents.surj (P.q (s j))
  obtain ⟨i, hi⟩ : ∃ i, ∃ᶠ j in U, k j = i :=
    frequently_exists.mp ((Eventually.of_forall fun j => ⟨_, rfl⟩).frequently)
  let b j : patch := ⟨w j, hw j⟩
  have : CompactSpace patch := isCompact_iff_compactSpace.mp isCompact_patch
  have eq : ∀ᶠ j in U, P.q (P.lift i (b j)) = P.q (s j) := by
    filter_upwards [Ultrafilter.frequently_iff_eventually.mp hi] with j hj
    rw [← hj]
    exact (P.lifts.eq _ (b j).prop).trans (e j)
  have c := (P.lifts.continuous i).domRestrict
  have d : Tendsto (fun z : patch => P.q (P.lift i z)) (U.map b) (𝓝 (P.q t)) :=
    tendsto_map'_iff.mpr (((hq.continuous.tendsto t).comp ht).congr' (eq.mono fun _ hj => hj.symm))
  obtain ⟨z, ez, hz⟩ := (hq.continuous.comp c).isProperMap.ultrafilter_le_nhds_of_tendsto d
  have hb : Tendsto b U (𝓝 z) := hz
  obtain ⟨γ, eg⟩ := transitive P.regular (show P.q (P.lift i z) = P.q t from ez)
  have tg : Tendsto (fun j => γ.val (P.lift i (b j))) U (𝓝 t) := by
    rw [← eg]
    exact ((γ.val.continuous.comp c).tendsto z).comp hb
  rw [← eg, hf]
  refine (h γ _ _ ((he.tow i).limC hb)).congr ?_
  obtain ⟨V, opn, mem, inj⟩ := hq.isLocallyInjective t
  filter_upwards [eq, ha, tg.eventually_mem (opn.mem_nhds mem),
    ht.eventually_mem (opn.mem_nhds mem)] with j hj hj' h₁ h₂
  rw [← inj h₁ h₂ ((deck_act γ _).trans hj)]
  exact (hj' γ _).symm

/-! ### Single test piece -/

/-- Lift a raw field to the family equivariantly and pointwise. -/
public lemma raw {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    {q : T → S} (hq : Reg q ∨ IsHomeomorph q)
    {τ : ∀ j, deck q →* (Y j ≃ᵢ Y j)}
    {ρ : deck q →* (UL U o ≃ᵢ UL U o)} {f : T → UL U o}
    (h : Induces τ ρ) (hf : Equivariant ρ f) :
    ∃ r : ∀ j, T → Y j, (∀ j, Equivariant (τ j) (r j)) ∧
      ∀ x, UL.Lim (fun j => r j x) (f x) := by
  obtain ⟨p⟩ := phase hq
  let b j x := (f (p.base x)).rep j
  refine ⟨_, fun j => p.equivariant (τ j) (b j), fun x => ?_⟩
  have e : f x = ρ (p.tag x) (f (p.base (q x))) := by rw [← hf, p.spec]
  rw [e]
  exact h _ _ _ (UL.lim_rep _)

lemma convergence {P : ComponentMesh} {f : P.T → UL U o} {a r : ∀ j, P.T → Y j}
    (hr : ∀ x, UL.Lim (fun j => r j x) (f x))
    (hl : FaceBound P L f) (ha : ∀ᶠ j in U, FaceBound P K (a j))
    (hv : ∀ n, ∀ᶠ j in U, Samples P (r j) n (a j)) :
    Ends (fun j i => a j ∘ P.lift i) (fun i => f ∘ P.lift i) := by
  refine ⟨⟨K, ha⟩, fun i z hz => (hr (P.lift i z)).congr_dist ?_⟩
  -- Upgrade samples to full pointwise convergence using the
  -- Lipschitz bounds on the reconstructed and original fields.
  refine tendsto_order.2 ⟨fun _ h => .of_forall fun _ => h.trans_le dist_nonneg, fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, (L + (K : ℝ)) * (2 * MetricMesh.step n) < ε :=
    (((tendsto_step.const_mul 2).const_mul _).eventually
      (gt_mem_nhds (by simpa using hε))).exists
  obtain ⟨p, hp, hd⟩ := near_bias hz n
  let x := P.lift i z
  let y := P.lift i p.bias
  have h : dist (f x) (f y) + K * dist z p.bias < ε := by
    apply lt_of_le_of_lt (add_le_add_left ((hl i).dist_le_mul _ hz _ hp) _)
    rw [← add_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hd (by positivity)) hn
  filter_upwards [(((hr x).dist (hr y)).add_const _).eventually (gt_mem_nhds h), ha, hv n]
    with j hj hj' hj''
  apply lt_of_le_of_lt (dist_triangle_right _ _ (r j y))
  apply lt_of_le_of_lt (add_le_add le_rfl ?_) hj
  rw [← hj'' i p]
  exact (hj' i).dist_le_mul _ hz _ hp

variable [∀ j, Space (Y j)]

lemma beat {g} (hg : Good g) {b : ∀ j, ℂ → Y j} {s : ℂ → UL U o}
    (h : Tow b s) :
    Beat U (energy g s patch) (fun j => energy g (b j) patch) := by
  obtain ⟨_, t⟩ := h.lip
  have c : FaceConvergence U _ patch b s :=
    ⟨plate_patch, t, fun x hx y hy => (h.point x hx).dist (h.point y hy)⟩
  exact c.beat_energy (frame hg) measurableSet_patch Subset.rfl

lemma simultaneous {A : Type} [Finite A]
    {b : ∀ j, A → ℂ → Y j} {s : A → ℂ → UL U o}
    (h : Ends b s) {g : Cloth A} (hg : g.Smooth)
    (he : Tendsto (fun j => total patch g (b j)) U (𝓝 (total patch g s)))
    (i : A) : PanelConvergence (fun j => b j i) (s i) := by
  obtain ⟨_, t⟩ := h.lip
  have c : Approach U _ patch b s :=
    ⟨t, fun _ _ hx _ hy => (h.point _ _ hx).dist (h.point _ _ hy)⟩
  have d := (consequences plate_patch (fun i => frame (smooth_iff.mp hg i)) c).2 he
  exact ⟨h.tow i, fun hk => d.test_face i measurableSet_patch Subset.rfl
    ((frame hk).test isCompact_patch)⟩

lemma simultaneous_flat
    {A : Type} [Finite A] {b : ∀ j, A → ℂ → Y j} {s : A → ℂ → UL U o}
    (h : Ends b s)
    (he : ∀ n, ∀ᶠ j in U, ∀ i, single (b j i) ≤ single (s i) + MetricMesh.step n) :
    ∀ i, PanelConvergence (fun j => b j i) (s i) := by
  apply simultaneous h smooth_flat
  refine tendsto_total (fun i => tendsto_order.2 ⟨beat good_one (h.tow i), fun x hx => ?_⟩)
  obtain ⟨n, hn⟩ : ∃ n, single (s i) + MetricMesh.step n < x :=
    ((tendsto_step.const_add (single (s i))).eventually (gt_mem_nhds (by rwa [add_zero]))).exists
  exact (he n).mono fun _ hj => (hj i).trans_lt hn

variable [∀ j, CompleteSpace (Y j)]

@[expose] public def Extra (P : ComponentMesh) (o : ∀ j, Y j)
    (τ : ∀ j, deck P.q →* (Y j ≃ᵢ Y j)) : Prop :=
  (∀ γ, ∃ C, ∀ j, dist (o j) (τ j γ (o j)) ≤ C) ∨
    ∃ (b : ∀ j, P.T → Y j) (L : ℝ≥0), (∀ j, Equivariant (τ j) (b j)) ∧
      ∀ j, FaceBound P L (b j)

public structure Fit (P : ComponentMesh) (o : ∀ j, Y j)
    (τ : ∀ j, deck P.q →* (Y j ≃ᵢ Y j)) (a : ∀ j, P.T → Y j) : Prop where
  equiv : ∀ j, Equivariant (τ j) (a j)
  lip : ∀ j, ∃ K, FaceBound P K (a j)
  extra : Extra P o τ → ∃ K, ∀ j, FaceBound P K (a j)

omit [∀ j, CompleteSpace (Y j)] [∀ j, Space (Y j)] in
public lemma fit (P : ComponentMesh) (o : ∀ j, Y j)
    (τ : ∀ j, deck P.q →* (Y j ≃ᵢ Y j))
    (h₀ : ∀ j, ∃ (b : P.T → Y j) (K : ℝ≥0), Equivariant (τ j) b ∧ FaceBound P K b)
    (h₁ : (∀ γ, ∃ C, ∀ j, dist (o j) (τ j γ (o j)) ≤ C) →
      ∃ (b : ∀ j, P.T → Y j) (K : ℝ≥0), (∀ j, Equivariant (τ j) (b j)) ∧
        ∀ j, FaceBound P K (b j)) :
    ∃ b, Fit P o τ b := by
  by_cases h : Extra P o τ
  · obtain ⟨b, L, h₁, h₂⟩ := Or.elim h h₁ id
    exact ⟨b, h₁, fun j => ⟨L, h₂ j⟩, fun _ => ⟨L, h₂⟩⟩
  · choose b K h₁ h₂ using h₀
    exact ⟨b, h₁, fun j => ⟨_, h₂ j⟩, fun e => (h e).elim⟩

variable [Pan.{v}]

lemma strikeCore {P : ComponentMesh}
    {f : P.T → UL U o} {τ : ∀ j, deck P.q →* (Y j ≃ᵢ Y j)}
    {b r : ∀ j, P.T → Y j}
    (rebuild_r : ∀ j n, ∃ w : P.T → Y j, Equivariant (τ j) w ∧
      ∀ i, Rebuilt n (r j ∘ P.lift i) (w ∘ P.lift i))
    (lim : ∀ x, UL.Lim (fun j => r j x) (f x))
    (hb : Fit P o τ b)
    (hl : FaceBound P L f) :
    ∃ a, (∀ᶠ j in U, FaceBound P (L + L + 1) (a j)) ∧ Fit P o τ a ∧
      Ends (fun j i => a j ∘ P.lift i) (fun i => f ∘ P.lift i) ∧
      ∀ i, PanelConvergence (fun j => a j ∘ P.lift i) (f ∘ P.lift i) := by
  obtain ⟨a, h₀, h₁⟩ := approve rebuild_r hl (fun x y => (lim x).dist (lim y)) b
  have bd := (h₁ 0).mono fun _ t => t.bound
  have he := convergence lim hl bd
    (fun n => (h₁ n).mono fun _ t => t.samples)
  refine ⟨a, bd, ?_, he, simultaneous_flat he (fun n => (h₁ n).mono fun _ t => t.cost)⟩
  constructor
  · exact fun j => (h₀ j).elim (fun e => e.symm ▸ hb.equiv j) Trial.equiv
  · exact fun j => (h₀ j).elim (fun e => e.symm ▸ hb.lip j) (fun t => ⟨_, t.bound⟩)
  · intro h
    obtain ⟨K, hK⟩ := hb.extra h
    refine ⟨max K (L + L + 1), fun j i => ?_⟩
    rcases h₀ j with e | t
    · rw [e]
      exact (hK j i).weaken (le_max_left ..)
    · exact (t.bound i).weaken (le_max_right ..)

public lemma igniteCore {P : ComponentMesh}
    {f : P.T → UL U o} {τ : ∀ j, deck P.q →* (Y j ≃ᵢ Y j)}
    {b r : ∀ j, P.T → Y j}
    (rebuild_r : ∀ j n, ∃ w : P.T → Y j, Equivariant (τ j) w ∧
      ∀ i, Rebuilt n (r j ∘ P.lift i) (w ∘ P.lift i))
    (lim : ∀ x, UL.Lim (fun j => r j x) (f x))
    (hb : Fit P o τ b)
    (hl : FaceBound P L f) :
    ∃ a, Fit P o τ a ∧
      Ends (fun j i => a j ∘ P.lift i) (fun i => f ∘ P.lift i) ∧
      ∀ i, PanelConvergence (fun j => a j ∘ P.lift i) (f ∘ P.lift i) := by
  obtain ⟨a, -, ha⟩ := strikeCore (P := P) (b := b) (r := r) rebuild_r lim hb hl
  exact ⟨a, ha⟩

lemma strike (h : Induces τ ρ) (hf : Equivariant ρ f) (hl : FaceBound (asFloor P) L f) :
    ∃ a, (∀ᶠ j in U, FaceBound (asFloor P) (L + L + 1) (a j)) ∧ Fit (asFloor P) o τ a ∧
      Ends (fun j i => a j ∘ P.lift i) (fun i => f ∘ P.lift i) ∧
      ∀ i, PanelConvergence (fun j => a j ∘ P.lift i) (f ∘ P.lift i) := by
  obtain ⟨r, hr, lim⟩ := raw P.regular h hf
  have : ∀ j, Nonempty (Y j) := fun j => ⟨o j⟩
  obtain ⟨b, hb⟩ := fit (asFloor P) o τ
    (fun j => exists_equivariant P.regular P.presents P.lifts (τ j))
    (exists_uniform P.regular P.presents P.lifts o τ)
  exact strikeCore (P := asFloor P) (r := r)
    (fun j => rebuild P.regular P.presents P.lifts (hr j)) lim hb hl

lemma ignite (h : Induces τ ρ) (hf : Equivariant ρ f) (hl : FaceBound (asFloor P) L f) :
    ∃ a, Fit (asFloor P) o τ a ∧
      Ends (fun j i => a j ∘ P.lift i) (fun i => f ∘ P.lift i) ∧
      ∀ i, PanelConvergence (fun j => a j ∘ P.lift i) (f ∘ P.lift i) := by
  obtain ⟨a, -, ha⟩ := strike (P := P) h hf hl
  exact ⟨a, ha⟩

/-! ### Combining finitely many test pieces -/

lemma strike_family {I : Type} [Finite I] (P : I → TestPiece)
    (τ : ∀ j, Monodromy P (Y j)) (ρ : Monodromy P (UL U o))
    (h : ∀ i, Induces (fun j => τ j i) (ρ i))
    (f : ∀ i, (P i).T → UL U o) (hf : ∀ i, Equivariant (ρ i) (f i))
    (hl : FaceLip L (faces P f)) :
    ∃ u, (∀ᶠ j in U, FaceLip (L + L + 1) (faces P (u j))) ∧ Approximations P U o τ f u := by
  choose a bd ha he ht using fun i => strike (P := P i) (L := L)
    (h i) (hf i) (fun x => hl ⟨i, x⟩)
  let u := fun j i => a i j
  -- As in CoverCosts.Branch etc., here also parametrized in a filter.
  have bound (l : Filter J)
      (hl : ∀ i, ∃ K, ∀ᶠ j in l, FaceBound (asFloor (P i)) K (a i j)) :
      ∃ K, ∀ᶠ j in l, FaceLip K (faces P (u j)) := by
    choose C hC using hl
    obtain ⟨K, hK⟩ := Finite.exists_le C
    exact ⟨K, (eventually_all.mpr hC).mono fun _ hj x => (hj x.1 x.2).weaken (hK _)⟩
  have pay : ∀ᶠ j in U, FaceLip (L + L + 1) (faces P (u j)) :=
    (eventually_all.mpr bd).mono fun _ hj x => hj x.1 x.2
  refine ⟨u, pay, fun j i => (ha i).equiv j, ?_, ⟨_, pay⟩, ?_, ?_, ?_⟩
  · intro j
    simpa using bound (pure j) (fun i => by simpa using (ha i).lip j)
  · exact fun i _ _ hs => upstairs (h i) (hf i) (.of_forall (ha i).equiv) (he i) hs
  · unfold fieldEnergy
    exact tendsto_total (fun x => (ht x.1 x.2).energy (smooth_iff.mp (P x.1).smooth x.2))
  · intro d
    have e (i) : Extra (asFloor (P i)) o (fun j => τ j i) := by
      rcases d with h | ⟨b, hb, K, hK⟩
      · exact Or.inl (h i)
      · exact Or.inr ⟨fun j => b j i, K, fun j => hb j i, fun j x => hK j ⟨i, x⟩⟩
    simpa using bound ⊤ (fun i => by simpa using (ha i).extra (e i))

lemma family_ultra {I : Type} [Finite I] (P : I → TestPiece)
    (τ : ∀ j, Monodromy P (Y j)) (ρ : Monodromy P (UL U o))
    (h : ∀ i, Induces (fun j => τ j i) (ρ i))
    (f : ∀ i, (P i).T → UL U o) (hf : ∀ i, Equivariant (ρ i) (f i))
    (hl : FaceLip L (faces P f)) :
    ∃ u, Approximations P U o τ f u := by
  obtain ⟨u, -, hu⟩ := strike_family P τ ρ h f hf hl
  exact ⟨u, hu⟩

/-! ### Input for the ultralimit primitive -/

lemma bundle
    {S T : Type} [TopologicalSpace S] [T2Space S] [TopologicalSpace T]
    {q : T → S} (hq : Reg q ∨ IsHomeomorph q)
    {τ : ∀ j, deck q →* (Y j ≃ᵢ Y j)} {ρ : deck q →* (UL U o ≃ᵢ UL U o)}
    (h : Induces τ ρ)
    {A : Type} [Finite A] {M : Mesh A} {p : A → ℂ → S} (hp : M.Presents p)
    {ℓ : A → ℂ → T} (hℓ : Lifts p q ℓ)
    {f : T → UL U o} (hf : Equivariant ρ f)
    (hl : FaceLip L (fun i => f ∘ ℓ i)) :
    ∃ a : ∀ j, T → Y j, (∀ᶠ j in U, Equivariant (τ j) (a j)) ∧
      Ends (fun j i => a j ∘ ℓ i) (fun i => f ∘ ℓ i) ∧
      ∀ i, PanelConvergence (fun j => a j ∘ ℓ i) (f ∘ ℓ i) := by
  let P : TestPiece := {
    A := A, S := S, T := T, M := M, p := p, g := fun _ _ => 1, q := q, lift := ℓ
    presents := hp, smooth := smooth_flat, regular := hq, lifts := hℓ
  }
  obtain ⟨a, ha, he, ht⟩ := ignite (P := P) h hf hl
  exact ⟨a, .of_forall ha.equiv, he, ht⟩

lemma kindlers (U : Ultrafilter J) (o : ∀ j, Y j) : FaceRecovery U o where
  bundle hq _ _ h _ _ _ _ hp _ hℓ _ hf _ hl := bundle (Or.inl hq) h hp hℓ hf hl
  simultaneous he _ hg h := simultaneous he hg h
  lsc ht _ hg _ hr := beat hg ht _ hr
  piece {A _ M f L} hf hl := by
    obtain ⟨S, _, _, p, hp⟩ := M.exists_presents
    obtain ⟨F, e⟩ := hp.desc hf
    have lift : Lifts p id p := ⟨hp.continuous, fun _ _ _ => rfl⟩
    have hF : Equivariant (p := (id : S → S)) 1 F :=
      fun γ x => congrArg F (deck_act γ x)
    obtain ⟨a, -, he, ht⟩ := bundle (Or.inr (Homeomorph.refl S).isHomeomorph)
      (τ := fun _ => 1) (ρ := 1) (fun _ _ _ h => h) hp lift hF (hl.congr fun i => (e i).symm)
    have he' : Ends (fun j i => a j ∘ p i) f := by
      refine ⟨he.lip, fun i z hz => ?_⟩
      rw [← e i hz]
      exact he.point i z hz
    refine ⟨_, he', .of_forall fun j => hp.fits_comp (a j), fun i => ⟨he'.tow i, fun {g} hg => ?_⟩⟩
    -- Cf. MeshCosts.energy_congr; here as in Fill.congr
    have : energy g (F ∘ p i) patch = energy g (f i) patch :=
      energy_congr_dist interior_ae_patch.symm (fun x hx y hy => by rw [e i hx, e i hy])
    rw [← this]
    exact (ht i).energy hg

end Ultra

public theorem recovery_holds [Pan.{v}] : RecoveryEstimates.{u,v} where
  light U o := kindlers U o

section Unions

variable {X : Type w} [MetricSpace X]
variable {J : Type u} {L : ℝ≥0}

-- Reduce uniform convergence upstairs to pointwise convergence,
-- given equivariance and a facewise Lipschitz bound.
public lemma uniform {P : ComponentMesh} {ρ : deck P.q →* (X ≃ᵢ X)}
    {f : P.T → X} {u : J → P.T → X} {l : Filter J}
    (hf : Equivariant ρ f) (hu : ∀ j, Equivariant ρ (u j))
    (hl : ∀ j, FaceBound P L (u j))
    (ht : ∀ x, Tendsto (fun j => u j x) l (𝓝 (f x))) :
    TendstoUniformly u f l := by
  have : CompactSpace patch := isCompact_iff_compactSpace.mp isCompact_patch
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  let b i : patch → P.T := patch.domRestrict (P.lift i)
  have h i : TendstoUniformly (fun j => u j ∘ b i) (f ∘ b i) l := by
    have he := LipschitzWith.uniformEquicontinuous
      (fun j => u j ∘ b i) L fun j => (hl j i).to_restrict
    -- As in OAI.NumberTheory.Transcendence.Schanuel.D.Ancient.Fold
    have := (he.equicontinuous.tendsto_uniformFun_iff_pi l (f ∘ b i)).mpr
      (tendsto_pi_nhds.mpr fun _ => ht _)
    exact UniformFun.tendsto_iff_tendstoUniformly.mp this
  filter_upwards [eventually_all.mpr fun i => Metric.tendstoUniformly_iff.mp (h i) ε hε] with j hj x
  obtain ⟨i, γ, z, hz, hx⟩ := P.reached x
  rw [← hx, hf, hu, IsometryEquiv.dist_eq]
  exact hj i ⟨z, hz⟩

public lemma take_seq {I : Type} [Finite I] {T : I → Type}
    {u : J → ∀ i, T i → X} {f : ∀ i, T i → X} {E : J → ℝ} {a : ℝ}
    {l : Filter J} [NeBot l] (h : ∀ i, TendstoUniformly (fun j => u j i) (f i) l)
    (ha : Tendsto E l (𝓝 a)) :
    ∃ b : ℕ → J, (∀ i, TendstoUniformly (fun n => u (b n) i) (f i) atTop) ∧
      Tendsto (fun n => E (b n)) atTop (𝓝 a) := by
  let F j := (fun i => UniformFun.ofFun (u j i), E j)
  let g := 𝓝 (fun i => UniformFun.ofFun (f i), a)
  have ht : Tendsto F l g := Tendsto.prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => UniformFun.tendsto_iff_tendstoUniformly.mpr (h i)) ha
  have : (g.comap F).NeBot := NeBot.mono inferInstance (tendsto_iff_comap.mp ht)
  obtain ⟨b, hb⟩ := (g.comap F).exists_seq_tendsto
  have t := tendsto_comap_iff.mp hb
  exact ⟨b, fun i => UniformFun.tendsto_iff_tendstoUniformly.mp (tendsto_pi_nhds.mp t.fst_nhds i),
    t.snd_nhds⟩

variable [Space X]

-- Retraction to a copy, intertwining isometries. As in
-- OAI.NumberTheory.Transcendence.Schanuel.Pairing.Relay (retract), here need equivariance
-- as in OAI.NumberTheory.Transcendence.Schanuel.Circuit.StableTests (retract_run).
lemma back {Z : Type v} [MetricSpace Z] [Space Z] [CompleteSpace Z] [Nonempty Z]
    {e : Z → X} (he : Isometry e) :
    ∃ p : X → Z, LipschitzWith 1 p ∧ (∀ x, Projects (range e) x (e (p x))) ∧
      ∀ (U : Z ≃ᵢ Z) (V : X ≃ᵢ X), (∀ z, e (U z) = V (e z)) → ∀ x, p (V x) = U (p x) := by
  have h := (Geoconvex.range_iso he).projects
    ((completeSpace_iff_isComplete_range he.isUniformInducing).mp inferInstance)
    (range_nonempty _)
  choose p eq using fun x => (h x).mem
  have hp x : Projects (range e) x (e (p x)) := by rw [eq]; exact h x
  refine ⟨p, .of_dist_le_mul fun x y => ?_, hp, fun U V comm x => ?_⟩
  · rw [NNReal.coe_one, one_mul, ← he.dist_eq]
    exact (hp x).contract (hp y)
  · refine (he.injective ((hp _).unique (mem_range_self _) ?_)).symm
    obtain ⟨z, hz⟩ := U.surjective (p (V x))
    rw [← hz, comm, comm, V.dist_eq, V.dist_eq]
    exact (hp x).dist_le (mem_range_self _)

variable {Y : J → Type v} [∀ j, MetricSpace (Y j)] [∀ j, Space (Y j)]

-- Contractions + LSC force convergence of energies.
lemma tendsto_contract {l : Filter J} [NeBot l] {p : ∀ j, X → Y j}
    (hp : ∀ j, LipschitzWith 1 (p j))
    (h : ∀ x y, Tendsto (fun j => dist (p j x) (p j y)) l (𝓝 (dist x y)))
    {g} (hg : Good g) {f : ℂ → X} (hf : LipschitzOnWith L f patch) :
    Tendsto (fun j => energy g (p j ∘ f) patch) l (𝓝 (energy g f patch)) := by
  have lip j := (hp j).comp_lipschitzOnWith hf
  have hc : FaceConvergence l _ patch (fun j => p j ∘ f) f :=
    ⟨plate_patch, .of_forall lip, fun _ _ _ _ => h _ _⟩
  refine tendsto_order.2 ⟨hc.beat_energy (frame hg) measurableSet_patch Subset.rfl,
    fun t ht => .of_forall fun j => lt_of_le_of_lt ?_ ht⟩
  have hf' := locally_of_lipschitzOnWith hf
  refine MeasureTheory.integral_mono_ae
    ((frame hg).integrable isCompact_patch interior_ae_patch.symm (locally_of_lipschitzOnWith (lip j)))
    ((frame hg).integrable isCompact_patch interior_ae_patch.symm hf') ?_
  refine (ae_hasQAt_qField interior_ae_patch.symm hf').mono fun x hx =>
    dirichlet_mono hx (.of_forall fun y => ?_)
  simpa using (hp j).dist_le_mul (f y) (f x)

public lemma projecting [∀ j, CompleteSpace (Y j)] [∀ j, Nonempty (Y j)]
    [Preorder J] [IsDirectedOrder J] [Nonempty J] {e : ∀ j, Y j → X}
    (he : ∀ j, Isometry (e j)) (hm : Monotone (fun j => range (e j)))
    (hd : Dense (⋃ j, range (e j))) :
    ∃ p : ∀ j, X → Y j, (∀ j, LipschitzWith 1 (p j)) ∧
      (∀ j (U : Y j ≃ᵢ Y j) (V : X ≃ᵢ X),
        (∀ z, e j (U z) = V (e j z)) → ∀ x, p j (V x) = U (p j x)) ∧
      (∀ x, Tendsto (fun j => e j (p j x)) atTop (𝓝 x)) ∧
      ∀ {g} {f : ℂ → X} {K}, Good g → LipschitzOnWith K f patch →
        Tendsto (fun j => energy g (p j ∘ f) patch) atTop (𝓝 (energy g f patch)) := by
  choose p hp proj comm using fun j => back (he j)
  have tp (x : X) : Tendsto (fun j => e j (p j x)) atTop (𝓝 x) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨y, hy, hxy⟩ := hd.exists_dist_lt x hε
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    filter_upwards [eventually_ge_atTop j] with k hk
    rw [dist_comm]
    exact ((proj k x).dist_le (hm hk hj)).trans_lt hxy
  exact ⟨p, hp, comm, tp, fun hg hf => tendsto_contract hp
    (fun x y => ((tp x).dist (tp y)).congr fun j => (he j).dist_eq _ _) hg hf⟩

end Unions

public theorem ultralimitRecovery_holds [Pan.{v}] : UltralimitRecovery.{u,v} where
  ultra P J U _ _ _ _ _ τ ρ h f hf L hl _ b refApprox := by
    classical
    obtain ⟨a, bd, ha⟩ := strike_family P τ ρ h f hf hl
    let u (j : J) := if FaceLip (L + L + 1) (faces P (a j)) then a j else b j
    have charge j K (hK : FaceLip K (faces P (b j))) :
        FaceLip (max K (L + L + 1)) (faces P (u j)) := by
      dsimp only [u]
      split
      · next t => exact fun i => (t i).weaken (le_max_right ..)
      · exact fun i => (hK i).weaken (le_max_left ..)
    have same : ∀ᶠ j in U, a j = u j := bd.mono fun _ t => (ite_eq_left t).symm
    refine ⟨u, ?_, charge⟩
    constructor
    · intro j i
      dsimp only [u]
      split
      · exact ha.equivariant j i
      · exact refApprox.equivariant j i
    · intro j
      obtain ⟨K, hK⟩ := refApprox.lip j
      exact ⟨_, charge j K hK⟩
    · obtain ⟨K, hK⟩ := refApprox.bound
      exact ⟨_, hK.mono fun j => charge j K⟩
    · intro i x xs hx
      apply (ha.uniform i x xs hx).congr
      filter_upwards [same] with j hj
      rw [hj]
    · exact ha.tendsto.congr' (same.mono fun _ => congrArg (fieldEnergy P))
    · intro d
      obtain ⟨K, hK⟩ := refApprox.bound_all d
      exact ⟨_, fun j => charge j K (hK j)⟩

public theorem directedRecovery_holds : DirectedRecovery.{u,v,w} where
  union P J _ _ _ Y _ _ _ _ X _ _ _ e he hm hd τ ρ h f hf L hl := by
    obtain ⟨p, hp, comm, tp, energy⟩ := projecting he hm hd
    let u j i := p j ∘ f i
    have eq j i : Equivariant (τ j i) (u j i) :=
      fun γ x => (congrArg _ (hf i γ x)).trans (comm j _ _ (h i γ j) _)
    have lip j : FaceLip (1 * L) (faces P (u j)) :=
      fun ia => (hp j).comp_lipschitzOnWith (hl ia)
    have uni i : TendstoUniformly (fun j => e j ∘ u j i) (f i) atTop :=
      uniform (P := asFloor (P i)) (hf i)
        (fun j γ x => (congrArg (e j) (eq j i γ x)).trans (h i γ j _))
        (fun j a => (he j).lipschitzWith.comp_lipschitzOnWith (lip j ⟨i, a⟩))
        (fun x => tp (f i x))
    have ten : Tendsto (fun j => fieldEnergy P (u j)) atTop (𝓝 (fieldEnergy P f)) :=
      tendsto_total fun ia => energy
        (smooth_iff.mp (P ia.1).smooth ia.2) (hl ia)
    exact ⟨u, eq, by simpa only [one_mul] using lip, uni, ten⟩

public theorem of_prerequisites [Pan.{v}] : Recovery.{u,v,w} where
  ultra P _ _ _ _ _ _ _ τ ρ h f hf _ hl := family_ultra P τ ρ h f hf hl
  uniform_iff P _ _ _ _ _ _ _ h f hf u hu _ hl :=
    ⟨fun ht a z _ => ht _ _ tendsto_const_nhds,
      fun ht _ _ hs => upstairs (P := P) h hf hu ⟨⟨_, hl⟩, ht⟩ hs⟩
  union P J _ _ _ Y _ _ _ _ X _ _ _ e he hm hd τ ρ h f hf L hl := by
    obtain ⟨u, eq, lip, uni, ten⟩ := directedRecovery_holds.union P Y X e he hm hd τ ρ h f hf hl
    exact ⟨u, eq, ⟨_, lip⟩, uni, ten, take_seq uni ten⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.Recovery
