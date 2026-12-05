module

public import OAI.Yamabe.Manifolds.Bundle.LocalFrames
public import OAI.Yamabe.Manifolds.SmoothGroupHom.SmoothHom
public import OAI.Yamabe.Manifolds.SmoothBumps
public import Mathlib.Topology.Compactness.Lindelof
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Smooth.Operations
import OAI.Yamabe.Manifolds.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Group

namespace OAI

/-!
Implementation of principal bundle homotopy invariance by local moves.
-/

open Set Filter Topology

namespace Yamabe.Manifolds.Bundle.HomotopyLifting

/-! ## Countable scheduling -/

lemma lindelof_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y}
    (hs : IsCompact s) (ht : IsLindelof t) :
    IsLindelof (s ×ˢ t) := by
  intro f _ _ hf
  have hmap : map Prod.snd f ≤ 𝓟 t := by
    rw [le_principal_iff, mem_map]
    exact mem_of_superset (le_principal_iff.mp hf) (fun _ h => h.2)
  obtain ⟨y, hy, hfy⟩ := ht hmap
  let g := comap Prod.snd (𝓝 y) ⊓ f
  have : NeBot g := neBot_inf_comap_iff_map'.mpr hfy
  have hmap' : map Prod.fst g ≤ 𝓟 s := by
    rw [le_principal_iff, mem_map]
    apply (show g ≤ f from inf_le_right)
    exact mem_of_superset (le_principal_iff.mp hf) (fun _ h => h.1)
  obtain ⟨x, hx, hgx⟩ := hs hmap'
  refine ⟨(x, y), ⟨hx, hy⟩, ?_⟩
  rw [ClusterPt, nhds_prod_eq, prod_eq_inf, inf_assoc, neBot_inf_comap_iff_map']
  exact hgx

/-- A Lindelöf scheduling lemma: there is a single sequence of moves which
eventually advances the state past one at every point of s. -/
lemma schedule {X M : Type*} [TopologicalSpace X] [Nonempty M]
    {s : Set X} (hs : IsLindelof s)
    (step : M → ℝ × X → ℝ)
    (hc : ∀ m, Continuous (step m))
    (hnn : ∀ m p, 0 ≤ step m p)
    (hm : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ s, ∃ m, 0 < step m p) :
    ∃ sched : ℕ → M, ∀ x ∈ s, ∀ a : ℕ → ℝ, a 0 = 0 →
      (∀ n, a (n+1) = a n + step (sched n) (a n, x)) →
      ∃ n, 1 < a n := by
  obtain ⟨f, hf⟩ := (lindelof_prod isCompact_Icc hs).indexed_countable_subcover
    (fun m => {p | 0 < step m p}) (fun m => isOpen_lt continuous_const (hc m))
    (fun p hp => mem_iUnion.mpr (hm p hp))
  refine ⟨fun n => f (Nat.unpair n).1, ?_⟩
  intro x hx a ha0 ha
  by_contra! hb
  have mon : Monotone a := monotone_nat_of_le_succ fun n => by
    rw [ha]
    exact le_add_of_nonneg_right (hnn ..)
  have bdd : BddAbove (range a) := ⟨1, by rintro _ ⟨n, rfl⟩; exact hb n⟩
  let r := ⨆ n, a n
  have hr : r ∈ Icc (0:ℝ) 1 := ⟨ha0 ▸ le_ciSup bdd 0, ciSup_le hb⟩
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hf (show (r, x) ∈ _ from ⟨hr, hx⟩))
  change 0 < step (f k) (r, x) at hk
  have alim : Tendsto a atTop (𝓝 r) := tendsto_atTop_ciSup mon bdd
  have alimk : Tendsto (Nat.pair k) atTop atTop :=
    tendsto_atTop_mono (Nat.right_le_pair k) tendsto_id
  have ap : Tendsto (fun n => a (Nat.pair k n)) atTop (𝓝 r) := alim.comp alimk
  have ap' : Tendsto (fun n => a (Nat.pair k n+1)) atTop (𝓝 r) :=
    alim.comp ((tendsto_add_atTop_nat 1).comp alimk)
  have ap'' : Tendsto (fun n => a (Nat.pair k n+1)) atTop
      (𝓝 (r + step (f k) (r, x))) := by
    refine (ap.add (((hc (f k)).tendsto (r, x)).comp
      (ap.prodMk_nhds tendsto_const_nhds))).congr ?_
    intro n
    simpa only [Function.comp_apply, Nat.unpair_pair] using (ha (Nat.pair k n)).symm
  exact (lt_add_of_pos_right r hk).ne (tendsto_nhds_unique ap' ap'')

/-- Abstract schedule induction with a payload: assume initial and progress.
Take the stable payload, which locally agrees with a successful state. -/
lemma schedulePayload {X Y : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsLindelof s)
    (Regular : (X → ℝ) → (X → Y) → Prop)
    (init : ∃ b, Regular (fun _ => 0) b)
    (advance : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ s, ∃ f : ℝ × X → ℝ,
      Continuous f ∧ (∀ q, 0 ≤ f q) ∧ 0 < f p ∧
      ∀ a b, Regular a b →
      ∃ c, Regular (fun x => a x + f (a x, x)) c ∧
        ∀ x ∈ s, 1 < a x → c x = b x) :
    ∃ r : X → Y, ∀ x ∈ s, ∃ a b, Regular a b ∧
      ∀ᶠ y in 𝓝[s] x, 1 < a y ∧ r y = b y := by
  classical
  obtain ⟨b₀, h₀⟩ := init
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · exact ⟨b₀, fun _ hx => hx.elim⟩
  let S := Icc (0:ℝ) 1 ×ˢ s
  have : Nonempty S := ((nonempty_Icc.mpr zero_le_one).prod hsne).coe_sort
  choose f hc hnn hpos hg using fun p : S => advance p.1 p.2
  obtain ⟨sched, hsched⟩ := schedule hs f hc hnn fun p hp => ⟨⟨p, hp⟩, hpos _⟩
  let a : ℕ → X → ℝ := Nat.rec (fun _ => 0)
    (fun n a x => a x + f (sched n) (a x, x))
  have ac (n : ℕ) : Continuous (a n) := by
    induction n with
    | zero => exact continuous_const
    | succ n ih => exact ih.add ((hc _).comp (ih.prodMk continuous_id))
  have am (x : X) : Monotone (fun n => a n x) :=
    monotone_nat_of_le_succ fun n => le_add_of_nonneg_right (hnn _ _)
  choose nxt ng ne using hg
  let b : (n : ℕ) → {b // Regular (a n) b} := Nat.rec
    ⟨b₀, h₀⟩ (fun n b => ⟨nxt (sched n) (a n) b.1 b.2, ng ..⟩)
  have const (x : X) (hx : x ∈ s) (n : ℕ) (hn : 1 < a n x) (m : ℕ) (hm : n ≤ m) :
      (b m).1 x = (b n).1 x := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      exact (ne _ _ _ _ x hx (lt_of_lt_of_le hn (am x hm))).trans ih
  have pass (x : X) (hx : x ∈ s) : ∃ n, 1 < a n x :=
    hsched x hx (fun n => a n x) rfl (fun _ => rfl)
  refine ⟨fun x => if h : x ∈ s then (b (pass x h).choose).1 x else b₀ x, ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := pass x hx
  refine ⟨_, _, (b n).2, ?_⟩
  filter_upwards [self_mem_nhdsWithin, (ac n).continuousAt.continuousWithinAt
    (lt_mem_nhds hn)] with y hy hyn
  refine ⟨hyn, ?_⟩
  simp only [dite_eq_left hy]
  rcases le_total n (pass y hy).choose with h | h
  · exact const y hy n hyn _ h
  · exact (const y hy _ (pass y hy).choose_spec _ h).symm

/-! ## Schedule homotopy transport -/

section

private theorem smallRegion {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t k : Set Y} {F : ℝ × X → Y}
    (hF : Continuous F) (hFt : MapsTo F (univ ×ˢ s) t)
    {p : ℝ × X} (hk : k ∈ 𝓝[t] (F p)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ v ∈ 𝓝 p,
      ∀ q ∈ v, q.2 ∈ s → ∀ d ∈ Icc 0 ε, F (q.1 + d, q.2) ∈ k := by
  obtain ⟨u, hu, huk⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hk
  let g (r : (ℝ × X) × ℝ) := F (r.1.1 + r.2, r.1.2)
  have cg : Continuous g :=
    hF.comp ((continuous_fst.fst.add continuous_snd).prodMk continuous_fst.snd)
  have hu' : u ∈ 𝓝 (g (p, 0)) := by simpa [g] using hu
  have hgu := (cg.continuousAt (x := (p, 0))) hu'
  rw [nhds_prod_eq] at hgu
  obtain ⟨v, hv, w, hw, hvw⟩ := mem_prod_iff.mp hgu
  obtain ⟨ε, he, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (nhdsWithin_le_nhds hw)
  exact ⟨ε, he, v, hv, fun q hq hqs d hd =>
    huk ⟨hvw (show (q, d) ∈ v ×ˢ w from ⟨hq, hsub hd⟩), hFt ⟨trivial, hqs⟩⟩⟩

variable {X Y Z : Type*} [TopologicalSpace X] [Space X] [TopologicalSpace Y] [Space Y]
  {s : Set X} {t : Set Y} {n : ℕ∞} [HasSmoothBumps n X] {F : ℝ × X → Y}

/-- A smooth local increase of time c↦c+δ(c, x), small enough
that old and new points stay in k (or δ locally vanishes). -/
private theorem smallStep
    (hF : Smooth n F) (hFt : MapsTo F (univ ×ˢ s) t)
    {k : Set Y} {p : ℝ × X} (hk : k ∈ 𝓝[t] (F p)) :
    ∃ δ : ℝ × X → ℝ, Smooth n δ ∧ (∀ q, 0 ≤ δ q) ∧ 0 < δ p ∧
      ∀ c x, x ∈ s →
        (F (c, x) ∈ k ∧ F (c + δ (c, x), x) ∈ k) ∨ δ =ᶠ[𝓝 (c, x)] 0 := by
  obtain ⟨ε, he, v, hv, hvk⟩ := smallRegion hF.continuous hFt hk
  obtain ⟨f, hf, hfv, hfp, hfr⟩ := HasSmoothBumps.bump (n := n) hv
  let δ (q : ℝ × X) := ε * f q
  have hn (q) : 0 ≤ δ q := mul_nonneg he.le (hfr q).1
  have hp : f p = 1 := hfp.self_of_nhds
  refine ⟨δ, smooth_const.mul hf, hn, mul_pos he (by rw [hp]; exact zero_lt_one), ?_⟩
  intro c x hx
  by_cases h : (c, x) ∈ tsupport δ
  · left
    have hv' : (c, x) ∈ v := hfv (tsupport_mul_subset_right h)
    exact ⟨by simpa only [add_zero] using hvk (c, x) hv' hx 0 ⟨le_rfl, he.le⟩,
           hvk (c, x) hv' hx _ ⟨hn _, mul_le_of_le_one_right he.le (hfr _).2⟩⟩
  · exact Or.inr (notMem_tsupport_iff_eventuallyEq.mp h)

/-- A local condition L on a lift b of f admits relative homotopy transport,
provided there are local transports on the target. Here f is always
globally smooth; L is tested within s. -/
private theorem scheduleHomotopy {b₀ : X → Z} {f₁ : X → Y}
    (L : (X → Y) → (X → Z) → X → Prop)
    (hcongr : ∀ {f g b c x}, x ∈ s →
      g =ᶠ[𝓝[s] x] f → c =ᶠ[𝓝[s] x] b → L f b x → L g c x)
    (htransport : ∀ y ∈ t, ∃ k ∈ 𝓝[t] y, ∃ τ : Y → Y → Z → Z,
      (∀ y z, τ y y z = z) ∧
      ∀ {f g b x}, Smooth n f → MapsTo f s t → Smooth n g → MapsTo g s t →
        x ∈ s → f x ∈ k → g x ∈ k → L f b x →
        L g (fun x => τ (f x) (g x) (b x)) x)
    (hs : IsLindelof s)
    (hF : Smooth n F) (hFt : MapsTo F (univ ×ˢ s) t)
    (hFend : ∀ c, 1 < c → ∀ x, F (c, x) = f₁ x)
    (h₀ : ∀ x ∈ s, L (fun x => F (0, x)) b₀ x) :
    ∃ b, ∀ x ∈ s, L f₁ b x ∧ ((∀ c, F (c, x) = f₁ x) → b x = b₀ x) := by
  let f (a : X → ℝ) (x : X) := F (a x, x)
  have fs {a} (ha : Smooth n a) : Smooth n (f a) :=
    hF.comp (ha.prodMk smooth_id)
  have ft {a} : MapsTo (f a) s t := fun _ hx => hFt ⟨trivial, hx⟩
  let Fixed (x : X) := ∀ c, F (c, x) = f₁ x
  let Regular (a : X → ℝ) (b : X → Z) :=
    Smooth n a ∧ ∀ x ∈ s, L (f a) b x ∧ (Fixed x → b x = b₀ x)
  refine (schedulePayload hs Regular
    ⟨b₀, smooth_const, fun x hx => ⟨h₀ x hx, fun _ => rfl⟩⟩ ?step).imp ?lim
  case lim => -- ambientLimit payload solves at the endpoint
    intro r hr x hx
    obtain ⟨a, b, hg, he⟩ := hr x hx
    have heq : f₁ =ᶠ[𝓝[s] x] f a :=
      he.mono fun y hy => (hFend _ hy.1 y).symm
    have heq' : r =ᶠ[𝓝[s] x] b := he.mono fun _ hy => hy.2
    exact ⟨hcongr hx heq heq' (hg.2 x hx).1,
      fun h => (heq'.self_of_nhdsWithin hx).trans ((hg.2 x hx).2 h)⟩
  case step => -- Local advancement
    intro p hp
    obtain ⟨k, hk, τ, τrefl, τL⟩ := htransport (F p) (hFt ⟨trivial, hp.2⟩)
    obtain ⟨δ, hδ, hn, hp', hδk⟩ := smallStep hF hFt hk
    refine ⟨δ, hδ.continuous, hn, hp', ?_⟩
    rintro a b ⟨ha, hb⟩
    let a' x := a x + δ (a x, x)
    have ha' : Smooth n a' := ha.add (hδ.comp (ha.prodMk smooth_id))
    let b' x := τ (f a x) (f a' x) (b x)
    have same (x) (h : f a' x = f a x) : b' x = b x := by
      unfold b'
      rw [h, τrefl]
    refine ⟨b', ⟨ha', fun x hx => ⟨?_, ?_⟩⟩, ?_⟩
    · rcases hδk (a x) x hx with h | h
      · exact τL (fs ha) ft (fs ha') ft hx h.1 h.2 (hb x hx).1
      · have hd : ∀ᶠ y in 𝓝[s] x, δ (a y, y) = 0 :=
          (ha.continuous.prodMk continuous_id).continuousAt.continuousWithinAt.eventually h
        have heq : f a' =ᶠ[𝓝[s] x] f a := hd.mono fun y hy => by
          unfold f a'
          rw [hy, add_zero]
        exact hcongr hx heq (heq.mono same) (hb x hx).1
    · intro h
      exact (same x ((h _).trans (h _).symm)).trans ((hb x hx).2 h)
    · intro x hx h
      have h' : 1 < a' x := h.trans_le (le_add_of_nonneg_right (hn _))
      exact same x ((hFend _ h' x).trans (hFend _ h x).symm)

/-! ## Transport in adapted frames -/

variable {G H : Type*}
  [Group G] [TopologicalSpace G] [Space G] [SmoothGroup G]
  [Group H] [TopologicalSpace H] [Space H] [SmoothGroup H]
  {ρ : G →G H} {P Q : Bundle Y G} {a : Y → H}

/-- Near any point there are frames in which a is constant. -/
private theorem adaptedFrames {y : Y}
    (hρ : ∃ σ : H → G, SmoothAt n σ 1 ∧ σ 1 = 1 ∧ ∀ᶠ h in 𝓝 1, ρ (σ h) = h)
    (hP : P.RegularWithin n t y) (hQ : Q.RegularWithin n t y)
    (ha : (P.push ρ).SmoothBundleMapWithin (Q.push ρ) n a t y) :
    ∃ (p q : Y → G) (c : H), ∀ᶠ z in 𝓝[t] y,
      P.SmoothFrameWithin n p t z ∧ Q.SmoothFrameWithin n q t z ∧
      (ρ (q z))⁻¹ * a z * ρ (p z) = c := by
  obtain ⟨σ, hσ, _, he⟩ := hρ
  let p := P.frame y
  let q := Q.frame y
  let A (z : Y) := (ρ (q z))⁻¹ * a z * ρ (p z)
  let d (z : Y) := A z * (A y)⁻¹
  have hA : SmoothWithin n A t y := ha.smoothWithin
  have hd : SmoothWithin n d t y := hA.gmul smoothWithin_const
  have heq : d y = 1 := mul_inv_cancel _
  have hσ' : SmoothAt n σ (d y) := heq.symm ▸ hσ
  let q' z := q z * σ (d z)
  have hq' : Q.SmoothFrameWithin n q' t y :=
    smoothFrameWithin_frame.mul (hσ'.smoothWithin.comp hd (mapsTo_univ _ _))
  have hd' : Tendsto d (𝓝[t] y) (𝓝 1) := by
    rw [← heq]
    exact hd.continuousWithinAt
  refine ⟨p, q', A y, ?_⟩
  filter_upwards [hP.eventually_frame, hq'.eventually hQ, hd'.eventually he] with z hp hq hz
  refine ⟨hp, hq, ?_⟩
  unfold q'
  rw [map_mul, hz]
  unfold d A
  group

private theorem scheduleIso {f₀ f₁ : X → Y} {b₀ : X → G}
    (hρ : ∃ σ : H → G, SmoothAt n σ 1 ∧ σ 1 = 1 ∧ ∀ᶠ h in 𝓝 1, ρ (σ h) = h)
    (hP : P.RegularOn n t) (hQ : Q.RegularOn n t)
    (ha : (P.push ρ).SmoothBundleMapOn (Q.push ρ) n a t)
    (hs : IsLindelof s)
    (hF : Smooth n F) (hFt : MapsTo F (univ ×ˢ s) t)
    (hF0 : (fun x => F (0, x)) = f₀)
    (hFend : ∀ c, 1 < c → ∀ x, F (c, x) = f₁ x)
    (h₀ : (P.pull f₀).SmoothBundleMapOn (Q.pull f₀) n b₀ s)
    (h₀a : ∀ x ∈ s, ρ (b₀ x) = a (f₀ x)) :
    ∃ b, (P.pull f₁).SmoothBundleMapOn (Q.pull f₁) n b s ∧
      (∀ x ∈ s, ρ (b x) = a (f₁ x)) ∧
      ∀ x ∈ s, (∀ c, F (c, x) = f₁ x) → b x = b₀ x := by
  subst f₀
  let L f b x := (P.pull f).SmoothBundleMapWithin (Q.pull f) n b s x ∧ ρ (b x) = a (f x)
  refine (scheduleHomotopy L ?_ ?_ hs hF hFt hFend
    (b₀ := b₀) (fun x hx => ⟨h₀ x hx, h₀a x hx⟩)).imp fun b hb =>
    ⟨fun x hx => (hb x hx).1.1, fun x hx => (hb x hx).1.2, fun x hx => (hb x hx).2⟩
  · rintro f g b c x hx he hu ⟨h, ha⟩
    have hxe : g x = f x := he.eq_of_nhdsWithin hx
    refine ⟨?_, by rw [hxe, hu.eq_of_nhdsWithin hx]; exact ha⟩
    apply SmoothWithin.congr_of_eventuallyEq_of_mem h.smoothWithin _ hx
    filter_upwards [he, hu] with y he hu
    simp only [frame_pull, hxe, he, hu]
  · intro y hy
    obtain ⟨p, q, c, he⟩ := adaptedFrames hρ (hP y hy) (hQ y hy) (ha y hy)
    -- Transport in those frames
    refine ⟨_, he, fun z z' b => q z' * ((q z)⁻¹ * b * p z) * (p z')⁻¹, ?_, ?_⟩
    · intro z b
      group
    · rintro f g b x hf hft hg hgt hx ⟨hpf, hqf, hfe⟩ ⟨hpg, hqg, hge⟩ ⟨h, he⟩
      constructor
      · have hcoord := h.coord (hqf.pull hf.smoothWithin hft) (hpf.pull hf.smoothWithin hft)
        exact ((hqg.pull hg.smoothWithin hgt).mul hcoord).mul_inv (hpg.pull hg.smoothWithin hgt)
      · simp only [map_mul, map_inv, he, hfe]
        rw [← hge]
        group

end

/-! ## Cylinder theorem and corollaries -/

variable {X G H : Type*} [TopologicalSpace X] [Space X]
  [Group G] [TopologicalSpace G] [Space G] [SmoothGroup G]
  [Group H] [TopologicalSpace H] [Space H] [SmoothGroup H]
  {n : ℕ∞} [HasSmoothBumps n X] {s : Set X} {ρ : G →G H}

private theorem smoothGroupUnit : SmoothGroup Unit where
  smooth_mul := smooth_const (y := ())
  smooth_inv := smooth_const (y := ())

omit [SmoothGroup G] in
private theorem sectionUnit (π : G →G Unit) :
    ∃ σ : Unit → G, SmoothAt n σ 1 ∧ σ 1 = 1 ∧ ∀ᶠ h in 𝓝 1, π (σ h) = h :=
  ⟨fun _ => 1, smoothAt_const, rfl, .of_forall fun _ => rfl⟩

omit [HasSmoothBumps n X] in
private theorem s_one : SmoothOn n (Prod.mk (1:ℝ)) s :=
  (smooth_const.prodMk smooth_id).smoothOn

omit [TopologicalSpace X] [Space X] in
private theorem m_one : MapsTo (Prod.mk (1:ℝ)) s (Icc 0 1 ×ˢ s) :=
  fun _ hx => ⟨right_mem_Icc.mpr zero_le_one, hx⟩

public theorem extend_cylinder_over {P Q : Bundle (ℝ × X) G} {a : ℝ × X → H} {b₀ : X → G}
    (hρ : ∃ σ : H → G, SmoothAt n σ 1 ∧ σ 1 = 1 ∧ ∀ᶠ h in 𝓝 1, ρ (σ h) = h)
    (hs : IsLindelof s)
    (hP : P.RegularOn n (Icc 0 1 ×ˢ s))
    (hQ : Q.RegularOn n (Icc 0 1 ×ˢ s))
    (ha : (P.push ρ).SmoothBundleMapOn (Q.push ρ) n a (Icc 0 1 ×ˢ s))
    (h₀ : (P.pull (Prod.mk 0)).SmoothBundleMapOn (Q.pull (Prod.mk 0)) n b₀ s)
    (h₀a : ∀ x ∈ s, ρ (b₀ x) = a (0, x)) :
    ∃ b, P.SmoothBundleMapOn Q n b (Icc 0 1 ×ˢ s) ∧
      (∀ p ∈ Icc 0 1 ×ˢ s, ρ (b p) = a p) ∧
      ∀ x ∈ s, b (0, x) = b₀ x := by
  let C := Icc (0:ℝ) 1 ×ˢ s
  have hc : IsLindelof C := lindelof_prod isCompact_Icc hs
  let F : ℝ × (ℝ × X) → ℝ × X :=
    fun p => (p.2.1 * Real.smoothTransition p.1, p.2.2)
  let f₀ : ℝ × X → ℝ × X := fun p => (0, p.2)
  have sm : Smooth n Real.smoothTransition :=
    smooth_iff.mpr Real.smoothTransition.contDiff
  have hF : Smooth n F :=
    (smooth_id.snd.fst.mul (sm.comp smooth_id.fst)).prodMk smooth_id.snd.snd
  have hFt : MapsTo F (univ ×ˢ C) C := by
    rintro ⟨c, t, x⟩ ⟨-, ⟨hl, hr⟩, hx⟩
    exact ⟨⟨mul_nonneg hl (Real.smoothTransition.nonneg _),
      le_trans (mul_le_of_le_one_right hl (Real.smoothTransition.le_one _)) hr⟩, hx⟩
  have hF0 : (fun x => F (0, x)) = f₀ := by funext; simp [F, f₀]
  have hFend : ∀ c, 1 < c → ∀ x, F (c, x) = id x := by
    intro c hc x
    simp [F, Real.smoothTransition.one_of_one_le hc.le]
  have hsn : MapsTo Prod.snd C s := fun _ hx => hx.2
  have h₀' : (P.pull f₀).SmoothBundleMapOn (Q.pull f₀) n (b₀ ∘ Prod.snd) C :=
    h₀.pull smooth_id.snd.smoothOn hsn
  obtain ⟨b, hb, hbρ, hb₀⟩ :=
    scheduleIso hρ hP hQ ha hc hF hFt hF0 hFend h₀' (fun _ hx => h₀a _ hx.2)
  refine ⟨b, hb, hbρ, fun x hx => ?_⟩
  exact hb₀ (0, x) ⟨left_mem_Icc.mpr zero_le_one, hx⟩ (by simp [F])

public theorem extend_cylinder {P Q : Bundle (ℝ × X) G} {b₀ : X → G}
    (hs : IsLindelof s)
    (hP : P.RegularOn n (Icc 0 1 ×ˢ s))
    (hQ : Q.RegularOn n (Icc 0 1 ×ˢ s))
    (h₀ : (P.pull (Prod.mk 0)).SmoothBundleMapOn (Q.pull (Prod.mk 0)) n b₀ s) :
    ∃ b, P.SmoothBundleMapOn Q n b (Icc 0 1 ×ˢ s) ∧ ∀ x ∈ s, b (0, x) = b₀ x := by
  let := smoothGroupUnit
  let π : G →G Unit := 1
  have ha : (P.push π).SmoothBundleMapOn (Q.push π) n (fun _ => ()) (Icc 0 1 ×ˢ s) :=
    fun _ _ => smoothWithin_const (y := ())
  obtain ⟨b, hb, _, hb₀⟩ :=
    extend_cylinder_over (sectionUnit π) hs hP hQ ha h₀ (fun _ _ => rfl)
  exact ⟨b, hb, hb₀⟩

public theorem extend_frame_cylinder_over {Q : Bundle (ℝ × X) G} {a : ℝ × X → H} {b₀ : X → G}
    (hρ : ∃ σ : H → G, SmoothAt n σ 1 ∧ σ 1 = 1 ∧ ∀ᶠ h in 𝓝 1, ρ (σ h) = h)
    (hs : IsLindelof s)
    (hQ : Q.RegularOn n (Icc 0 1 ×ˢ s))
    (ha : (Q.push ρ).SmoothFrameOn n a (Icc 0 1 ×ˢ s))
    (h₀ : (Q.pull (Prod.mk 0)).SmoothFrameOn n b₀ s)
    (h₀a : ∀ x ∈ s, ρ (b₀ x) = a (0, x)) :
    ∃ b, Q.SmoothFrameOn n b (Icc 0 1 ×ˢ s) ∧
      (∀ p ∈ Icc 0 1 ×ˢ s, ρ (b p) = a p) ∧
      ∀ x ∈ s, b (0, x) = b₀ x := by
  have ha' : ((1 : Bundle (ℝ × X) G).push ρ).SmoothBundleMapOn (Q.push ρ) n a (Icc 0 1 ×ˢ s) := by
    rw [push_one]
    exact ha.smoothBundleMapOn
  obtain ⟨b, hb, h⟩ :=
    extend_cylinder_over hρ hs regularOn_one hQ ha' h₀.smoothBundleMapOn h₀a
  exact ⟨b, hb.smoothFrameOn, h⟩

public theorem extend_frame_cylinder {Q : Bundle (ℝ × X) G} {b₀ : X → G}
    (hs : IsLindelof s)
    (hQ : Q.RegularOn n (Icc 0 1 ×ˢ s))
    (h₀ : (Q.pull (Prod.mk 0)).SmoothFrameOn n b₀ s) :
    ∃ b, Q.SmoothFrameOn n b (Icc 0 1 ×ˢ s) ∧ ∀ x ∈ s, b (0, x) = b₀ x := by
  obtain ⟨b, hb, h⟩ := extend_cylinder hs regularOn_one hQ h₀.smoothBundleMapOn
  exact ⟨b, hb.smoothFrameOn, h⟩

public theorem pull_homotopy {Y : Type*} [TopologicalSpace Y] [Space Y]
    {t : Set Y} {f : ℝ × X → Y} {Q : Bundle Y G}
    (hs : IsLindelof s)
    (hQ : Q.RegularOn n t)
    (hf : SmoothOn n f (Icc 0 1 ×ˢ s))
    (hft : MapsTo f (Icc 0 1 ×ˢ s) t) :
    ∃ b, (Q.pull fun x => f (0, x)).SmoothBundleMapOn (Q.pull fun x => f (1, x)) n b s := by
  let C := Icc (0:ℝ) 1 ×ˢ s
  let P := Q.pull f
  have hP : P.RegularOn n C := hQ.pull hf hft
  let r : ℝ × X → ℝ × X := fun p => (0, p.2)
  have hr : SmoothOn n r C := (smooth_const.prodMk smooth_id.snd).smoothOn
  have hm : MapsTo r C C :=
    fun _ hx => ⟨left_mem_Icc.mpr zero_le_one, hx.2⟩
  obtain ⟨b, hb, _⟩ := extend_cylinder hs (hP.pull hr hm) hP smoothBundleMapOn_one
  exact ⟨_, hb.pull s_one m_one⟩

public theorem frame_contractible_over {Q : Bundle X G} {f : ℝ × X → X} {x₀ : X} {a : X → H}
    (hρ : ∃ σ : H → G, SmoothAt n σ 1 ∧ σ 1 = 1 ∧ ∀ᶠ h in 𝓝 1, ρ (σ h) = h)
    (hs : IsLindelof s)
    (hQ : Q.RegularOn n s)
    (hf : SmoothOn n f (Icc 0 1 ×ˢ s))
    (hfs : MapsTo f (Icc 0 1 ×ˢ s) s)
    (_hx : x₀ ∈ s)
    (h₀ : ∀ x ∈ s, f (0, x) = x₀)
    (h₁ : ∀ x ∈ s, f (1, x) = x)
    (ha : (Q.push ρ).SmoothFrameOn n a s)
    (hax : a x₀ ∈ range ρ) :
    ∃ b, Q.SmoothFrameOn n b s ∧ ∀ x ∈ s, ρ (b x) = a x := by
  obtain ⟨g, hg⟩ := hax
  have ha' : ((Q.pull f).push ρ).SmoothFrameOn n (a ∘ f) (Icc 0 1 ×ˢ s) :=
    ha.pull hf hfs
  have hb₀ : ((Q.pull f).pull (Prod.mk 0)).SmoothFrameOn n (fun _ => g) s := by
    intro x hx
    have hsw : SmoothWithin n (fun _ => (Q.frame x₀ x₀)⁻¹ * g) s x := smoothWithin_const
    exact hsw.congr_of_mem (fun y hy => by simp only [frame_pull, h₀ x hx, h₀ y hy]) hx
  obtain ⟨b, hb, hbρ, -⟩ := extend_frame_cylinder_over hρ hs (hQ.pull hf hfs) ha' hb₀
    (fun x hx => by simpa only [Function.comp_apply, h₀ x hx] using hg)
  refine ⟨b ∘ Prod.mk 1, ?_, ?_⟩
  · intro x hx
    have he := (hb.pull s_one m_one x hx).smoothWithin
    exact he.congr_of_mem (fun y hy => by simp only [frame_pull, h₁ x hx, h₁ y hy]) hx
  · intro x hx
    simpa only [Function.comp_apply, h₁ x hx] using hbρ _ (m_one hx)

public theorem frame_contractible {Q : Bundle X G} {f : ℝ × X → X} {x₀ : X}
    (hs : IsLindelof s)
    (hQ : Q.RegularOn n s)
    (hf : SmoothOn n f (Icc 0 1 ×ˢ s))
    (hfs : MapsTo f (Icc 0 1 ×ˢ s) s)
    (hx : x₀ ∈ s)
    (h₀ : ∀ x ∈ s, f (0, x) = x₀)
    (h₁ : ∀ x ∈ s, f (1, x) = x) :
    ∃ b, Q.SmoothFrameOn n b s := by
  let := smoothGroupUnit
  let π : G →G Unit := 1
  have ha : (Q.push π).SmoothFrameOn n (fun _ => ()) s :=
    fun _ _ => smoothWithin_const (y := ())
  obtain ⟨b, hb, _⟩ :=
    frame_contractible_over (sectionUnit π) hs hQ hf hfs hx h₀ h₁ ha ⟨1, rfl⟩
  exact ⟨b, hb⟩

end Yamabe.Manifolds.Bundle.HomotopyLifting

end OAI

namespace OAI

/-!
# Homotopy invariance of principal bundles

 The main theorem `Bundle.extend_cylinder_over` extends a bundle iso on
`{0}×X` to the cylinder `[0,1]×X`, while fixing its projection along a structure-group
epimorphism (for which a smooth local section at identity suffices). The other results
here are simple consequences. In particular, `pull_homotopy` gives an isomorphism of
pullback bundles along two homotopic maps.
-/

public section

open Set Filter Topology

namespace Yamabe.Manifolds.Bundle

variable {X G H : Type*} [TopologicalSpace X] [Space X]
  [Group G] [TopologicalSpace G] [Space G] [SmoothGroup G]
  [Group H] [TopologicalSpace H] [Space H] [SmoothGroup H]
  {n : ℕ∞} [HasSmoothBumps n X] {s : Set X} {ρ : G →G H}

theorem extend_cylinder_over {P Q : Bundle (ℝ × X) G} {a : ℝ × X → H} {b₀ : X → G}
    (hρ : ∃ σ : H → G, SmoothAt n σ 1 ∧ σ 1 = 1 ∧ ∀ᶠ h in 𝓝 1, ρ (σ h) = h)
    (hs : IsLindelof s)
    (hP : P.RegularOn n (Icc 0 1 ×ˢ s))
    (hQ : Q.RegularOn n (Icc 0 1 ×ˢ s))
    (ha : (P.push ρ).SmoothBundleMapOn (Q.push ρ) n a (Icc 0 1 ×ˢ s))
    (h₀ : (P.pull (Prod.mk 0)).SmoothBundleMapOn (Q.pull (Prod.mk 0)) n b₀ s)
    (h₀a : ∀ x ∈ s, ρ (b₀ x) = a (0, x)) :
    ∃ b, P.SmoothBundleMapOn Q n b (Icc 0 1 ×ˢ s) ∧
      (∀ p ∈ Icc 0 1 ×ˢ s, ρ (b p) = a p) ∧
      ∀ x ∈ s, b (0, x) = b₀ x :=
  HomotopyLifting.extend_cylinder_over hρ hs hP hQ ha h₀ h₀a

theorem extend_cylinder {P Q : Bundle (ℝ × X) G} {b₀ : X → G}
    (hs : IsLindelof s)
    (hP : P.RegularOn n (Icc 0 1 ×ˢ s))
    (hQ : Q.RegularOn n (Icc 0 1 ×ˢ s))
    (h₀ : (P.pull (Prod.mk 0)).SmoothBundleMapOn (Q.pull (Prod.mk 0)) n b₀ s) :
    ∃ b, P.SmoothBundleMapOn Q n b (Icc 0 1 ×ˢ s) ∧ ∀ x ∈ s, b (0, x) = b₀ x :=
  HomotopyLifting.extend_cylinder hs hP hQ h₀

theorem extend_frame_cylinder_over {Q : Bundle (ℝ × X) G} {a : ℝ × X → H} {b₀ : X → G}
    (hρ : ∃ σ : H → G, SmoothAt n σ 1 ∧ σ 1 = 1 ∧ ∀ᶠ h in 𝓝 1, ρ (σ h) = h)
    (hs : IsLindelof s)
    (hQ : Q.RegularOn n (Icc 0 1 ×ˢ s))
    (ha : (Q.push ρ).SmoothFrameOn n a (Icc 0 1 ×ˢ s))
    (h₀ : (Q.pull (Prod.mk 0)).SmoothFrameOn n b₀ s)
    (h₀a : ∀ x ∈ s, ρ (b₀ x) = a (0, x)) :
    ∃ b, Q.SmoothFrameOn n b (Icc 0 1 ×ˢ s) ∧
      (∀ p ∈ Icc 0 1 ×ˢ s, ρ (b p) = a p) ∧
      ∀ x ∈ s, b (0, x) = b₀ x :=
  HomotopyLifting.extend_frame_cylinder_over hρ hs hQ ha h₀ h₀a

theorem extend_frame_cylinder {Q : Bundle (ℝ × X) G} {b₀ : X → G}
    (hs : IsLindelof s)
    (hQ : Q.RegularOn n (Icc 0 1 ×ˢ s))
    (h₀ : (Q.pull (Prod.mk 0)).SmoothFrameOn n b₀ s) :
    ∃ b, Q.SmoothFrameOn n b (Icc 0 1 ×ˢ s) ∧ ∀ x ∈ s, b (0, x) = b₀ x :=
  HomotopyLifting.extend_frame_cylinder hs hQ h₀

theorem pull_homotopy {Y : Type*} [TopologicalSpace Y] [Space Y]
    {t : Set Y} {f : ℝ × X → Y} {Q : Bundle Y G}
    (hs : IsLindelof s)
    (hQ : Q.RegularOn n t)
    (hf : SmoothOn n f (Icc 0 1 ×ˢ s))
    (hft : MapsTo f (Icc 0 1 ×ˢ s) t) :
    ∃ b, (Q.pull fun x => f (0, x)).SmoothBundleMapOn (Q.pull fun x => f (1, x)) n b s :=
  HomotopyLifting.pull_homotopy hs hQ hf hft

theorem frame_contractible_over {Q : Bundle X G} {f : ℝ × X → X} {x₀ : X} {a : X → H}
    (hρ : ∃ σ : H → G, SmoothAt n σ 1 ∧ σ 1 = 1 ∧ ∀ᶠ h in 𝓝 1, ρ (σ h) = h)
    (hs : IsLindelof s)
    (hQ : Q.RegularOn n s)
    (hf : SmoothOn n f (Icc 0 1 ×ˢ s))
    (hfs : MapsTo f (Icc 0 1 ×ˢ s) s)
    (hx : x₀ ∈ s)
    (h₀ : ∀ x ∈ s, f (0, x) = x₀)
    (h₁ : ∀ x ∈ s, f (1, x) = x)
    (ha : (Q.push ρ).SmoothFrameOn n a s)
    (hax : a x₀ ∈ range ρ) :
    ∃ b, Q.SmoothFrameOn n b s ∧ ∀ x ∈ s, ρ (b x) = a x :=
  HomotopyLifting.frame_contractible_over hρ hs hQ hf hfs hx h₀ h₁ ha hax

theorem frame_contractible {Q : Bundle X G} {f : ℝ × X → X} {x₀ : X}
    (hs : IsLindelof s)
    (hQ : Q.RegularOn n s)
    (hf : SmoothOn n f (Icc 0 1 ×ˢ s))
    (hfs : MapsTo f (Icc 0 1 ×ˢ s) s)
    (hx : x₀ ∈ s)
    (h₀ : ∀ x ∈ s, f (0, x) = x₀)
    (h₁ : ∀ x ∈ s, f (1, x) = x) :
    ∃ b, Q.SmoothFrameOn n b s :=
  HomotopyLifting.frame_contractible hs hQ hf hfs hx h₀ h₁

end Yamabe.Manifolds.Bundle

end

end OAI
