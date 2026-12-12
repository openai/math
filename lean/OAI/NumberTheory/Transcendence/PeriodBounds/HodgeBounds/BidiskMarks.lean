module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.SectorMarkings
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Normed.Module.Connected


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
open MarkedSystems Puiseux Set Metric Filter _root_.Topology

/-- Sector domain in covering coordinates. -/
def pod (d r : ℝ) : Set (ℂ × ℂ) := {x | ‖x.1‖ < d ∧ ‖q x.2‖ < r}

theorem pod_open (d r) : IsOpen (pod d r) :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt (continuous_q.comp continuous_snd).norm continuous_const)

theorem pod_mono {d d' r r'} (hd : d ≤ d') (hr : r ≤ r') : pod d r ⊆ pod d' r' :=
  fun _ h => ⟨h.1.trans_le hd, h.2.trans_le hr⟩

theorem pod_convex (d r) : Convex ℝ (pod d r) := by
  have h : Convex ℝ {z | ‖q z‖ < r} := by
    simp_rw [norm_q]
    simpa only [mem_univ, true_and] using! (convexOn_exp.convex_lt r).linear_preimage
      ((-2 * Real.pi) • Complex.imLm)
  exact (show Convex ℝ {s : ℂ | ‖s‖ < d} by
    simpa [ball] using convex_ball (0:ℂ) d).prod h

theorem pod_mark {T : Type} [TopologicalSpace T] (P : MarkedLines T) {d r : ℝ}
    {f : ℂ × ℂ → T × ℂ} (hf : ContinuousOn f (pod d r))
    (hdom : ∀ u ∈ pod d r, f u ∈ P.dom)
    {u : ℂ × ℂ} (hu : u ∈ pod d r) {x : P.Y} (hx : P.co x = f u) :
    ∃ g, ContinuousOn g (pod d r) ∧ (∀ v ∈ pod d r, P.co (g v) = f v) ∧ g u = x := by
  have : ContractibleSpace (pod d r) := (pod_convex ..).contractibleSpace ⟨_, hu⟩
  have : LocallyPathConnectedSpace (pod d r) := (pod_open ..).locallyPathConnectedSpace
  let F : C(pod d r, P.dom) := ⟨fun v => ⟨f v,hdom v v.2⟩, hf.domRestrict.subtype_mk _⟩
  obtain ⟨m,hm,h⟩ :=
    (P.cover.existsUnique_continuousMap_lifts F ⟨u,hu⟩ x (Subtype.ext hx)).exists
  obtain ⟨g,hg⟩ : ∃ g : ℂ × ℂ → P.Y, (pod d r).domRestrict g = m :=
    ⟨Function.extend Subtype.val m (fun _ => x),
      funext fun v => Subtype.val_injective.extend_apply ..⟩
  rw [← hg] at hm h
  exact ⟨g, continuousOn_iff_continuous_domRestrict.mpr (hg ▸ m.continuous),
    fun v hv => congrArg Subtype.val (congrFun h ⟨v,hv⟩), hm⟩

instance pod_preconnected (d r) : PreconnectedSpace (pod d r) :=
  Subtype.preconnectedSpace (pod_convex ..).isPreconnected

lemma pod_zero {d r : ℝ} {u : ℂ × ℂ} (hu : u ∈ pod d r) :
    (0,u.2) ∈ pod d r :=
  ⟨show ‖(0 : ℂ)‖ < d by simpa using (norm_nonneg _).trans_lt hu.1, hu.2⟩

lemma pod_slide {d r : ℝ} {u : ℂ × ℂ} (hu : u ∈ pod d r) (t : unitInterval) :
    ((t:ℝ) • u.1,u.2) ∈ pod d r := by
  refine ⟨?_,hu.2⟩
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg t.2.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans_lt hu.1

namespace Hour

variable [Digit] {V : Chapel} {I : Type} (a : Hour V I) {i : I}

structure Reel (p : a.Choice i) (j : V.J) (d r : ℝ)
    (y : ℂ × ℂ → (V.f j).P.Y) : Prop where
  continuous : ContinuousOn y (pod d r)
  located : ∀ u ∈ pod d r, a.At p j u.1 (q u.2) (y u)

variable {a} {p : a.Choice i} {j : V.J} {m : Stage V} {d r : ℝ}

theorem Reel.mono {y} (h : a.Reel p j d r y) {d' r'}
    (hd : d' ≤ d) (hr : r' ≤ r) : a.Reel p j d' r' y :=
  ⟨h.continuous.mono (pod_mono hd hr), fun _ hu => h.located _ (pod_mono hd hr hu)⟩

lemma continuous_arg (p : a.Choice i) (j : V.J) : Continuous (a.arg p j) := by
  simpa only [Polynomial.eval_map] using! ((a.u j).map p.σ).continuous

theorem AdmissibleStage.reel (ha : a.AdmissibleStage m)
    {u : ℂ × ℂ} (hu : u ∈ pod m.size m.r) {x} (hx : a.At p j u.1 (q u.2) x) :
    ∃ y, a.Reel p j m.size m.r y ∧ y u = x := by
  obtain ⟨y,hc,hl,hx⟩ := pod_mark (V.f j).P
    (f := fun u => (a.place p u.1,a.arg p j (q u.2)))
    (((ha.cont p).comp continuousOn_fst (fun _ h => mem_ball_zero_iff.mpr h.1)).prodMk
      ((continuous_arg ..).comp (continuous_q.comp continuous_snd)).continuousOn)
    (fun u h => ha.clearance _ _ _ _ h.1 h.2
      (mem_ball_self (lt_min (half_pos (norm_pos_iff.mpr (q_ne _))) m.size_pos)))
    hu hx
  exact ⟨_, ⟨hc,hl⟩, hx⟩

variable {y : ℂ × ℂ → (V.f j).P.Y} {n : ℕ}

theorem Reel.sends (h : a.Reel p j d r y)
    (b : a.SectorChart j n) {u : ℂ × ℂ} (hu : u ∈ pod d r) (g) :
    b.Sends p u.1 u.2 (y u) g ↔
      ∃ x, b.Arrives p u.2 x ∧
        ((V.f j).levels n).push g x = (a.stop p).fr j n (y (0,u.2)) := by
  let f : C(unitInterval,(V.f j).P.Y) := ⟨fun t => y ((t:ℝ) • u.1,u.2),
    h.continuous.comp_continuous (by fun_prop) (pod_slide hu)⟩
  have hl (t : unitInterval) : a.At p j ((t:ℝ) • u.1) (q u.2) (f t) :=
    h.located _ (pod_slide hu t)
  have hf : f 1 = y u := by simp [f]
  have hf' : f 0 = y (0,u.2) := by simp [f]
  rw [← hf']
  constructor
  · rintro ⟨k,k1,kl,hx⟩
    have eq := (V.f j).P.cover.eq_of_comp_eq k.continuous f.continuous
      (funext fun t => Subtype.ext ((kl t).trans (hl t).symm)) 1 (k1.trans hf.symm)
    rw [← eq]
    exact hx
  · exact fun hx => ⟨_,hf,hl,hx⟩

end Hour

-- Constancy on a connected domain; as in HyperbolicMarking.
lemma MarkedBlock.change_eq {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {I : Type} [DecidableEq I] [Fintype I] (b : MarkedBlock P I)
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f g : X → P.Y} (hf : Continuous f) (hg : Continuous g)
    (p : ∀ x, P.co (f x) = P.co (g x)) (x y : X) :
    b.change _ _ (p x) = b.change _ _ (p y) := by
  suffices h : IsLocallyConstant (fun z => b.change _ _ (p z)) from
    h.apply_eq_of_preconnectedSpace x y
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro z
  filter_upwards [((hf.prodMk hg).tendsto z).eventually (b.change_local _ _ (p z))] with x hx
  exact hx (p x)

namespace Hour

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I} {i : I}
    {m : Stage V} {p : a.Choice i} {j : V.J}

theorem AdmissibleStage.sends_change (ha : a.AdmissibleStage m)
    {u : ℂ × ℂ} (hu : u ∈ pod m.size m.r)
    {y y'} (hy : a.At p j u.1 (q u.2) y) (e : (V.f j).P.co y = (V.f j).P.co y')
    {n : ℕ} {b : a.SectorChart j n} {g} (h : b.Sends p u.1 u.2 y g) :
    b.Sends p u.1 u.2 y' ((V.f j).turn n y y' e * g) := by
  obtain ⟨Y,hY,rfl⟩ := ha.reel hu hy
  obtain ⟨Z,hZ,rfl⟩ := ha.reel hu (show a.At p j _ _ y' from e.symm.trans hy)
  rw [hZ.sends _ hu]
  rw [hY.sends _ hu] at h
  obtain ⟨x,hx,he⟩ := h
  refine ⟨x, hx, ?_⟩
  rw [Torsor.push_mul, he]
  have ep (v : pod m.size m.r) : (V.f j).P.co (Y v) = (V.f j).P.co (Z v) :=
    (hY.located v v.2).trans (hZ.located v v.2).symm
  have hc := (V.f j).brass.change_eq hY.continuous.domRestrict hZ.continuous.domRestrict
    ep ⟨_,hu⟩ ⟨_,pod_zero hu⟩
  replace hc : (V.f j).turn n _ _ e =
      (V.f j).turn n _ _ (ep ⟨_,pod_zero hu⟩) :=
    congrArg _ hc
  rw [hc]
  obtain ⟨_,_,k⟩ := ha.track p
  apply (k.shown j).change
  dsimp only
  rw [MarkedLines.base, hY.located _ (pod_zero hu)]
  exact k.lands _ (pod_zero hu).1

/-- Flexible choice of path in test for code. -/
lemma sends_of_path
    (ha : a.AdmissibleStage m) {z : ℂ} (hz : ‖q z‖ < m.r)
    {n : ℕ} {b : a.SectorChart j n} {s : ℂ} {y} {g}
    (f : C(unitInterval, (V.f j).P.Y)) (h₁ : f 1 = y)
    (k : C(unitInterval, ℂ)) (h₀ : k 0 = 0) (hk : k 1 = s)
    (hd : ∀ t, ‖k t‖ < m.size)
    (hy : ∀ t, a.At p j (k t) (q z) (f t))
    {x} (hx : b.Arrives p z x)
    (eq : ((V.f j).levels n).push g x = (a.stop p).fr j n (f 0)) :
    b.Sends p s z y g := by
  subst y s
  have hm (t) : (k t,z) ∈ pod m.size m.r := ⟨hd _,hz⟩
  obtain ⟨Y,hY,hY₁⟩ := ha.reel (hm 1) (hy 1)
  rw [← hY₁]
  refine (hY.sends _ (hm 1) _).mpr ⟨x,hx,?_⟩
  have eq₂ := (V.f j).P.cover.eq_of_comp_eq
    (hY.continuous.comp_continuous (k.continuous.prodMk continuous_const) hm) f.continuous
    (funext fun t => Subtype.ext ((hY.located _ (hm t)).trans (hy t).symm))
    1 hY₁
  rw [eq, ← congrFun eq₂ 0]
  simp only [Function.comp_apply, h₀]

end Hour
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
