module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Run
public import OAI.NumberTheory.Langlands.Search.Fixed
import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Beacon.BeaconFlight
import OAI.NumberTheory.Langlands.Search.RouteFacts
import OAI.NumberTheory.Langlands.Score.Concavity

/-!
# Starting far to the left

At fixed parameters, prices decay exponentially far to the left.
This gives cheap proxies. We also arrange finite cut price on
**all** indices (not just eventually along the search ultrafilter);
convenient for choosing rows later.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Beacon

open Search Real Filter

variable {L G : Type} [CompleteLattice L] [Ranked L] [CutOK L] [Fintype G] [Nonempty G]

section

variable {n : ℕ} {p : Cfg 0 n} {W : ℝ}

private def floorR (p : Cfg 0 n) := p.σ - ((T 0 n : ℝ)⁻¹)^5

private def bill (p : Cfg 0 n) (W z : ℝ) := p.m * (W * exp z) * (1 + tolerance n)

private def Dark (p : Cfg 0 n) (W z : ℝ) : Prop :=
  0 < floorR p → bill p W z ≤ tailBase 0 n ^ 2 * (floorR p * p.Λ)

open Topology in
private lemma dark (hp : 0 < p.c) (W : ℝ) :
    ∀ᶠ z in atBot, Dark p W z := by
  by_cases h : 0 < floorR p
  · have t : Tendsto (bill p W) atBot (𝓝 0) := by
      unfold bill
      simpa using (((tendsto_exp_atBot.const_mul W).const_mul p.m).mul_const (1+tolerance n))
    have hp := p.Λ_pos hp
    have hc : 0 < tailBase 0 n ^ 2 * (floorR p * p.Λ) := by unfold tailBase; positivity
    exact (t.eventually (ge_mem_nhds hc)).mono (fun _ hz _ => hz)
  · exact Eventually.of_forall fun _ hh => (h hh).elim

variable {f : Score L}

private lemma rms_lower (hd : 0 < den L) (hp : 0 < p.c) (hf : IsSpike p f) {g}
    (hg : Proxy 0 n f g) :
    floorR p ≤ rms g := by
  have hfg : f.d2 g / √(den L) ≤ ((T 0 n : ℝ)⁻¹)^5 := by
    have := f.d2_nonneg g
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow, sq_sqrt hd.le, ← pow_mul]
    exact (div_le_iff₀' hd).mpr hg.2
  have norm (a : Score L) : rms a = a.d2 0 / √(den L) := by
    rw [rms, ← Score.d2_zero_sq, sqrt_div (sq_nonneg _), sqrt_sq (a.d2_nonneg 0)]
  have e : rms f = p.σ := by
    rw [rms,hf.sq,mul_div_cancel_left₀ _ hd.ne',sqrt_sq (p.σ_pos hp).le]
  suffices rms f ≤ ((T 0 n : ℝ)⁻¹)^5 + rms g by rw [floorR]; linarith
  rw [norm f,norm g]
  refine le_trans ?_ (add_le_add_left hfg _)
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  exact Score.d2_triangle (Score.Bounded.l2 ⟨_,_,hf.range⟩) hg.1 Score.bounded_zero.l2

private lemma proxy_zero (hd : 0 < den L) (hp : 0 < p.c) (hf : IsSpike p f)
    (hs : floorR p ≤ 0) :
    Proxy 0 n f 0 := by
  refine ⟨Score.bounded_zero.l2, ?_⟩
  rw [Score.d2_zero_sq,hf.sq,show 10=5*2 from rfl,pow_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (p.σ_pos hp).le (sub_nonpos.mp hs) _) hd.le

variable {b : Beacon L G}
  {S : Type} [CompleteLattice S]
  {H : Score L → Score S} {h : S → EReal}

private lemma dark_proxy (hb : b.Geometry) (hc : b.Clear p)
    (hw : 0 < W) (hp : b.Prices p H h W)
    (cheap : Cheap H h 0 0)
    (g : G) {z} (hz : Dark p W z) :
    ∃ f, Proxy 0 n (b.bump p g z) f ∧ Cheap H h f (tailBase 0 n ^ 2) := by
  have hs := spike hb hc g z
  rcases le_or_gt (floorR p) 0 with hf | hf
  · exact ⟨0, proxy_zero hb.den_pos hc.c_pos hs hf, cheap.mono (sq_nonneg _)⟩
  obtain ⟨f, hP, hB⟩ := hp.rich g z
  have hΛ := p.Λ_pos hc.c_pos
  have hr := rms_lower hb.den_pos hc.c_pos hs hP
  have hcost : 0 ≤ bill p W z := by
    unfold bill; have := p.m_pos hc.c_pos; have := tolerance_pos n; positivity
  refine ⟨f,hP,((hB z le_rfl).cheap hΛ.le hcost).mono ?_⟩
  rw [div_le_iff₀ (mul_pos (hf.trans_le hr) hΛ)]
  exact (hz hf).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hr hΛ.le) (sq_nonneg _))

private lemma finite_sup {ι : Type} [Finite ι] (bud : IsBudget h) (y : ι → S)
    (hf : ∀ i, h (y i) < ⊤) :
    h (⨆ i, y i) < ⊤ := by
  classical
  have ff (s : Finset ι) : h (s.sup y) < ⊤ := by
    induction s using Finset.induction_on with
    | empty => simp [bud.bot]
    | insert i s _ ih =>
      rw [Finset.sup_insert]
      exact lt_of_le_of_lt
        ((le_add_of_nonneg_left (bud.nonneg _)).trans (bud.submod _ _))
        (EReal.add_lt_top (hf i).ne ih.ne)
  let := Fintype.ofFinite ι
  simpa [Finset.sup_eq_iSup] using ff Finset.univ

omit [Ranked L] [CutOK L] in
private lemma finite_region (bud : IsBudget h) (x : Tray 0 n L)
    (cheap : ∀ l s, Cheap H h (x.proxy l s) (tailBase 0 n ^ 2)) :
    h (x.region H 0) < ⊤ :=
  finite_sup bud _ (fun l => finite_sup bud _ (fun s =>
    lt_of_le_of_lt (cheap l s _) (EReal.coe_lt_top _)))

end

variable (b : Beacon L G) {S : dawn.Ω → Type}
  [∀ w, CompleteLattice (S w)] [∀ w, Ranked (S w)]
  (H : ∀ w, Score L → Score (S w)) (h : ∀ w, S w → EReal) (W : ℝ)

structure Ready : Prop where
  geom : b.Geometry
  money : 0 < W
  lift (w) : IsGLift (dawn.cfg w).Λ (H w)
  budget (w) : IsBudget (h w)
  free (w) : Cheap (H w) (h w) 0 0
  prices : ∀ᶠ w in dawn.W.f, b.Prices (dawn.cfg w) (H w) (h w) W
  echoes : ∀ᶠ w in dawn.W.f, b.Echoes (H w) (h w) W

abbrev Listeners (L : Type) [CompleteLattice L] :=
  ∀ w : dawn.Ω, Labels 0 (dawn.n w.2) → Win 0 (dawn.n w.2) → Score L

def Leftward (f : Listeners L) : Prop :=
  ∀ᶠ w in dawn.W.f, ∀ l s,
    ∃ g z, z ≤ -(w.2.2 : ℝ) ∧ f w l s = b.bump (dawn.cfg w) g z

/-- Search input with price finiteness everywhere and credit for all beacon signals. -/
structure Launch (x : ∀ w : dawn.Ω, Tray 0 (dawn.n w.2) L) : Prop where
  input : UpperInput (L := fun _ => L) dawn H h x
  finite (w) : h w (searchCut (L := fun _ => L) dawn H x w) < ⊤
  award {ℓ u} : Valid ℓ u → ∀ g z, Award dawn H h x (b.sig g z ℓ u)

private lemma darkness :
    ∀ᶠ w in dawn.W.f, ∀ z : ℝ, z ≤ -(w.2.2 : ℝ) → Dark (dawn.cfg w) W z := by
  rw [dawn_eventually]
  refine Eventually.of_forall fun j => Eventually.of_forall fun n => ?_
  let p := dawn.cfg (j,n,0)
  obtain ⟨z,hz⟩ := eventually_atBot.1 (dark (p := p) one_pos W)
  apply Eventually.filter_mono UFrame.omega_le_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-z))]
    with k hk x hx
  exact hz x (hx.trans (neg_le.mpr hk))

variable {b H h W}

theorem ready_launch (hR : b.Ready H h W)
    {f : Listeners L} (hf : b.Leftward f)
    (hl : Lower (L := fun _ => L) dawn H (fun w => pool 0 _ (H w) (f w))) :
    ∃ x, b.Launch H h x := by
  let C w f := Cheap (H w) (h w) f (tailBase 0 (dawn.n w.2)^2)
  let P w l s y := Proxy 0 (dawn.n w.2) (f w l s) y
  have existsProxy (w l s) : ∃ y, C w y ∧ ((∃ z, P w l s z ∧ C w z) → P w l s y) := by
    by_cases hh : ∃ z, P w l s z ∧ C w z
    · obtain ⟨z,hz,c⟩ := hh
      exact ⟨z,c,fun _ => hz⟩
    · exact ⟨0,(hR.free w).mono (sq_nonneg _),fun e => (hh e).elim⟩
  choose y cy hy using existsProxy
  let x (w : dawn.Ω) : Tray 0 (dawn.n w.2) L := ⟨f w,y w⟩
  have r : b.ActiveRun H h W x := by
    refine ⟨hR.geom,hR.money,?_⟩
    filter_upwards [hR.geom.dawn_clear,hR.prices,hR.echoes,darkness W,hf]
      with w hc hp he hd hb
    refine ⟨hp,he,?_,?_,cy w⟩
    · intro l s
      obtain ⟨g,z,-,e⟩ := hb l s
      exact ⟨g,z,e⟩
    · intro l s
      obtain ⟨g,z,hz,e⟩ := hb l s
      apply hy
      unfold P
      rw [e]
      exact dark_proxy hR.geom hc hR.money hp (hR.free w) g (hd z hz)
  refine ⟨x,r.input hl hR.lift hR.budget,fun w => finite_region (hR.budget w) _ (cy w), ?_⟩
  intro ℓ u hv g z
  have hb := hR.geom.range hv g z
  exact ⟨⟨_,_,hb⟩,hb.1,hR.geom.split hv g z,r.credit hv g z⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Beacon
