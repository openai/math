module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Hit

/-!
# Preparing the shots

For any successful plan and valid widgets, use extraction on template
motions to prepare a volley. Works at sufficiently large stages.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands

open FF Sen.CC Filter

variable [Theory] {p : ℕ} [Fact p.Prime] {B : Blocks p} {b : Band p} {F : Frame b B.X}
    {J : ℕ} {s : Stage} {ε : ℝ}

lemma unit_value (P : Template p B.X) (K : ℕ) (hJ : 2 ≤ J) :
    ∀ᶠ s in large K, ∀ D : Scene p s J, ‖P.value (param D.trial.gc)‖ = 1 := by
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp (P.continuous_value.continuousAt (x := 0))
    (ε := 1) zero_lt_one
  obtain ⟨d,hd⟩ := exists_pRad_eq p hr
  filter_upwards [(tendsto_natCast_atTop_atTop.comp (large_top K)).eventually
    (eventually_gt_atTop d)] with s hs D
  have hx : ‖P.value (param D.trial.gc) - 1‖ < 1 := by
    rw [←dist_eq_norm_sub, ←P.value_zero]
    apply h
    rw [dist_zero_right, show ‖param D.trial.gc‖ = _ from D.shallow,
      ←hd, pRad_lt_pRad]
    have : (2 : ℝ) ≤ J := by exact_mod_cast hJ
    exact hs.trans_le (le_mul_of_one_le_left (Nat.cast_nonneg s.m) (by linarith))
  rw [sub_eq_add_neg] at hx
  refine (IsUltrametricDist.norm_eq_of_add_norm_lt_max
    (hx.trans_le (le_max_of_le_right (by simp)))).trans (by simp)

variable [WittData] (E : Extraction p) (m : Movement F (ρQ B))

include E m in
lemma denominator (P : Template p B.X) (K : ℕ) (hJ : 2 ≤ J) (hε : 0 < ε) :
    ∀ᶠ s in large K, ∀ (D : Scene p s J) u, FitsY s P.w u →
      ∃ (y : D.drift.T.X → AinfC p) (α : AinfC p), D.drift.T.AinfFn y ∧
        (∀ x g, D.Good x g → Rep s .terminal (y x) (p^(u + fee ε s) * P.y g)) ∧
        Rep s .center ((p : AinfC p)^feeY s * α) (p^(u + fee ε s) * P.y D.trial.gc) ∧
        (u = feeY s → short s ε α) := by
  let N := max P.L K
  filter_upwards [E.dynamic (m.scalar P N (le_max_left ..)) K _ (rate_pos hε) J hJ,
    centerChip E P.eig K hε, unit_value P K hJ, large_b K] with s hy hc hv hb D u h
  obtain ⟨y,ha,hy⟩ := hy D u (h.enough hb hJ (le_max_right ..))
  obtain ⟨α,hα,hs⟩ := hc (u - feeY s) _ (hv D)
  refine ⟨y, α, ha, hy, ?_, fun hu => hs (by rw [hu, Nat.sub_self]; simp) P.ne⟩
  rw [show u + fee ε s = feeY s + (u - feeY s + fee ε s) by have := h.center; omega,
    pow_add, mul_assoc]
  exact (Rep.p_pow _).mul hα


variable [Theta] [TLaws]

include E m

lemma entry (P : Template p B.X) (K : ℕ) (hJ : 2 ≤ J) (hε : 0 < ε)
    (c : Column) (N : ℕ) (hc : P.Cancels F c.r c.n N) (i j : B.X) :
    ∀ᶠ s in large K, ∀ (D : Scene p s J) d u win, FitsX s P J d u c win N →
      ∀ k ≤ fee ε s, ∃ (x : D.drift.T.X → AinfC p) (e : AinfC p), D.drift.T.AinfFn x ∧
        (∀ z g, D.Good z g → Rep s .terminal (x z)
          (p^(u + c.fee s + k + fee ε s) * P.x (ρQ B) c.r c.n g i j)) ∧
        (∀ t, Rep s .terminal (0 : AinfC p) (error P s ε u k c (D.trial.gt t) i j)) ∧
        Rep s .center ((p : AinfC p)^(s.b-d)*e) (error P s ε u k c D.trial.gc i j) ∧
        (¬win → e = 0) ∧ (win → P.Ω i j ≠ 0 → short s ε e) := by
  have eig : Eig (P.w.up c.r) (P.defect c.r i j) := (P.eig_defect i j).up _
  have hp := E.static eig K _ (rate_pos hε)
  filter_upwards [hp .terminal, hp .center, centerChip E eig K hε,
    E.dynamic (m.matrix P _ _ _ hc i j) K _ (rate_pos hε) J hJ] with
    s ht hc hs hx D d u w hf k hk
  obtain ⟨x,ha,hx⟩ := hx D _ (hf.enough.extra k)
  obtain ⟨e,he⟩ := rep_error_center D hJ hf hc hs hk
  exact ⟨x,e,ha,hx,rep_error_terminal D hf ht,he⟩

omit E m [Theta] [TLaws] [Theory] [WittData] in
lemma eventually_all3 {α ι κ : Type} [Finite ι] [Finite κ] {l : Filter α}
    {p : ι → κ → κ → α → Prop} (h : ∀ i j k, ∀ᶠ x in l, p i j k x) :
    ∀ᶠ x in l, ∀ i j k, p i j k x := by simpa only [eventually_all] using h

variable {I : Type} [Finite I]

lemma shot (P : Template p B.X) (K : ℕ) (hJ : 2 ≤ J) (hε : 0 < ε)
    (C : I → Column) (N : I → ℕ)
    (hc : ∀ i, P.Cancels F (C i).r (C i).n (N i)) :
    ∀ᶠ s in large K, ∀ (D : Scene p s J) d u (win : I → Prop), FitsY s P.w u →
      (∀ i, FitsX s P J d u (C i) (win i) (N i)) →
      ∀ k ≤ fee ε s, ∀ W : I → AinfC p, (∀ i, Widget s k (C i) (W i)) →
        ∃ r : Shot B D d W, (u = feeY s → short s ε r.α) ∧
          (∀ i, ¬win i → r.err i = 0) ∧
          (∀ i, win i → ∀ j z, P.Ω j z ≠ 0 → short s ε (r.err i j z)) := by
  filter_upwards [denominator E m P K hJ hε,
    eventually_all3 (fun i => entry E m P K hJ hε (C i) (N i) (hc i))] with
    s hy hx D d u win fy fx k hk W hw
  obtain ⟨y,α,ha,hy,hα,hs⟩ := hy D u fy
  choose x e hax hx ht hc hz he using fun i j l => hx i j l D d u _ (fx i) k hk
  refine ⟨⟨α, y, fun z i => Matrix.of (fun j l => x i j l z), fun i => Matrix.of (e i),
    ha, hax, ?_, ((hy _ _ D.good_center).center).close hα, ?_⟩, hs,
    fun i hi => Matrix.ext fun j l => hz i j l hi,
    fun i hi j l => he i j l hi⟩
  · intro t i j l
    have hg := D.good_terminal t
    apply (hx i j l _ _ hg).close
    simpa only [Matrix.zero_mul, add_zero] using
      rep_equation (hy _ _ hg) (hw i) (e := 0) (fun a b => ht i a b t) j l
  · intro i j l
    apply (hx i j l _ _ D.good_center).center.close
    rw [←Matrix.smul_mul]
    exact rep_equation hα (Rep.center (hw i)) (hc i) j l

variable {K l : ℕ} {g : ℝ} {C : I → Column} {P R : Template p B.X} {a : I}

/-- A plan hitting a, realized with prescribed widgets. -/
public theorem fire [SceneAPI] (h : Plan F K l J g C P R a)
    (hp : P.Ω = 0) {i j} (hr : R.Ω i j ≠ 0) (hε : 0 < ε) :
    ∀ᶠ s in large K, feeY s = l*s.m → ∀ d : ℕ, d ≤ g*s.m →
      ∀ k ≤ fee ε s, ∀ W : I → AinfC p, (∀ b, Widget s k (C b) (W b)) →
        Nonempty (Volley B s ε d W a i) := by
  choose N₁ hc₁ hn₁ using h.first
  choose N₂ hc₂ hn₂ using h.second
  filter_upwards [shot E m P K h.speed hε C N₁ hc₁, shot E m R K h.speed hε C N₂ hc₂,
    (large_top K).eventually (SceneAPI.exists_scene p J h.speed), large_b K] with
    s h₁ h₂ hD hb hy d hd k hk W hw
  obtain ⟨D⟩ := hD s rfl
  have fy := h.fits_first hy
  obtain ⟨r,hs,hz,-⟩ := h₁ D d _ (fun _ => False) fy
    (fun b => fits_clean hp fy hb h.speed (hn₁ b)) k hk W hw
  obtain ⟨u,fy,fx⟩ := h.fits_second hy hb hd
  obtain ⟨r',-,hm,hh⟩ := h₂ D d u (· = a) fy (fun b => fx b _ (hn₂ b)) k hk W hw
  exact ⟨⟨J,D,r,r',hs rfl,(fun b => hz b id),⟨j,hh _ rfl i j hr⟩,hm⟩⟩

omit m in
public theorem widget (K : ℕ) (hε : 0 < ε) (c : Column) :
    ∀ᶠ s in large K, ∃ z : AinfC p, Widget s (fee ε s) c z := by
  filter_upwards [E.static (Eig.T_pow c.r) K _ (rate_pos hε) .terminal] with s hs
  apply hs.rep
  rw [Grade.slope_nat]
  exact_mod_cast Nat.mul_le_mul_right s.m (Nat.le_add_right ..)

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
