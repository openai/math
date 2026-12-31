module

public import OAI.NumberTheory.Langlands.Search.Input

/-!
# Constructing upper search input

Helper lemmas; in particular route monotonicity and passing to limiting meters.
-/

public section

namespace OAI.NumberTheory.Langlands.Search
open Filter ProbabilityTheory Topology

variable {g n : ℕ} {L S : Type} [CompleteLattice L] [CompleteLattice S] [Ranked L]
  {H : Score L → Score S} {h : S → EReal} {p : Cfg g n}

lemma tolerance_pos (n : ℕ) : 0 < tolerance n := by
  unfold tolerance
  have := N_pos n
  positivity

section
variable [CutOK L]

lemma Split.ofCompl {f : Score L} (hf : ∀ t, ∃ v, IsCompl (f.ge t) v) : Split f := by
  intro t ε hε
  obtain ⟨v,hv⟩ := hf t
  exact ⟨v, by simpa [hv.inf_eq_bot, hv.sup_eq_top]⟩

lemma Split.constant (a : ℝ) : Split (.constant a : Score L) := by
  apply Split.ofCompl
  intro t
  rw [Score.ge_constant]
  split
  · exact ⟨_, isCompl_top_bot⟩
  · exact ⟨_, isCompl_bot_top⟩

lemma Split.ofApprox {f : Score L}
    (hf : ∀ t ε, 0 < ε → ∃ w v, IsCompl w v ∧ rdist (f.ge t) w < ε) : Split f := by
  intro t ε hε
  obtain ⟨w,v,hv,hw⟩ := hf t ε hε
  refine ⟨v, lt_of_le_of_lt ?_ hw⟩
  have h₁ := gap_sup_add_gap_inf (f.ge t) v w v
  have h₂ := gap_sup_add_gap_inf w v (f.ge t) v
  have bot (x : L) : gap x ⊥ = rk x := by simp [gap]
  simp only [hv.inf_eq_bot, hv.sup_eq_top, gap_self, add_zero, bot] at h₁ h₂
  unfold rdist
  linarith [gap_nonneg (f.ge t ⊔ v) ⊤, gap_nonneg ⊥ (f.ge t ⊓ v)]

lemma gridTogether_singleton (Y f : Score L) :
    gridTogether Y {f} := by
  apply Grid.Cogrid.of_pair Y f
  rintro (_|⟨g,hg⟩)
  · exact Or.inl rfl
  · exact Or.inr (Finset.mem_singleton.mp hg)

end

lemma Moves.mono {f : Score L} {M M' : ℝ} (hm : Moves H h g n M f) (hM : M ≤ M') :
    Moves H h g n M' f := by
  obtain ⟨f',hp,hc⟩ := hm
  exact ⟨f',hp,hc.mono (mul_le_mul_of_nonneg_right hM (sq_nonneg _))⟩

lemma Budgeted.mono {Λ c d : ℝ} {f : Score L}
    (hb : Budgeted H h Λ f c) (hΛ : 0 ≤ Λ) (hc : c ≤ d) :
    Budgeted H h Λ f d := by
  intro t
  refine (hb t).trans (EReal.coe_le_coe (div_le_div_of_nonneg_right ?_ ?_))
  · exact mul_le_mul_of_nonneg_left hc (gaussianPDFReal_nonneg ..)
  · exact mul_nonneg (Real.sqrt_nonneg _) hΛ

lemma Budgeted.cheap {Λ c : ℝ} {f : Score L}
    (hb : Budgeted H h Λ f c) (hΛ : 0 ≤ Λ) (hc : 0 ≤ c) :
    Cheap H h f (c / (rms f * Λ)) := by
  have low : 1 ≤ Real.sqrt (2 * Real.pi) :=
    Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
  have hφ (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ low)).trans (Real.exp_le_one_iff.mpr (by nlinarith))
  intro t
  exact (hb t).trans (EReal.coe_le_coe (div_le_div_of_nonneg_right
    (mul_le_of_le_one_left hc (hφ _))
    (mul_nonneg (Real.sqrt_nonneg _) hΛ)))

variable [Ranked S]

lemma StepAt.mono {r s V W : ℝ} {i : Ax g} {x y : Tray g n L}
    {test : Score L} {next next' : Score L → Prop} {M : ℝ}
    (st : StepAt H h p r V i x y test next M)
    (hc : 0 < p.c) (hr : r ≤ s) (hw : W - s ≤ V - r)
    (hn : ∀ f, next f → next' f) :
    StepAt H h p s W i x y test next' M := by
  refine { st with shift := ?_, advance := ?_ }
  · exact fun l t => (st.shift l t).mono
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hr _)
        (mul_pos st.pos (p.v_pos hc i)).le)
      le_rfl (fun _ _ h => h)
  · refine st.advance.mono (mul_le_mul_of_nonneg_left hw st.pos.le) le_rfl ?_
    rintro f g' ⟨rfl,hg,t,ht,hsp,hnext⟩
    exact ⟨rfl,hg,t,ht,hsp,hn _ hnext⟩

lemma Route.mono {r s : ℝ} {V W : Ax g → ℝ} {i : ℕ} {x : Tray g n L} {test : Score L}
    (hroute : Route H h p r V i x test) (hc : 0 < p.c) (hr : r ≤ s)
    (hw : ∀ j : Ax g, i ≤ j.val → W j - s ≤ V j - r) :
    Route H h p s W i x test := by
  by_cases hi : i < g + 1
  · rw [route_step hi] at hroute ⊢
    obtain ⟨hok,ht,y,M,st⟩ := hroute
    refine ⟨hok, ht, y, M, st.mono hc hr (hw _ le_rfl) ?_⟩
    intro f hf
    exact Route.mono hf hc hr (fun j hj => hw j (by omega))
  · rw [route_done (not_lt.mp hi)] at hroute ⊢
    obtain ⟨hok,ht,hd⟩ := hroute
    exact ⟨hok,ht,{ hd with high := fun l t => (sub_le_sub_left hr _).trans (hd.high l t) }⟩
termination_by g + 1 - i

end OAI.NumberTheory.Langlands.Search

namespace OAI.NumberTheory.Langlands.Search
open Filter

variable {I : Type} {d : Setup I}
  {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  {S : d.Ω → Type} [∀ w, CompleteLattice (S w)] [∀ w, Ranked (S w)]
  {H : ∀ w : d.Ω, Score (L w.2) → Score (S w)}
  {h : ∀ w, S w → EReal}
  {x : ∀ w : d.Ω, Tray d.g (d.n w.2) (L w.2)}
  {f g : ∀ i, Score (L i)} {V : Ax d.g → ℝ}

lemma Witness.of_approx (hv : ∀ j, 0 < V j)
    (ha : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ w in d.W.f, ∃ r ≤ ε, ∃ W : Ax d.g → ℝ,
        (∀ j, V j - ε ≤ W j) ∧
        Route (H w) (h w) (d.cfg w) r W 0 (x w) (f w.2)) :
    Witness d H h x f V := by
  refine ⟨hv, fun s hs => ?_⟩
  filter_upwards [ha (s/2) (half_pos hs)] with w hw
  obtain ⟨r,hr,W,hW,hroute⟩ := hw
  exact hroute.mono d.c_pos (by linarith) (fun j _ => by linarith [hW j])

lemma Witness.range (hw : Witness d H h x f V) :
    ∀ᶠ i in d.U.f, (f i).InRange 0 1 := by
  have hr := hw.2 1 zero_lt_one
  obtain ⟨j,hj⟩ := (d.eventually_W.mp hr).exists
  exact hj.mono fun i hi => hi.range

lemma Witness.congr (hw : Witness d H h x f V) (he : ∀ᶠ i in d.U.f, f i = g i) :
    Witness d H h x g V := by
  refine ⟨hw.1, fun r hr => ?_⟩
  filter_upwards [hw.2 r hr, d.snd.tendsto.eventually he] with w hroute he'
  exact (show f w.2 = g w.2 from he') ▸ hroute

lemma UpperInput.ok [∀ i, CutOK (L i)] (hi : UpperInput d H h x) :
    ∀ᶠ w in d.W.f, (x w).OK (d.cfg w) 0 := by
  obtain ⟨_,_,hw⟩ := hi.path
  exact (hw.2 1 zero_lt_one).mono fun _ hr => hr.ok

end OAI.NumberTheory.Langlands.Search
