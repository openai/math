module
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Solo

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)

variable {p : Nat.Primes} {S : Scene} {α : Type}

variable {F : Type} [Field F] [NumberField F] {G : Setup F S}
  {C : Ctx G.flow} {v : FinEmb F p}

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {ν : FinEmb K p} {J : ℤ} {P : WPrism ν J}
open Module Analytic Sharp

omit [IsGalois ℚ K] in
lemma e_rate (P : WPrism ν J) (j : Shift J) :
    P.e j * P.μ = ell p / rho p j.val := by
  rw [P.e_mul,zpow_neg,mul_comm,div_eq_mul_inv]; rfl

variable (v : FinEmb F p)

lemma at_tag (x : Desk G α) {g : Mesh p} {i : g.Tile} {I : Band}
    (node : Node K J) (active : g.At I i node.1.val)
    (E : Frame S) {m} {ι : K →+* F} {f}
    (h : PowerTag ι I m x f) (color : color ν node = v.comp ι) :
    P.overMap _ (P.β node ^ m) ∣ wave (x.world ⟨p,v⟩) E (g.cell i) f := by
  rw [wave_tag,color]
  exact h ⟨p,v⟩ _ _ active

lemma active_single (x : Desk G α) {g : Mesh p} {I : Band} {m} {ι : K →+* F}
    {f} (tag : PowerTag ι I m x f)
    (E : Frame S) {i : g.Tile} (node : Node K J) (active : g.At I i node.1.val)
    (color : color ν node = v.comp ι)
    {s : ℝ} (hs : 0 ≤ s) (small : s*I.b ≤ ell p) :
    Value ((g.scanner P E m s).pane i) (x.world ⟨p,v⟩) E (g.cell i) (solo f)
      ((m * g.depth P s i : ℕ) * P.μ) := by
  have d : g.depth P s i ≤ P.e node.1 := by
    rw [Mesh.depth,ceilDepth_le,P.e_rate,le_div_iff₀ (rho_pos ..),
      mul_comm (g.cell i).b, mul_assoc, mul_comm (g.cell i).b]
    exact (mul_le_mul_of_nonneg_left active.right.le hs).trans small
  apply solo_box (x := P.β node ^ m) (y := P.U ^ g.depth P s i)
  · apply box_le _ (box_right _ _)
    have hp : P.pi ∈ box (P.β node) (P.U ^ P.e node.1) := by
      rw [← P.box_switch (P.beta_dvd_X node)]
      exact box_right _ _
    have b := box_pow hp (Nat.le_refl (m+1))
    rw [pow_one] at b
    exact box_mono (dvd_refl _) (pow_dvd_pow _ d) b
  · rw [(P.beta_U node).mult_powers,P.mult_beta_U]
  · obtain ⟨a,e⟩ := at_tag (P := P) v x node active E tag color
    exact ⟨a,0,by rw [mul_zero,add_zero]; exact e⟩


omit [IsGalois ℚ K] in
lemma solo_coupon (g : Mesh p) {w : World S p α} {k h} {f : α → 𝓞 K} {r}
    (E : Frame S) (s : Finset g.Tile) (a : g.Tile → ℝ)
    (hval : ∀ i ∈ s, Value ((g.scanner P E k h).pane i) w E (g.cell i) (solo f) (a i))
    (gain : r ≤ ∑ i ∈ s, (g.cell i).mu * a i) :
    g.Coupon P w k h (solo f) r := by
  classical
  refine ⟨E, fun i => if i ∈ s then a i else 0, fun i => ?_, gain.trans ?_⟩
  · dsimp only; split
    · exact hval _ ‹_›
    · exact solo_zero
  · simp [mul_ite]

variable [PrismAPI] [Flow.Laws G.flow] [Probing G]

lemma tag_rebate (x : Desk G α) {I : Band} (slim : Slim p I) {m} {ι : K →+* F}
    {f} (tag : PowerTag ι I m x f)
    {s : ℝ} (hs : 0 ≤ s) (small : s*I.b ≤ ell p) :
    Local.AddBound x ⟨p,v⟩ m s f (s * (finrank ℚ K * m * ell p - m * I.ell)) := by
  obtain ⟨J,b⟩ := rho_high p I.b
  rw [show s * (finrank ℚ K * m * ell p - m * I.ell) =
    finrank ℚ K * m * (ell p * s) - I.ell * (s * m) by ring]
  apply solo_limit x hs f (v.comp ι) J (2 * (s * m))
  intro g P
  let E := Classical.ofNonempty (α := Frame S)
  refine solo_coupon g E (g.active I) (fun i => (m * g.depth P s i : ℕ) * P.μ) ?_ ?_
  · intro i mem
    have a := Mesh.lap_at mem
    let node : Node K J := (⟨_, a.bound b⟩,1)
    exact active_single v x tag E node a (RingHom.ext (fun _ => rfl)) hs small
  · calc
      _ = (I.ell - 2*g.err) * (s*m) := by ring
      _ ≤ (∑ i ∈ g.active I, (g.cell i).ell) * (s*m) :=
        mul_le_mul_of_nonneg_right (by linarith [(g.clip_ell slim).2,g.δ_err]) (by positivity)
      _ ≤ _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [← mul_assoc, Nat.cast_mul]
        exact (mul_le_mul_of_nonneg_right (g.weighted_depth P hs i) (by positivity)).trans
          (by apply le_of_eq; ring)
end OAI.NumberTheory.RankCircuits.WPrism
