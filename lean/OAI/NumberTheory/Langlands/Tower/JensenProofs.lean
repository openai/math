module

public import OAI.NumberTheory.Langlands.Tower.Jensen
public import OAI.NumberTheory.Langlands.Tower.GaussResults.Gauss
import OAI.NumberTheory.Langlands.Tower.JensenLift
import OAI.NumberTheory.Langlands.Mean.Tight

/-!
# Classical Jensen on a disc or annulus

The terminal is a lift of a compact Cantor set near one point. In period
transfer we can parameterize the base already in the source-shift coordinate;
then no need to average over several branches ourselves.

For the annulus, use slack to put the two outer Gauss nodes _inside_ the
annulus, realizing the comparison classically by tight means. For the
disc one outer node suffices. Finally apply the lifting theorem.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tower

open ArithmeticGeometry.Langlands

variable {t a b c d : ℝ} {p : ℕ} [Fact p.Prime]

lemma interp (ht : t ∈ Set.Icc (0 : ℝ) 1) (ha : a ≤ c) (hb : b ≤ d) :
    t*a + (1-t)*b ≤ t*c + (1-t)*d :=
  add_le_add (mul_le_mul_of_nonneg_left ha ht.1)
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht.2))

lemma interp_le (ht : t ∈ Set.Icc (0 : ℝ) 1) (ha : a ≤ c) (hb : b ≤ c) :
    t*a + (1-t)*b ≤ c :=
  (interp ht ha hb).trans_eq (by ring)

lemma interp_deep (ht : t ∈ Set.Icc (0 : ℝ) 1) {x : Cp p}
    (ha : Deep p x a) (hb : Deep p x b) : Deep p x (t*a + (1-t)*b) := by
  rcases le_total a b with h | h
  · exact hb.mono (interp_le ht h le_rfl)
  · exact ha.mono (interp_le ht le_rfl h)

variable [GaussResults]

/-- Disc Jensen statement. -/
public theorem jensenDisc_of_gauss : JensenDisc where
  exists_terminal {p} _ {r r' η} {D} hr hr' hη hrη T x hx := by
    have hη' := Set.Ioo_subset_Icc_self hη
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show r < r' - η*(D+1) by linarith only [hrη])
    have hq0 := hr.trans hq
    have hqr : (q : ℝ) < r' :=
      hq'.trans (sub_lt_self _ (mul_pos hη.1 (by positivity)))
    let S := {z : Cp p | Deep p (z - 1) r}
    let C := {z : Cp p | Deep p (z - 1) r ∧ Shallow p (z - 1) r'}
    have unit (v) (hv : v ∈ S) : Depth p v 0 := depth_one.of_sub hv hr
    obtain ⟨K, hK, hK', ν, hν⟩ := GaussResults.cantor (1 : Cp p) D
    have sub : K ⊆ S := fun v hv =>
      (hK' v hv).deep.mono (hq.trans hqr |>.le.trans hr')
    obtain ⟨μ, tight, hμ, -⟩ := GaussResults.collar (1 : Cp p) q hq hqr
    let ι : C → S := fun v => ⟨v, v.prop.1⟩
    refine ⟨_, T.proper.isCompact_preimage hK, fun u hu => hK' _ hu,
      hasJensen_lift (ν := ν) sub hη' (fun v hv => (unit v hv).deep)
        (fun v hv => (unit v hv).shallow)
        (tight.map (f := ι) (continuous_subtype_val.subtype_mk _)) ?_ ?_⟩
    · intro b d e bd be hd he
      rw [Mean.map_apply]
      have h₁ := hν b bd hd
      obtain ⟨h₂, h₃⟩ := hμ b (be.comp ι) fun v => he (ι v)
      have slack : η * (D+1) + (1-η) * q ≤ r' := by
        linarith only [hq', mul_nonneg hη'.1 hq0.le]
      have cap := (interp hη' h₁ h₂).trans slack
      refine (hx.mono cap).trans ?_
      by_cases h : Deep p (1 - b) r'
      · exact h.mono cap
      obtain ⟨s, hs⟩ := exists_depth p (show 1 - b ≠ 0 by
        intro hh
        exact h (hh.symm ▸ deep_zero))
      have hlt := (not_le.mp (mt hs.deep_iff.mpr h)).trans_le hr'
      refine interp_deep hη' (hs.deep.mono (ν.le_const bd fun u => (hd u).le ?_)) h₃
      apply hs.shallow.of_sub _ hlt
      simpa using (hK' _ u.prop).deep
    · intro d e bd be hd he
      have inv (v) (hv : v ∈ S) := (unit v hv).inv
      refine (inv _ (T.projects x)).deep.mono (interp_le hη' (ν.le_const bd fun u =>
        (hd u).le (inv _ (sub u.prop)).shallow) ?_)
      exact (μ.map ι).le_const be fun v => (he v).le (inv _ v.prop).shallow

omit [GaussResults] in
lemma radii {w m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    ∃ (r R : ℚ) (t : ℝ), (0 : ℝ) < r ∧ (r : ℝ) < R ∧ t ∈ Set.Icc (0 : ℝ) 1 ∧
      t*R + (1-t)*r = m ∧ t*w + (1-t)*r ≤ δ := by
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (lt_min hm (half_pos hδ))
  obtain ⟨hrm, hrδ⟩ := lt_min_iff.mp hr'
  obtain ⟨R, hR⟩ := exists_rat_gt (max m ((m-r)*w/(δ/2) + r))
  obtain ⟨hmR, hs⟩ := max_lt_iff.mp hR
  have hrR := hrm.trans hmR
  have hp := sub_pos.mpr hrR
  let t : ℝ := (m-r)/(R-r : ℝ)
  have ht := div_pos (sub_pos.mpr hrm) hp
  have ht' := (div_lt_one hp).mpr (sub_lt_sub_right hmR r)
  refine ⟨r, R, t, hr, hrR, ⟨ht.le, ht'.le⟩, ?_, ?_⟩
  · have e : t * (R-r : ℝ) = m-r := div_mul_cancel₀ _ hp.ne'
    linarith only [e]
  · have htw : t*w < δ/2 := by
      dsimp [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hp, mul_comm (δ/2)]
      exact (div_lt_iff₀ (half_pos hδ)).mp (by linarith only [hs])
    change 0 < t at ht
    linarith only [htw, hrδ, mul_pos ht hr]

lemma annulus_mean {l u : ℝ} (r : ℚ) (hl : l < r) (hu : (r : ℝ) < u) :
    let S := {z : Cp p | Deep p z l ∧ Shallow p z u}
    ∃ μ : Mean S, μ.Tight ∧
      (∀ a : Cp p, ∀ {e : S → ℝ}, HasBound e →
        (∀ z : S, Deep p ((z : Cp p) - a) (e z)) → μ e ≤ r ∧ Deep p a (μ e)) ∧
      (∀ {e : S → ℝ}, HasBound e →
        (∀ z : S, Deep p (z : Cp p)⁻¹ (e z)) → μ e ≤ -(r : ℝ)) := by
  have h := GaussResults.collar (0 : Cp p) r hl hu
  have eq : {z : Cp p | Deep p (z - 0) l ∧ Shallow p (z - 0) u} =
      {z : Cp p | Deep p z l ∧ Shallow p z u} := by simp
  rw [eq] at h
  simpa only [sub_zero, zero_sub, deep_neg] using h

/-- Annular Jensen with base terminal near `π` at depth D; target at depth v.
The annulus can be taken as wide as needed in the proof.
-/
public theorem exists_annulus_jensen {π : Cp p} {v w η : ℝ} {D : ℕ}
    (hπ : Depth p π w) (hv : 0 < v) (hvw : v ≤ w) (hw : w < D)
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) (hs : η * (D+1) < v) :
    ∃ l u : ℝ, 0 < l ∧ l ≤ v ∧ v ≤ u ∧
      ∀ (T : Tower (Cp p) {z | Deep p z l ∧ Shallow p z u}) (x : T.X),
        Depth p (T.proj x) v → ∃ U : Set T.X, IsCompact U ∧
          (∀ y ∈ U, Depth p (T.proj y - π) D) ∧ T.HasJensen x U η := by
  have he := Set.Ioo_subset_Icc_self hη
  have hp := sub_pos.mpr hη.2
  let m := (v - η*w) / (1-η)
  let δ := (v - η*(D+1)) / (1-η)
  have hm : 0 < m := div_pos (sub_pos.mpr
    ((mul_lt_mul_of_pos_left (by linarith only [hw]) hη.1).trans hs)) hp
  have hδ : 0 < δ := div_pos (sub_pos.mpr hs) hp
  have meq : η*w + (1-η)*m = v := by
    have h : m * (1-η) = v - η*w := div_mul_cancel₀ _ hp.ne'
    linarith only [h]
  have δeq : η*(D+1) + (1-η)*δ = v := by
    have h : δ * (1-η) = v - η*(D+1) := div_mul_cancel₀ _ hp.ne'
    linarith only [h]
  obtain ⟨r, R, t, hr, hR, ht, eq, slack⟩ := radii (w := w) hm hδ
  obtain ⟨l, hl, hl'⟩ := exists_between (lt_min hv hr)
  obtain ⟨hlv, hlr⟩ := lt_min_iff.mp hl'
  obtain ⟨u, hu⟩ := exists_gt (max w (R : ℝ))
  obtain ⟨hwu, hRu⟩ := max_lt_iff.mp hu
  let S := {z : Cp p | Deep p z l ∧ Shallow p z u}
  obtain ⟨K, hK, hK', ν, hν⟩ := GaussResults.cantor π D
  have depth (z) (hz : z ∈ K) : Depth p z w := hπ.of_sub (hK' z hz).deep hw
  have sub : K ⊆ S := fun z hz =>
    ⟨(depth z hz).deep.mono (hlv.le.trans hvw), (depth z hz).shallow.mono hwu.le⟩
  obtain ⟨μ, tight, low, linv⟩ := annulus_mean (p := p) r hlr (hR.trans hRu)
  obtain ⟨μ', tight', high, hinv⟩ := annulus_mean (p := p) R (hlr.trans hR) hRu
  have mix (e : S → ℝ) : μ.mix μ' ht e = t*μ' e + (1-t)*μ e := (add_comm ..)
  refine ⟨l, u, hl, hlv.le, hvw.trans hwu.le, fun T x hx =>
    ⟨_, T.proper.isCompact_preimage hK, fun y hy => hK' _ hy,
      hasJensen_lift (ν := ν) sub he (fun _ hz => hz.1) (fun _ hz => hz.2)
        (tight.mix tight' ht) ?_ ?_⟩⟩
  · intro a d e bd be hd hh
    rw [mix]
    obtain ⟨lr, la⟩ := low a be hh
    obtain ⟨hR', ha⟩ := high a be hh
    by_cases h : Shallow p (π - a) w
    · obtain ⟨b, hb⟩ := exists_depth p h.ne_zero
      have hbw := hb.deep.le h
      have dc : ν d ≤ b := by
        refine ν.le_const bd fun z => (hd z).le (hb.shallow.of_sub ?_ (hbw.trans_lt hw))
        simpa using (hK' _ z.prop).deep
      have ac : Deep p a b := by
        simpa using (hπ.deep.mono hbw).sub hb.deep
      exact (hx.deep.mono ((interp he (dc.trans hbw)
        ((interp ht hR' lr).trans_eq eq)).trans_eq meq)).sub
        (interp_deep he (ac.mono dc) (interp_deep ht ha la))
    · have da : Depth p a w := by
        have hlt : ‖a - π‖ < ‖π‖ := by rwa [norm_sub_rev, hπ.norm_eq, ← not_shallow]
        have hnorm :=
          (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne).trans
            (max_eq_right hlt.le)
        exact hπ.of_norm_eq (by simpa using hnorm)
      have cap := (interp he (hν a bd hd)
        ((interp ht (ha.le da.shallow) lr).trans slack)).trans_eq δeq
      exact (hx.deep.mono cap).sub (da.deep.mono (cap.trans hvw))
  · intro d e bd be hd hh
    rw [mix]
    refine hx.inv.deep.mono ?_
    have dc : ν d ≤ -w :=
      ν.le_const bd fun z => (hd z).le (depth _ z.prop).inv.shallow
    refine (interp he dc (interp ht (hinv be hh) (linv be hh))).trans ?_
    rw [← meq, ← eq]
    exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.Tower
