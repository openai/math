module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Construct
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Melt
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.InputProof

/-!
# Freezing windows

The elementary window laws (including lattice operations) pass to
cooling zooms via series.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN Analysis.Langlands.Square _root_.MeasureTheory Filter Topology

variable {G : Geo finiteKit} {A : AL} {w b c : ℝ} {f : Image}

public def freeze (Z : Zoom G) (W : Image → Em G A) (f : Image) :=
  Classical.epsilon (Series Z (fun i => W (Zoom.t i • f)))

public lemma zoom_tiny : Tendsto Zoom.t Zoom.U.f (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).mono_left UFrame.omega_le_atTop)

public lemma Frame.energy_tiny (hf : Frame f) (hb : 0 < b) :
    ∀ᶠ i in Zoom.U.f, EnergyLE (Zoom.t i • f) b := by
  obtain ⟨c,-,h⟩ := hf.energy_bound
  filter_upwards [(zoom_tiny.mul_const c).eventually (ge_mem_nhds (by simpa using hb))]
    with i hi
  exact (h.smul (Zoom.t_pos i).le).enlarge hi

public lemma Fits.tiny (hf : Fits .zoom w c f) (hb : 0 < b) :
    ∀ᶠ i in Zoom.U.f, Fits .base w b (Zoom.t i • f) := by
  filter_upwards [hf.energy_tiny hb] with i hi
  have g := hf.smul (Zoom.t_pos i).le
  exact ⟨g.toFrame,g.narrow,fun _ => hi⟩

variable {B : Bank} [B.OK] {k : ℕ}
    {W : Image → Em B.geo A} (Z : Zoom B.geo)
    (l : Glass B k (Fits .base w b) W) (hb : 0 < b)
include l hb

public lemma frozen (hf : Fits .zoom w c f) :
    Series Z (fun i => W (Zoom.t i • f)) (freeze Z W f) := by
  obtain ⟨d,hd,h⟩ := hf.bound
  refine Classical.epsilon_spec (UniformSeries.exists_series ⟨0,d,hd,?_⟩ Z)
  filter_upwards [hf.tiny hb] with i hi
  rw [mul_zero]
  exact ⟨l.nonneg hi,l.cap_fits hi (mul_nonneg (Zoom.t_pos i).le hd) (h.smul (Zoom.t_pos i).le)⟩

omit l hb in
private lemma sup_zoom (i) (f g : Image) :
    Zoom.t i • (f ⊔ g) = (Zoom.t i • f) ⊔ (Zoom.t i • g) :=
  funext fun _ => mul_max_of_nonneg _ _ (Zoom.t_pos i).le

public lemma frozen_glass [EmCoreTheorem] [UltraResults] [MeltAPI] :
    Glass (zoomBank B Z) k (Fits .zoom w c) (freeze Z W) := by
  have : Control Z.geo := Z.ul.control
  have : Split Z.geo := Z.ul.split
  have s {f} (hf : Fits .zoom w c f) := frozen Z l hb hf
  have z := series_c0 Z A
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro f hf
    exact z.le (s hf) ((hf.tiny hb).mono fun _ => l.nonneg)
  · exact (frozen Z l hb (fits_zero hb.le)).eq z (.of_forall fun i => by rw [smul_zero,l.zero])
  · intro f g hf hg h
    refine (s hf).le (s hg) ?_
    filter_upwards [hf.tiny hb,hg.tiny hb] with i hi ki
    exact l.mono hi ki (h.mono fun _ j => mul_le_mul_of_nonneg_left j (Zoom.t_pos i).le)
  · dsimp +instances only [zoomBank]
    intro f q hf hq hn x
    exact (iff_of_eq (congrArg (x ≤ ·) ((s (hf.collar hq hn)).eq
      ((s hf).inf (series_shade B Z A hq)) (by
        filter_upwards [hf.tiny hb] with i hi
        rw [show Zoom.t i • collar f q = collar (Zoom.t i • f) (Zoom.t i • q) from
          funext fun _ => mul_min_of_nonneg _ _ (Zoom.t_pos i).le]
        exact l.collar_window hi (hq.const_smul _) (hn.mono fun _ => mul_nonneg (Zoom.t_pos i).le)
      )))).trans le_inf_iff
  · dsimp +instances only [zoomBank]
    intro f g hf hg hs x
    rw [← le_inf_iff]
    exact iff_of_eq (congrArg (x ≤ ·) ((s (hf.inf hg.toFrame)).eq ((s hf).inf (s hg)) (by
      filter_upwards [hf.tiny hb,hg.tiny hb,hs.tiny hb] with i hi ki ui
      rw [sup_zoom] at ui
      rw [show Zoom.t i • (f ⊓ g) = (Zoom.t i • f) ⊓ (Zoom.t i • g) from
        funext fun _ => mul_min_of_nonneg _ _ (Zoom.t_pos i).le]
      exact l.inf_window hi ki ui)))
  · dsimp +instances only [zoomBank]
    intro f g hf hg hs x
    rw [← sup_le_iff]
    exact iff_of_eq (congrArg (· ≤ x) ((s hs).eq ((s hf).sup (s hg)) (by
      filter_upwards [hf.tiny hb,hg.tiny hb,hs.tiny hb] with i hi ki ui
      rw [sup_zoom] at ui ⊢
      exact l.sup_window hi ki ui)))
  · intro f hf
    refine zoom_lon (s hf).rep ?_
    filter_upwards [hf.tiny hb] with i hi
    rw [l.lon_eq hi]
    simp_rw [Pi.smul_apply,smul_eq_mul, integral_const_mul]
    ring
  · intro f g hf hg hs
    refine zoom_dist_sq (s hf).rep (s hg).rep ?_
    filter_upwards [hf.tiny hb,hg.tiny hb,hs.tiny hb] with i hi ki ui
    rw [sup_zoom] at ui
    rw [Em.dist_state,l.dist_sq hi ki ui]
    simp_rw [Pi.smul_apply,smul_eq_mul, ← mul_sub,mul_pow,integral_const_mul]
    ring
  · dsimp +instances only [zoomBank]
    intro f t hf ht X x v
    rw [← sees_drop]
    refine iff_of_eq (congrArg (Sees · x v) ((s (hf.peel ht)).eq
      (z.sup ((s hf).translate (-t))) ?_))
    filter_upwards [hf.tiny hb] with i hi
    rw [mul_neg,← l.peel_window hi (mul_nonneg (Zoom.t_pos i).le ht)]
    congr 1
    ext
    simp only [peel,Pi.smul_apply,smul_eq_mul,mul_max_of_nonneg _ _ (Zoom.t_pos i).le,
      mul_zero,mul_sub]

public lemma frozen_spend {p : ℕ} [Fact p.Prime]
    (hf : Fits .zoom w c f) {d} (hd : 0 ≤ d) :
    Series Z (fun i => W (spend .base p d (Zoom.t i • f)))
      (freeze Z W (spend .zoom p d f)) := by
  refine (frozen Z l hb (hf.spend p hd)).congr ?_
  rcases hd.eq_or_lt with e|e
  · subst d
    filter_upwards [hf.tiny hb] with i hi
    rw [spend,spend,ite_eq_left rfl,zero_mul]
    exact l.ae_window hi hi.fade0.symm
  · filter_upwards [hf.energy_tiny (mul_pos e (log_prime_pos p))] with i hi
    rw [spend,spend,ite_eq_right e.ne',smul_zero]
    exact l.ae_window (fits_zero hb.le) hi.fade_eq.symm

end OAI.NumberTheory.Langlands.WeightMonodromy.MT

