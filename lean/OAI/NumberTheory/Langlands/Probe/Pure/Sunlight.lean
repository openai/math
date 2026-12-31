module

public import OAI.NumberTheory.Langlands.Probe.Pure.Shadow
public import OAI.NumberTheory.Langlands.Probe.Lucent
import OAI.NumberTheory.Langlands.Price.DContinuous
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import OAI.NumberTheory.Langlands.Price.Sends.Supports
import OAI.NumberTheory.Langlands.PhaseLaw.PhaseLimit

/-!
# Sunlight

Literal pure finite-price refinement estimates. Here we present a single
checkpoint for price-assay purposes, lending the dyadic preview
recognition also the pure-approximant description.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe.Pure
open _root_.CategoryTheory Limits DG Filter Topology
open scoped Real

section
variable {A B C : TriCat.{0}}

/-- One-way expense in phase bounds. -/
structure Cost (P : Price A) (X : A) (Q : Price B) (Y : B) (e : ℝ) : Prop where
  ge {p} : P.Ge p X → Q.Ge (p-e) Y
  low {p} : P.Low p X → Q.Low (p+e) Y

/-- A quantitative discrepancy bound between two priced objects. -/
structure Gap (P : Price A) (X : A) (Q : Price B) (Y : B) (e : ℝ) : Prop where
  pos : 0 ≤ e
  preserve : Cost P X Q Y e
  reflect : Cost Q Y P X e
  mass : dist (P.mass X) (Q.mass Y) ≤ e * P.mass X
  charge : dist (P.Z X) (Q.Z Y) ≤ e * P.mass X
  test (p : ℝ) : dist (P.r p X) (Q.r p Y) ≤ e * P.mass X

variable {P : Price A} {Q : Price B} {R : Price C} {X : A} {Y : B} {Z : C} {a b : ℝ}

lemma Cost.mono (h : Cost P X Q Y a) (le : a ≤ b) : Cost P X Q Y b where
  ge g := Thread.ge_mono Q (h.ge g) (by linarith)
  low l := Q.low_mono (h.low l) (by linarith)

lemma Cost.trans (h : Cost P X Q Y a) (k : Cost Q Y R Z b) : Cost P X R Z (a+b) where
  ge g := by rw [← sub_sub]; exact k.ge (h.ge g)
  low l := by rw [← add_assoc]; exact k.low (h.low l)

lemma Gap.trans (h : Gap P X Q Y a) (k : Gap Q Y R Z b) (ha : a ≤ 1)
    {c} (le : a + 2*b ≤ c) : Gap P X R Z c := by
  have sp := h.pos
  have tp := k.pos
  have bound : Q.mass Y ≤ 2*P.mass X := by
    have m := h.mass
    rw [Real.dist_eq,abs_le] at m
    nlinarith [P.mass_nonneg X]
  have via {D : Type} [MetricSpace D] {x y z : D}
      (l : dist x y ≤ a * P.mass X)
      (r : dist y z ≤ b * Q.mass Y) : dist x z ≤ c * P.mass X := by
    calc
      _ ≤ a * P.mass X + b * (2*P.mass X) :=
        (dist_triangle x y z).trans (add_le_add l (r.trans (by gcongr)))
      _ = (a + 2*b) * P.mass X := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right le (P.mass_nonneg X)
  exact ⟨by linarith,(h.preserve.trans k.preserve).mono (by linarith),
    (k.reflect.trans h.reflect).mono (by linarith),via h.mass k.mass,
    via h.charge k.charge,fun p => via (h.test p) (k.test p)⟩

private lemma cost_close {Q : Price A} (h : P.Close Q a) (X) : Cost P X Q X a where
  ge g := h.disp.sends.ge g
  low g := h.disp.sends.low g

lemma gap_close {Q : Price A} (h : P.Close Q a) (ab : a ≤ b) (hb : b ≤ 1/8) (X) :
    Gap P X Q X (16*b) := by
  have pos := h.nonneg
  have bp := pos.trans ab
  have est : Real.exp a ≤ 1 + 2*a := by
    apply (Real.exp_bound_div_one_sub_of_interval pos (by linarith)).trans
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have m := P.mass_nonneg X
  refine ⟨by linarith,(cost_close h X).mono (by linarith),
    (cost_close h.symm X).mono (by linarith),?_,?_,?_⟩
  · rw [dist_comm,Real.dist_eq]
    exact (h.abs_mass X).trans (mul_le_mul_of_nonneg_right (by linarith) m)
  · rw [dist_comm,dist_eq_norm]
    exact (h.error X).trans (mul_le_mul_of_nonneg_right (by linarith) m)
  · intro p
    rw [dist_comm,Real.dist_eq]
    apply (h.abs_r (by linarith) p X).trans
    calc
      _ ≤ 2 * (2*b * (2 * P.mass X)) := by
        gcongr <;> linarith
      _ ≤ 16 * b * P.mass X := by nlinarith

lemma gap_compare {F : A ⥤ B} (c : Dyadic.Comparison P Q F a)
    (e : TriCat.Exact F) (ab : a ≤ b) (hb : b ≤ 1/8) (X) :
    Gap P X Q (F.obj X) (16*b) := by
  have ap := c.pos
  have bp := ap.trans ab
  have p := Real.pi_le_four
  have cos : 1 - 4*b ≤ Real.cos (π*a) := by
    have t := Real.abs_cos_sub_cos_le (π*a) 0
    rw [Real.cos_zero,sub_zero,abs_of_nonneg (mul_nonneg Real.pi_pos.le ap),abs_le] at t
    nlinarith
  have sharp := c.sharp (by linarith)
  have two (X) : Q.mass (F.obj X) ≤ 2 * P.mass X := by
    have half : 1/2 ≤ Real.cos (π*a) := by linarith
    linarith [(mul_le_mul_of_nonneg_right half (Q.mass_nonneg _)).trans (sharp X).2.2.2]
  obtain ⟨ge,lo,l,u⟩ := sharp X
  have m := P.mass_nonneg X
  refine ⟨by positivity,Cost.mono (a := a) ⟨fun h => c.sends.ge h,fun h => c.sends.low h⟩
    (by linarith),Cost.mono (a := 0) ⟨fun h => by rw [sub_zero]; exact ge _ h,
    fun h => by rw [add_zero]; exact lo _ h⟩ (by positivity),?_,?_,?_⟩
  · rw [dist_comm, Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr l)]
    nlinarith [two X,(mul_le_mul_of_nonneg_right cos (Q.mass_nonneg _)).trans u]
  · rw [c.charge,dist_self]; positivity
  · have mm : MeshMatch P Q F a :=
      ⟨e,c.charge,c.sends,two,fun x =>
        by linarith [(sharp x).2.2.1,P.mass_nonneg x]⟩
    intro t
    rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr
      (c.sends.r_le (by linarith) e c.charge t X))]
    calc
      _ ≤ π * (2*a) * (2*P.mass X) := by linarith [mm.upper_r ap t X]
      _ ≤ 4 * (2*b) * (2*P.mass X) := by gcongr
      _ = _ := by ring

lemma Gap.limit {q : ℕ → Price B} {y : ℕ → B} {e : ℕ → ℝ}
    (h : ∀ᶠ i in atTop, Gap P X (q i) (y i) (e i))
    (t : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun i => (q i).phase (y i)) atTop (𝓝 (P.phase X)) := by
  obtain ⟨u,v,_,g,l⟩ := P.bounded_lt X
  refine PhaseLaw.tendsto (a := u-1) (b := v+1) (P.phaseLaw X)
    (Eventually.of_forall fun i => (q i).phaseLaw _) ?_ (fun p => ?_)
  · filter_upwards [h,t.eventually (ge_mem_nhds zero_lt_one)] with i hi ei
    have c := hi.preserve.mono ei
    exact (q i).ae_Icc ⟨c.ge (P.high_ge g),c.low l⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun i => dist_nonneg)
      (h.mono (fun i hi => (dist_comm _ _).trans_le (hi.test p)))
      (by simpa using t.mul_const (P.mass X))

end

open _root_.OAI.NumberTheory.Langlands.Probe.Dyadic

variable {ι : Type} [Fintype ι]

/-- n-th mesh parameter (each axis). -/
abbrev stride (z : ι → ℂ) (n : ℕ) := (zoom ι n).param z

/-- An explicit multiple (depending only on d) of the Euler dyadic comparison
cost `loss`, which is itself a fixed finite weighted sum of step / Im zᵢ. -/
def fee (d : ι → ℕ) (z : ι → ℂ) (n : ℕ) :=
  80 * ((1 + buffer (dim d)) * loss d z n)

variable (d : ι → ℕ) {A : DGCat.{0}} [Stable A]

/-- Pure finite-price contribution to windows:mesh. Uniform estimates. -/
structure Sun
    (V : (ι → ℂ) → Price (cat 𝔻 d A).triCat) (W : (ι → ℂ) → Price (D d A)) : Prop where
  infinite {z} (hz : z ∈ upper) (n) (fine : fee d z n ≤ 1) (X) :
    Gap (V z) X
      (W (stride z n)) ((mesh d n A).obj X)
      (fee d z n)
  finite {z} (hz : z ∈ upper) {m n} (le : m ≤ n) (fine : fee d z m ≤ 1) (X) :
    Gap (W (stride z n)) X
      (W (stride z m)) (((Dyadic.sub ι le).res d A).obj X)
      (fee d z m)

variable {d} {V : (ι → ℂ) → Price (cat 𝔻 d A).triCat}
    {W : (ι → ℂ) → Price (D d A)}

theorem Sun.limit (s : Sun d V W) {z} (hz : z ∈ upper) (X) :
    Tendsto (fun n => (W (stride z n)).phase ((mesh d n A).obj X))
      atTop (𝓝 ((V z).phase X)) := by
  have t : Tendsto (fee d z) atTop (𝓝 0) := by
    unfold fee
    simpa using (((Dyadic.tends d hz).const_mul (1 + buffer (dim d))).const_mul 80)
  exact Gap.limit ((t.eventually (ge_mem_nhds zero_lt_one)).mono
    (fun n small => s.infinite hz n small X)) t

variable [Price.Brody]

private lemma im_le (d : ι → ℕ) {z} (hz : z ∈ upper)
    {m n} (le : m ≤ n) (i) :
    (stride z n i).im⁻¹ ≤ loss d z m := by
  have pos (k) (j) : 0 < (stride z k j).im := (zoom ι k).param_mem hz j
  have coeff (j) : (1 : ℝ) ≤ (Price.brody (dim d) + d j) * drift d j :=
    one_le_mul_of_one_le_of_one_le
      ((Price.Brody.bound (dim d)).one_le.trans (by simp)) (by simp [drift])
  calc
    _ ≤ (stride z m i).im⁻¹ := by
      rw [← one_div,← one_div]
      apply one_div_le_one_div_of_le (pos m i)
      simp [stride, Zoom.param_im, zoom]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) le) (hz i).le
    _ ≤ _ := by
      unfold loss slippage
      refine le_trans ?_ (Finset.single_le_sum
        (fun j _ => div_nonneg ((coeff j).trans' zero_le_one) (pos m j).le)
        (Finset.mem_univ i))
      rw [← one_div]
      exact div_le_div_of_nonneg_right (coeff i) (pos m i).le

omit [Price.Brody] in
private lemma through {z} {m}
    (fine : fee d z m ≤ 1) {C E : TriCat.{0}} {P Q : Price C} {R S : Price E}
    {F : C ⥤ E} {l}
    (a : Q.Close P l) (la : l ≤ buffer (dim d) * loss d z m)
    (c : Dyadic.Comparison Q R F (loss d z m)) (e : TriCat.Exact F)
    (b : R.Close S (buffer (dim d) * loss d z m)) (X) :
    Gap P X S (F.obj X) (fee d z m) := by
  let t := (1 + buffer (dim d)) * loss d z m
  have lt : loss d z m ≤ t := by
    dsimp only [t]
    rw [add_mul,one_mul]
    exact le_add_of_nonneg_right (a.nonneg.trans la)
  have lt' : buffer (dim d) * loss d z m ≤ t := by
    dsimp only [t]
    rw [add_mul,one_mul]
    exact le_add_of_nonneg_left c.pos
  change 80*t ≤ 1 at fine
  have small : t ≤ 1/8 := by linarith
  have h := gap_close a.symm (la.trans lt') small X
  have k := gap_compare c e lt small X
  change Gap _ _ _ _ (80*t)
  exact (h.trans k (by linarith) (c := 48*t) (by linarith)).trans
    (gap_close b lt' small _) (by linarith) (by linarith)

variable [ForecastAPI] [Price.RelationAPI] [OrchidAPI.{0}]
    [CurryAPI.{0}] [Price.DiagPeakAPI] [RectangleAPI.{0}] [Root.SeedAPI] [Root.PusherAPI]

lemma bridge_forecast {P : Price A.triCat} (pc : P.Complete)
    (w : Calendar d P W) {E r}
    (e : Forecast d (tests ℤ d A) P E r)
    {z} (hz : z ∈ upper) {M} (b : ∀ i, (z i).im⁻¹ ≤ M) :
    (E z).Close (W z) (buffer (dim d) * M) := by
  rw [e.survey.eq (meshForecast d ⟨P,pc⟩) hz]
  exact compare w hz b

lemma sunlight (r : Dyadic.Radiance d)
    {P : Price A.triCat} (pc : P.Complete)
    (v : Preview (.id _) P V) (w : Calendar d P W) : Sun d V W := by
  obtain ⟨U,E,f⟩ := r.refinement pc
  obtain ⟨_,e⟩ := f.forecast
  have close {z} (hz : z ∈ upper) {m n} (le : m ≤ n) :
      (E (stride z n)).Close (W (stride z n)) (buffer (dim d) * loss d z m) :=
    bridge_forecast pc w e ((zoom ι n).param_mem hz) (im_le d hz le)
  constructor
  · intro z hz n fine
    rw [r.unique v f.preview pc hz]
    have t := close hz (le_refl n)
    exact through fine (.refl _) t.nonneg (f.infinite hz n) (mesh d n A).exact t
  · intro z hz m n le fine
    exact through fine (close hz le) le_rfl (f.finite hz le) ((Dyadic.sub ι le).res d A).exact
      (close hz le_rfl)

end OAI.NumberTheory.Langlands.Probe.Pure

namespace OAI.NumberTheory.Langlands.Probe.Pure

open _root_.CategoryTheory DG

variable {ι : Type} [Fintype ι] (d : ι → ℕ)

/-- Pure finite price existence, characterization and the refinement
comparison. This augments the dyadic recognition criterion with the
literal pure-price ingredients; steps are in probe units.
For the weak limit see also `Sun.limit`. -/
structure Daybreak : Prop where
  dyadic : Dyadic.Radiance d
  exists_calendar {T : DGCat.{0}} [Stable T] {P : Price T.triCat} (pc : P.Complete) :
    ∃ W, Calendar d P W
  unique {T : DGCat.{0}} [Stable T] {P : Price T.triCat} {V W} :
    Calendar d P V → Calendar d P W → Set.EqOn V W upper
  exists_line (T : DGCat.{0}) [Stable T] (y : ι → ℤ) :
    ∃ L : Enh T (cat ℤ d T), Nonempty (L.h ⊣ see y)
  display {T : DGCat.{0}} [Stable T] {P : Price T.triCat} {W}
      (w : Calendar d P W) {z} (hz : z ∈ upper)
      {y} {L : Enh T (cat ℤ d T)} (a : L.h ⊣ see y) :
    (P.scale (weight d z y) (-left d z (realInt y))).Display (W z) L.h
  compare {T : DGCat.{0}} [Stable T] {P : Price T.triCat}
      (pc : P.Complete) {W} (w : Calendar d P W) {E r}
      (e : Forecast d (tests ℤ d T) P E r)
      {z} (hz : z ∈ upper) {M} (b : ∀ i, (z i).im⁻¹ ≤ M) :
    (E z).Close (W z) (buffer (dim d) * M)
  sun {T : DGCat.{0}} [Stable T] {P : Price T.triCat} (pc : P.Complete)
      {V W}
      (v : Dyadic.Preview (.id (cat Dyadic.𝔻 d T)) P V) (w : Calendar d P W) :
    Sun d V W

end OAI.NumberTheory.Langlands.Probe.Pure
