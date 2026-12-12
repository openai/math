module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Recurrence
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Contractions

/-!
# Square limits

Sequential convergence and weak order (order up to zero squared distance)
in the macroscopic space. No finiteness/locality assumptions.
-/

public section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState

open Filter Topology
open scoped Alphabet unitInterval

variable {ι : Type*} {B : ScaledFamily ι}
variable [StateSpace.Facts]
variable {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable {x y z w u v : LimitState B X}

local notation "ofR" => algebraMap ℝ (RealGerm B.U)

theorem sq_geo_two (x y u v : LimitState B X) (t : I) :
    sq (geo x y t) (geo u v t) ≤ (1 - ofR t) * sq x u + ofR t * sq y v := by
  rw [← (x.represents.geo y.represents t).sq_eq (u.represents.geo v.represents t), ← sq_rep x u, ← sq_rep y v,
    ← map_one ofR, ← map_sub]
  simp only [StateFamily.sq, ← Scale.eval_const_mul, ← Scale.eval_add]
  refine B.eval_mono (Eventually.of_forall fun i =>
    (pow_le_pow_left₀ dist_nonneg (CAT.dist_chord_le ..) 2).trans ?_)
  have ht := unitInterval.nonneg t
  have ht' := unitInterval.one_minus_nonneg t
  linear_combination
    ((t:ℝ) * (1 - (t:ℝ))) *
      sq_nonneg (dist (x.rep i) (u.rep i) - dist (y.rep i) (v.rep i))

theorem sq_geo_add (x y u v : LimitState B X) (t : I) :
    sq (geo x y t) (geo u v t) ≤ sq x u + sq y v :=
  (sq_geo_two ..).trans (add_le_add
    (mul_le_of_le_one_left (sq_ge_zero ..) (sub_le_self _
      (by simpa using (algebraMap_strictMono (RealGerm B.U)).monotone (unitInterval.nonneg t))))
    (mul_le_of_le_one_left (sq_ge_zero ..)
      (by simpa using (algebraMap_strictMono (RealGerm B.U)).monotone t.property.2)))

theorem sq_small (h : ∀ ε > (0:ℝ), sq x y ≤ ofR ε) : sq x y = 0 := by
  refine le_antisymm ?_ (sq_ge_zero ..)
  rw [← sq_rep, ← map_zero ofR, ← trim_const]
  apply trim_gap
  intro ε hε
  rw [trim_const, map_zero, zero_add]
  exact h ε hε

variable {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
variable {Z : ι → Type} [∀ i, AddCommGroup (Z i)] [∀ i, Alphabet (Z i)]

variable {p q : LimitState B Y}

theorem sq_backwards (h : sq x y = 0) : sq y x = 0 := (sq_comm ..).trans h

theorem SqLim.of_sq_zero (h : sq x y = 0) : SqLim (fun _ => x) y :=
  fun ε hε => Eventually.of_forall fun _ =>
    h.trans_le (by simpa using (algebraMap_strictMono (RealGerm B.U)).monotone hε.le)

theorem SqLim.const (x : LimitState B X) : SqLim (fun _ => x) x :=
  .of_sq_zero (sq_self _)

variable {a b : ℕ → LimitState B X} {c : ℕ → LimitState B Y}

theorem SqLim.mono (h : SqLim a x) (h' : ∀ n, sq (c n) p ≤ sq (a n) x) :
    SqLim c p :=
  fun ε hε => (h ε hε).mono fun n => (h' n).trans

private theorem triangle {ε : ℝ}
    (h : sq x y ≤ ofR (ε / 4)) (k : sq y z ≤ ofR (ε / 4)) :
    sq x z ≤ ofR ε :=
  (sq_triangle x y z).trans ((mul_le_mul_of_nonneg_left (add_le_add h k) (by norm_num)).trans
    (by rw [← map_ofNat ofR 2, ← map_add, ← map_mul]; apply le_of_eq; congr 1; ring))

theorem SqLim.unique (h : SqLim a x) (k : SqLim a y) : sq x y = 0 := by
  refine sq_small fun ε hε => ?_
  obtain ⟨n, hn, kn⟩ := ((h (ε/4) (by positivity)).and (k (ε/4) (by positivity))).exists
  exact triangle ((sq_comm ..).trans_le hn) kn

theorem SqLim.of_close (h : SqLim a x)
    (hb : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, sq (a n) (b n) ≤ ofR ε) :
    SqLim b x :=
  fun ε hε => ((h _ (by positivity : (0:ℝ) < ε/4)).and (hb _ (by positivity : (0:ℝ) < ε/4))).mono
    fun _ hn => triangle ((sq_comm ..).trans_le hn.2) hn.1

theorem SqLim.trans (h : SqLim a x) (hxy : sq x y = 0) : SqLim a y := by
  intro ε hε
  filter_upwards [h (ε/4) (by positivity)] with n hn
  exact triangle hn (hxy.trans_le (by positivity))

theorem SqLim.congr (h : SqLim a x) (h' : ∀ n, sq (a n) (b n) = 0) :
    SqLim b x :=
  h.of_close fun ε hε => Eventually.of_forall fun n => (h' n).trans_le (by positivity)

theorem SqLim.two {d : ℕ → LimitState B Z} {r : LimitState B Z} (h : SqLim a x) (k : SqLim c p)
    (h' : ∀ n, sq (d n) r ≤ sq (a n) x + sq (c n) p) :
    SqLim d r := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with n hn kn
  exact (h' n).trans ((add_le_add hn kn).trans (by rw [← map_add, add_halves]))

theorem SqLim.inf (h : SqLim a x) (k : SqLim b y) :
    SqLim (fun n => a n ⊓ b n) (x ⊓ y) :=
  h.two k fun _ => sq_inf ..

theorem SqLim.sup (h : SqLim a x) (k : SqLim b y) :
    SqLim (fun n => a n ⊔ b n) (x ⊔ y) :=
  h.two k fun _ => sq_sup ..

theorem SqLim.geo (h : SqLim a x) (k : SqLim b y) (t : I) :
    SqLim (fun n => LimitState.geo (a n) (b n) t) (LimitState.geo x y t) :=
  h.two k fun _ => sq_geo_add ..

theorem SqLim.pack (h : SqLim a x) (k : SqLim c p) :
    SqLim (fun n => LimitState.pack (a n) (c n)) (LimitState.pack x p) :=
  h.two k fun _ => (sq_pack ..).le

theorem SqLim.shift (h : SqLim a x) (s : ℝ) :
    SqLim (fun n => (a n).shift s) (x.shift s) :=
  h.mono fun _ => (sq_shift_shift ..).le

theorem SqLim.gradeQuotient (h : SqLim a x) {e : ∀ i, X i ≃ Y i × Z i} (he : Tile e) :
    SqLim (fun n => LimitState.gradeQuotient e (a n)) (LimitState.gradeQuotient e x) :=
  h.mono fun _ => sq_gradeQuotient he _ _

theorem SqLim.gradeKernel (h : SqLim a x) {e : ∀ i, X i ≃ Y i × Z i} (he : Tile e) :
    SqLim (fun n => LimitState.gradeKernel e (a n)) (LimitState.gradeKernel e x) :=
  h.mono fun _ => sq_gradeKernel he _ _

theorem SqLim.relabel (h : SqLim a x) {e : ∀ i, X i ≃ Y i} (he : B.QuasiAdditiveEquiv e) :
    SqLim (fun n => LimitState.relabel e (a n)) (LimitState.relabel e x) :=
  h.mono fun _ => (sq_relabel he _ _).le

theorem SqLim.of_D (ha : ∀ n, Band 0 1 (a n)) (hx : Band 0 1 x)
    (h : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, D (a n) x ≤ ofR ε ∧ D x (a n) ≤ ofR ε) :
    SqLim a x := by
  intro ε hε
  filter_upwards [h _ (half_pos hε)] with n hn
  refine ((ha n).sq_le hx).trans ?_
  rw [sub_zero, map_one, one_mul]
  exact (add_le_add hn.1 hn.2).trans (by rw [← map_add, add_halves])

/-! ## Order -/

theorem SqLE.of_le (h : x ≤ y) : SqLE x y := by simp [SqLE, inf_eq_left.mpr h]

@[refl] theorem SqLE.refl (x : LimitState B X) : SqLE x x := .of_le le_rfl

theorem SqLE.of_lim (h : SqLim a x) (k : SqLim b y) (hab : ∀ n, SqLE (a n) (b n)) :
    SqLE x y :=
  (h.congr hab).unique (h.inf k)

theorem SqLE.congr (h : SqLE x y) (hx : sq x u = 0) (hy : sq y v = 0) : SqLE u v :=
  .of_lim (.of_sq_zero hx) (.of_sq_zero hy) fun _ => h

theorem SqLE.of_eq (h : sq x y = 0) : SqLE x y :=
  (SqLE.refl x).congr (sq_self x) h

theorem SqLE.antisymm (h : SqLE x y) (k : SqLE y x) : sq x y = 0 := by
  exact sq_trans h (sq_backwards (by rw [inf_comm]; exact k))

theorem SqLE.sup_eq (h : SqLE x y) : sq (x ⊔ y) y = 0 :=
  le_antisymm
    (by simpa [show sq x (x ⊓ y) = 0 from h] using sq_sup_left x (x ⊓ y) y)
    (sq_ge_zero ..)

theorem SqLE.trans (h : SqLE x y) (k : SqLE y z) : SqLE x z :=
  (SqLE.of_le (show x ⊓ y ≤ y ⊔ z from inf_le_right.trans le_sup_left)).congr
    (sq_backwards h) k.sup_eq

theorem SqLE.map (h : SqLE x y) (f : LimitState B X → LimitState B Y) (hf : Monotone f)
    (hc : ∀ x y, sq (f x) (f y) ≤ sq x y) : SqLE (f x) (f y) :=
  (SqLE.of_le (hf (show x ⊓ y ≤ y from inf_le_right))).congr
    (sq_backwards (le_antisymm ((hc ..).trans (show sq x _ = 0 from h).le) (sq_ge_zero ..)))
    (sq_self ..)

theorem SqLE.map₂ (h : SqLE x y) (k : SqLE p q)
    (f : LimitState B X → LimitState B Y → LimitState B Z)
    (hf : ∀ {x y p q}, x ≤ y → p ≤ q → f x p ≤ f y q)
    (hc : ∀ x y p q, sq (f x p) (f y q) ≤ sq x y + sq p q) :
    SqLE (f x p) (f y q) :=
  (h.map (f · p) (fun _ _ h => hf h le_rfl)
    (fun a b => by simpa using hc a b p p)).trans <|
  k.map (f y) (fun _ _ h => hf le_rfl h) (fun a b => by simpa using hc y y a b)

theorem SqLE.inf (h : SqLE x y) (k : SqLE u v) : SqLE (x ⊓ u) (y ⊓ v) :=
  h.map₂ k _ inf_le_inf sq_inf

theorem SqLE.sup (h : SqLE x y) (k : SqLE u v) : SqLE (x ⊔ u) (y ⊔ v) :=
  h.map₂ k _ sup_le_sup sq_sup

theorem SqLE.le_inf (h : SqLE x y) (k : SqLE x z) : SqLE x (y ⊓ z) := by simpa using h.inf k

theorem SqLE.sup_le (h : SqLE x z) (k : SqLE y z) : SqLE (x ⊔ y) z := by simpa using h.sup k

theorem SqLE.pack (h : SqLE x y) (k : SqLE p q) :
    SqLE (LimitState.pack x p) (LimitState.pack y q) :=
  h.map₂ k _ pack_mono (fun _ _ _ _ => (sq_pack ..).le)

theorem SqLE.geo (h : SqLE x y) (k : SqLE u v) (t : I) :
    SqLE (LimitState.geo x u t) (LimitState.geo y v t) :=
  h.map₂ k (LimitState.geo · · t) (fun hy hv => geo_mono hy hv t) (fun _ _ _ _ => sq_geo_add ..)

theorem SqLE.shift (h : SqLE x y) (s : ℝ) : SqLE (x.shift s) (y.shift s) :=
  h.map (·.shift s) (fun _ _ he => shift_mono_left he _) (fun _ _ => (sq_shift_shift ..).le)

theorem SqLE.gradeQuotient (h : SqLE x y) {e : ∀ i, X i ≃ Y i × Z i} (he : Tile e) :
    SqLE (LimitState.gradeQuotient e x) (LimitState.gradeQuotient e y) :=
  h.map _ (fun _ _ => gradeQuotient_mono he) (sq_gradeQuotient he)

theorem SqLE.gradeKernel (h : SqLE x y) {e : ∀ i, X i ≃ Y i × Z i} (he : Tile e) :
    SqLE (LimitState.gradeKernel e x) (LimitState.gradeKernel e y) :=
  h.map _ (fun _ _ => gradeKernel_mono he) (sq_gradeKernel he)

theorem SqLE.relabel (h : SqLE x y) {e : ∀ i, X i ≃ Y i} (he : B.QuasiAdditiveEquiv e) :
    SqLE (LimitState.relabel e x) (LimitState.relabel e y) :=
  h.map _ (fun _ _ => relabel_mono he) fun _ _ => (sq_relabel he _ _).le

theorem sqLE_pack : SqLE (pack x p) (pack y q) ↔ SqLE x y ∧ SqLE p q :=
  ⟨fun h => ⟨by simpa using h.gradeQuotient .refl, by simpa using h.gradeKernel .refl⟩,
    fun h => h.1.pack h.2⟩

theorem sqLE_relabel {e : ∀ i, X i ≃ Y i} (he : B.QuasiAdditiveEquiv e) :
    SqLE (relabel e x) (relabel e y) ↔ SqLE x y :=
  ⟨fun h => by simpa [relabel_symm_cancel he] using h.relabel he.symm, fun h => h.relabel he⟩

theorem sqLim_pack : SqLim (fun n => pack (a n) (c n)) (pack x p) ↔ SqLim a x ∧ SqLim c p :=
  ⟨fun h => ⟨by simpa using h.gradeQuotient .refl, by simpa using h.gradeKernel .refl⟩,
    fun h => h.1.pack h.2⟩

theorem sqLim_relabel {e : ∀ i, X i ≃ Y i} (he : B.QuasiAdditiveEquiv e) :
    SqLim (fun n => relabel e (a n)) (relabel e x) ↔ SqLim a x :=
  ⟨fun h => by simpa [relabel_symm_cancel he] using h.relabel he.symm, fun h => h.relabel he⟩

end OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState
