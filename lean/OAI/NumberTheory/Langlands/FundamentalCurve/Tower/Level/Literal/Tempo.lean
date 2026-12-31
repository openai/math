module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Refrain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Tariff
public import OAI.NumberTheory.Langlands.DiffusePencil
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Dial.Travel
import OAI.NumberTheory.Langlands.FundamentalCurve.Drift
import OAI.NumberTheory.Langlands.PaidExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SampleSeq
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Beta
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPrices
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# Repeating a script
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal

open ED Division

variable {d : Type} {C : Type} [CommRing C]
variable [Division] [Fintype d]
variable {k : Type} [Field k] [Algebra K0 k] [Algebra k C]
variable {p : Framed k d C} {r : Framed.Route d C} {D : Dial} {z : C}
variable [Laws]
open Trop ArithmeticIntersections Arith

variable {R : Arith} {X : R.Bundle} {s : k →+* R.k} {ℓ ℓ₀ : TorsionLength R}

open Filter
open scoped Ac

structure Tempo (pace : ℕ → ℕ → ℝ) (ε : ℝ) : Prop where
  zero i : pace i 0 = 0
  subadd i m n : pace i (m+n) ≤ pace i m + pace i n
  late : ∃ m : ℕ, 0 < m ∧ ∀ᶠ i in (hyperfilter ℕ).toFilter, pace i m ≤ m * ε

omit [Division] [Laws] in
lemma tempo_common {ι : Type} {pace : ι → ℕ → ℝ} {ε : ℝ}
    (h : ∀ σ : ℕ → ι, Tempo (pace ∘ σ) ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ i k, pace i (m*k) ≤ m * k * ε :=
  subadditive_common_multiple
    (fun i => (h (fun _ => i)).zero 0)
    (fun i => (h (fun _ => i)).subadd 0)
    (fun σ => (h σ).late)

omit [Division] [Laws] [Algebra K0 k] in
lemma tempo_seq {V : ℕ → Type} [∀ i, Lattice (V i)] [∀ i, Nonempty (V i)]
    (S : LatticeData.Sequence k C V) {x y : System k C} (A : S.latSeq)
    (h : ∀ i, (S.lat i).Tight x (A.val i) ∧ (S.lat i).Tight y (A.val i))
    {ε : ℝ} (hb : S.data.alpha |x.term - y.term| < ε) :
    Tempo (fun i m => S.scale i * (S.lat i).drift x y (A.val i) m) ε where
  zero i := by rw [(S.lat i).drift_zero, mul_zero]
  subadd i m n := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (LatticeData.drift_add (h i).1 (h i).2 m n) (S.nonneg i)
  late := S.exists_late_step A (fun i => (h i).1) (fun i => (h i).2) hb

def pace (ℓ : TorsionLength R) (r : Framed.Route d C) (f : Script (d → ℚ)) (u : Cˣ)
    {P : R.G} (ρ : C →ₐ[k] R.End s P) (L : Width d → Form P) (w : ℝ) (m : ℕ) : ℝ :=
  let g := f.repeats m
  w⁻¹ * ((ℓ.pole (L 0) (L g.width)
    (KEnd.hom (ρ (g.jump r * u ^ m : Cˣ)))).toReal / R.rank P)

omit [Division] [Laws] [Algebra K0 k] in
lemma mild {P : R.G} {F : Form P} (t : ℓ.Tariff) {ρ : C →ₐ[k] R.End s P}
    (h : F.On ρ) (A B : F.Component) {m w : ℝ} (hw : 0 < w)
    (hb : edist A.val B.val ≤ ENNReal.ofReal (m * w)) :
    w⁻¹ * (h.lat t).δ A B ≤ max m 0 / R.rank P := by
  rw [inv_mul_eq_div, div_le_iff₀ hw, h.delta, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (R.rank_nonneg _)
  have hi : ℓ.pole B A (aid P) ≤ ENNReal.ofReal (max m 0 * w) := by
    rw [edist_comm] at hb
    exact (t.le ..).trans ((Form.pole_aid_le_edist ..).trans
      (hb.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left ..) hw.le))))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hi).trans
    (ENNReal.toReal_ofReal (by positivity)).le

variable [HaveDiffuse] [Uncountable k]
variable (t : ℓ.Tariff) (g : ℓ₀.FullTariff)
variable (f : Script (d → ℚ)) (u : Cˣ) {ε : ℝ}

section
variable {L : ℕ → Width d → Form X.gen} {q : Reading k (R.End s X.gen) C}
include t g

lemma tempo_many (hm : ManyUnits k C) (h : D.rel p z r)
    (hq : q.OK (X.meter s))
    (ht : ∀ i, p.Tile X (q.eval i) (L i))
    (hb : ∃ M, ∀ i, edist (L i 0) X.form ≤ ENNReal.ofReal (M * q.weight i))
    (he : q.beta (X.form.fee s ℓ) |f.song p r - prin k u| < ε) :
    Tempo (fun i => pace ℓ r f u (q.eval i) (L i) (q.weight i)) ε := by
  obtain ⟨reg,carries⟩ := g.priced s X.form
  have := t.carries s X.form
  let Pm (i) : ℓ.Sample s (X.meter s) (X.form.fee s ℓ) (q.eval i) :=
    ⟨_, X.form, _, hq.rat i, fun _ => rfl, fun _ => rfl⟩
  let S : LatticeData.Sequence k C (fun _ => X.form.Component) := t.sampleSeq hq hm Pm
  have eq : q.beta (X.form.fee s ℓ) = S.data.alpha :=
    (hq.prices_beta _).unique (t.sampleSeq_prices hq hm Pm) hm
  let A (i W) : X.form.Component := ⟨L i W,(ht i).finite W⟩
  have ja (i) : X.form.On (q.eval i) := ⟨hq.rat i,hm⟩
  have ha (i) : p.Accurate (S.lat i) (A i) :=
    fun W x => (ja i).paid_exact g t ((ht i).step W x)
  obtain ⟨M,b⟩ := hb
  let A₀ : S.latSeq := ⟨fun i => A i 0,
    ⟨⟨max M 0 / X.rank, fun i => mild t (ja i) X.form.base (A i 0)
        (hq.pos i) ((edist_comm ..).trans_le (b i))⟩,
     ⟨max M 0 / X.rank, fun i => mild t (ja i) (A i 0) X.form.base (hq.pos i) (b i)⟩⟩⟩
  rw [eq, Script.song, sub_sub, ← System.term_single, ← System.term_mul] at he
  convert tempo_seq S A₀ (fun i => h.tight (ha i) f u) he using 1
  funext i m
  rw [h.drift_eq (ha i)]
  change _ = _ * ((ja i).lat t).δ _ (((ja i).lat t).perm _ _)
  rw [(ja i).delta_perm]; rfl

omit t [Laws] in
public lemma tile_map {C' : Type} [CommRing C'] [Algebra k C']
    {ρ : C →ₐ[k] R.End s X.gen} {ρ' : C' →ₐ[k] R.End s X.gen} {V}
    (h : p.Tile X ρ V) (a : C →ₐ[k] C') (ha : ∀ x, ρ' (a x) = ρ x)
    (hr : ∀ y, (X.meter s).rat (ρ' y)) :
    (p.map a).Tile X ρ' V := by
  obtain ⟨reg,carries⟩ := g.priced s X.form
  refine ⟨hr,fun W x => ?_⟩
  rw [p.system_map]
  exact (h.step W x).map a
    { pos := fun _ => zero_lt_one
      rat := fun _ => hr
      bound := fun y => ⟨_,fun _ => (mul_one ((X.meter s).height (ρ' y))).symm.le⟩ }
    ha

lemma tempo (h : D.rel p z r)
    (hq : q.OK (X.meter s))
    (ht : ∀ i, p.Tile X (q.eval i) (L i))
    (hb : ∃ M, ∀ i, edist (L i 0) X.form ≤ ENNReal.ofReal (M * q.weight i))
    (he : q.beta (X.form.fee s ℓ) |f.song p r - prin k u| < ε) :
    Tempo (fun i => pace ℓ r f u (q.eval i) (L i) (q.weight i)) ε := by
  obtain ⟨reg,carries⟩ := g.priced s X.form
  have := t.carries s X.form
  rw [← hq.beta_inc, Trop.map_abs, map_sub, ← f.song_map, map_prin] at he
  convert tempo_many t g f _ hq.manyUnits (h.map q.inc) hq.localize
    (fun i => tile_map g (ht i) q.inc (q.localize_inc i) (hq.localize.rat i)) hb he using 1
  funext i m
  dsimp only [pace]
  rw [Script.jump_mapRoute, ← map_pow, ← map_mul, Units.coe_map]
  simp [q.localize_inc]

end

variable {ι : Type} (w : ι → ℝ) (ρ : ι → C →ₐ[k] R.End s X.gen)
variable {V : ι → Width d → Form X.gen}

@[expose] public def play {P : R.G} (w : ι → ℝ) (ρ : ι → C →ₐ[k] R.End s P)
    (σ : ℕ → ι) : Reading k (R.End s P) C := ⟨w ∘ σ, ρ ∘ σ⟩

@[expose] public def Under (ℓ : TorsionLength R) (r : Framed.Route d C)
    (f : Script (d → ℚ)) (u : Cˣ) (ρ : C →ₐ[k] R.End s X.gen)
    (V : Width d → Form X.gen) (b w : ℝ) : Prop :=
  ∀ m : ℕ, ℓ.pole (V 0) (V (f.repeats m).width)
    (KEnd.hom (ρ ((f.repeats m).jump r * u ^ m : Cˣ))) ≤
    ENNReal.ofReal (m * b * w * X.rank)

omit [Laws] [HaveDiffuse] [Uncountable k] in
include t in
lemma under_of {ρ : C →ₐ[k] R.End s X.gen} {V : Width d → Form X.gen}
    (hp : p.Tile X ρ V) (hx : 0 < X.rank)
    {w : ℝ} (hw : 0 < w) (m : ℕ)
    (hb : ∀ j : ℕ, pace ℓ r f u ρ V w (m*j) ≤ m * j * ε) :
    Under (X := X) ℓ r (f.repeats m) (u ^ m) ρ V (m*ε) w := by
  have fin (W z) : ℓ.pole (V 0) (V W) (KEnd.hom (ρ z)) < ⊤ := by
    refine (t.le ..).trans_lt ?_
    let e := KEnd.hom (ρ z)
    change (V 0).pole (V W) e < ⊤
    have h : X.form.pole (V W) e < ⊤ := by
      rw [show e = e ≫ₐ aid _ by simp]
      exact (Form.pole_seq _ X.form _ _ _).trans_lt
        (ENNReal.add_lt_top.mpr ⟨hp.rat z, Form.edist_lt_top.mp
          (by rw [edist_comm]; exact hp.finite _)⟩)
    rw [show e = aid _ ≫ₐ e by simp]
    exact (Form.pole_seq _ X.form _ _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨Form.edist_lt_top.mp (hp.finite _),h⟩)
  intro j
  rw [← Script.repeats_mul, ← pow_mul, ← ENNReal.ofReal_toReal (fin _ _).ne]
  apply ENNReal.ofReal_le_ofReal
  rw [← div_le_iff₀ hx, ← div_le_iff₀ hw, ← mul_assoc, mul_comm (j : ℝ), div_eq_inv_mul]
  exact hb j

include t g

lemma there (h : D.rel p z r)
    (hx : 0 < X.rank)
    (ht : ∀ i, p.Tile X (ρ i) (V i))
    (hb : ∃ M, ∀ i, edist (V i 0) X.form ≤ ENNReal.ofReal (M * w i))
    (hr : ∀ σ, (play w ρ σ).OK (X.meter s))
    (he : ∀ σ, (play w ρ σ).beta (X.form.fee s ℓ) |f.song p r - prin k u| < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, m ∣ n → ∀ i,
      Under (X := X) ℓ r (f.repeats n) (u ^ n) (ρ i) (V i) (n*ε) (w i) := by
  obtain ⟨M,b⟩ := hb
  let speed (i) := pace ℓ r f u (ρ i) (V i) (w i)
  obtain ⟨m,hm,ok⟩ := tempo_common (pace := speed) (fun σ =>
    tempo t g f u h (hr σ) (fun i => ht (σ i)) ⟨M,fun i => b (σ i)⟩ (he σ))
  refine ⟨m,hm,?_⟩
  rintro _ ⟨n,rfl⟩ i
  have hw : 0 < w i := (hr (fun _ => i)).pos 0
  apply under_of t f u (ht i) hx hw
  intro j
  simpa only [mul_assoc, Nat.cast_mul, speed] using ok i (n*j)

/-- Uniform repetition trick: a bound for ultra-prices on arbitrary sequences
gives the right bound for every signed repetition after replacing the script
and unit by multiples. -/
public theorem there_back (h : D.rel p z r)
    (hx : 0 < X.rank)
    (ht : ∀ i, p.Tile X (ρ i) (V i))
    (hb : ∃ M, ∀ i, edist (V i 0) X.form ≤ ENNReal.ofReal (M * w i))
    (hr : ∀ σ, (play w ρ σ).OK (X.meter s))
    (he : ∀ σ, (play w ρ σ).beta (X.form.fee s ℓ) |f.song p r - prin k u| < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ i,
      Under (X := X) ℓ r (f.repeats m) (u ^ m) (ρ i) (V i) (m*ε) (w i) ∧
      Under (X := X) ℓ r (f.repeats m).neg (u ^ m)⁻¹ (ρ i) (V i) (m*ε) (w i) := by
  have eq : |f.neg.song p r - prin k u⁻¹| = |f.song p r - prin k u| := by
    rw [show f.neg.song p r = - f.song p r by simp [Script.song, Script.neg],
      prin_inv, ← neg_sub', abs_neg]
  obtain ⟨m,hm,a⟩ := there t g f u w ρ h hx ht hb hr he
  obtain ⟨n,hn,b⟩ := there t g f.neg u⁻¹ w ρ h hx ht hb hr (fun σ => eq ▸ he σ)
  refine ⟨m*n, Nat.mul_pos hm hn, fun i => ⟨a _ (dvd_mul_right _ _) i, ?_⟩⟩
  rw [← inv_pow]
  exact b _ (dvd_mul_left _ _) i

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
