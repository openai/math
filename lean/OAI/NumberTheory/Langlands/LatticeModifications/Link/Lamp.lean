module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Tables
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Clean
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Rent
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Spring
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section

/-!
## Fare — Raw prices on the displacement cone

With the notation of Tables, for a vertex and color, the raw signal
`fare` is the truncated polynomial reading. Truncate exactly at
the forest tax plus a payment for the capped depths already incurred.
The signal can be used for vertical heights: the truncation level
itself is a positive concave function of panel depths. After rebating
that payment, one has an imputed price again.

Before working with speech comparisons, we record the basic geometric
and rebate formulas.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open _root_.CategoryTheory AG Space Wall

variable {R : Roster} {S : Shape R}
section
variable (A : ValEnv R.k)
    (δ : R.meadow S.Rung A.R)

def sounding (j : S.Panel) (c : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i : Option (S.Seat j) =>
    i.elim c (fun k => trill A 1 c (cell δ j k))

lemma sounding_nonneg (j : S.Panel) {c} (h : 0 ≤ c) : 0 ≤ sounding A δ j c :=
  Finset.le_inf' _ _ (fun i _ => by cases i; exact h; exact trill.nonneg _ zero_le_one h _)

lemma sounding_le_cap (j c) : sounding A δ j c ≤ c :=
  Finset.inf'_le _ (Finset.mem_univ none)

lemma sounding_le_cell (j c i) : sounding A δ j c ≤ trill A 1 c (cell δ j i) :=
  Finset.inf'_le _ (Finset.mem_univ (some i))

variable {A δ} {y : S.sailSpace A.R}

lemma Bridle.sounding_eq [HarnessLaw S] (e : Bridle y δ) (j c) :
    sounding A δ j c = trill A 1 c (e.m j) := by
  apply le_antisymm
  · obtain ⟨i,h⟩ := HarnessLaw.unit A y e.toHarness j
    refine (sounding_le_cell A δ j c i).trans (trill.mono A zero_le_one ?_)
    rw [e.eqn]
    simpa using mul_dvd_mul_left (e.m j) (h.dvd (a := 1))
  apply Finset.le_inf'
  intro i _
  cases i
  · exact trill.cap ..
  · exact trill.mono A zero_le_one ⟨_,e.eqn ..⟩

lemma fan_pos (f : Fan S) (j : S.Panel) : 0 < f.speed j :=
  div_pos (by positivity) f.W_pos

end
namespace Dialect

variable {J C I : Type} {O : Layer S}
    (D : Dialect J C S.Panel I) (f : Fan S) (u : ℝ)
    (t : Tables O (Option S.Panel) I)
    (A : ValEnv R.k) (δ : R.meadow S.Rung A.R)

def clip (j : S.Panel) : ℝ :=
  sounding A δ j (2 * D.D * (f.speed j * u))

def z (j : S.Panel) : ℝ :=
  D.clip f u A δ j / (f.speed j * u) - D.D

/-- Rebate in vertical units. -/
def rebate (v : Option S.Panel) : ℝ :=
  ∑ j, D.slope f.speed v j * D.clip f u A δ j

def entry (v : Option S.Panel) : ℝ :=
  ∑ j, D.slope f.speed v j * (f.speed j * D.D)

def fare (x : O.space A.R) (v : Option S.Panel) (i : I) : ℝ :=
  t.trillAt A (D.T v i*u + D.rebate f u A δ v) x δ v i

def impute (x : O.space A.R) (v : Option S.Panel) (i : I) : ℝ :=
  (D.fare f u t A δ x v i - D.rebate f u A δ v) / u

variable {u}

lemma clip_nonneg (hu : 0 < u) (h : 0 ≤ D.D) (j) :
    0 ≤ D.clip f u A δ j :=
  sounding_nonneg A δ j (mul_nonneg (by positivity) (mul_pos (fan_pos ..) hu).le)

lemma z_mem (hu : 0 < u) (h : 0 ≤ D.D) (j) :
    D.z f u A δ j ∈ Set.Icc (-D.D) D.D := by
  have p := mul_pos (fan_pos f j) hu
  unfold z
  have l := div_nonneg (D.clip_nonneg f A δ hu h j) p.le
  have r : D.clip f u A δ j / (f.speed j * u) ≤ 2*D.D :=
    (div_le_iff₀ p).mpr (sounding_le_cap ..)
  constructor <;> linarith only [l,r]

lemma rebate_eq (hu : 0 < u) (v) :
    D.rebate f u A δ v / u = D.bias (D.z f u A δ) v + D.entry f v := by
  rw [← D.slope_bias f.speed (fan_pos f), rebate, entry,
    Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold z
  field_simp [(fan_pos f j).ne']
  ring

lemma fare_entry (hu : 0 < u) (x v i) :
    D.bias (D.z f u A δ) v + D.impute f u t A δ x v i =
      D.fare f u t A δ x v i / u - D.entry f v := by
  rw [impute,sub_div,D.rebate_eq f A δ hu]
  ring

variable {D f A δ} [HarnessLaw S]
    {y : S.sailSpace A.R} (e : Bridle y δ)

lemma rebate_le (nz : ∀ j, e.m j ≠ 0) (v) :
    D.rebate f u A δ v ≤ ∑ j, D.slope f.speed v j * A.val (A.ι (e.m j)) := by
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_
    (D.slope_pos _ _ _ (fan_pos ..)).le
  rw [clip,e.sounding_eq,trill.ne A (nz _),one_mul]
  exact min_le_right ..

lemma clip_true (hu : 0 < u) {j} (h : D.z f u A δ j < D.D) :
    e.m j ≠ 0 ∧ D.clip f u A δ j = A.val (A.ι (e.m j)) := by
  have l : D.clip f u A δ j < 2 * D.D * (f.speed j * u) :=
    (div_lt_iff₀ (mul_pos (fan_pos ..) hu)).mp
      (by unfold z at h; linarith only [h])
  rw [clip,e.sounding_eq] at l ⊢
  rcases eq_or_ne (e.m j) 0 with r|n
  · rw [r,trill.zero] at l; exact (lt_irrefl _ l).elim
  rw [trill.ne A n,one_mul] at l ⊢
  exact ⟨n,min_eq_right ((min_lt_iff.mp l).resolve_left (lt_irrefl _)).le⟩

lemma rebate_true (hu : 0 < u) (h : ∀ j, D.z f u A δ j < D.D) (v) :
    D.rebate f u A δ v = ∑ j, D.slope f.speed v j * A.val (A.ι (e.m j)) :=
  Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (clip_true e hu (h j)).2

end Dialect
end OAI.NumberTheory.Langlands.LatticeModifications.Link

/-!
## Decode — Decoding a cone speech

`Decodes` is a substitution rule: in computing raw prices from
cone coordinates one may use imputed prices from *any* compatible
lift to the sail. It is sampled by a single inspection; this permits
selecting the accuracy before the thresholds, trial and depth scale.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open _root_.CategoryTheory AG Space Wall

variable {R : Roster} {S : Shape R} {O : Layer S} {f : Fan S}
    (w : f.Wrap) (h : (1 : ℕ∞) ≤ O.level)
    {J C I : Type}

def Dialect.say (D : Dialect J C S.Panel I) (f : Fan S) (u : ℝ)
    (A : ValEnv R.k) (δ : R.meadow S.Rung A.R) (cap : ℝ)
    (x : Option S.Panel → I → ℝ) : Speech S.Panel I :=
  ⟨D.z f u A δ,cap,x⟩

lemma Dialect.say_good {D : Dialect J C S.Panel I} {u} {A : ValEnv R.k}
    {δ : R.meadow S.Rung A.R} {cap} {x : Option S.Panel → I → ℝ}
    (hu : 0 < u) (hd : 0 ≤ D.D) (hc : 0 ≤ cap) (hx : ∀ v i, 0 ≤ x v i) :
    (D.say f u A δ cap x).Good D :=
  ⟨fun j => (D.z_mem f A δ hu hd j).1,hc,hx⟩

structure Decodes [LinearOrder J] [LinearOrder C] [Fintype J] [Fintype C] [Nonempty C]
    (m : Bean (w.sailModel O h).farm.param.Touch (Option S.Panel) I)
    (D : Dialect J C S.Panel I)
    (u : ℝ) (t : Tables O (Option S.Panel) I) : Prop extends t.Cash where
  replay (a : (w.sailModel O h).farm.param.Touch)
    (alg : IsAlgClosed a.A.K)
    (δ : R.meadow S.Rung a.A.R)
    (e : Bridle ((w.sailView O h).app a.x) δ)
    {cap : ℝ} (hc : 0 ≤ cap) :
    (D.say f u a.A δ cap (D.impute f u t a.A δ ((w.sailModel O h).map.app a.x))).sounds D =
      (D.say f u a.A δ cap (marks m u a)).sounds D

private lemma bump {k : Type} [CommRing k] (A : ValEnv k)
    (x : A.R) {r T b v} (hr : 0 ≤ r) (ht : 0 ≤ T) (bv : b ≤ v) :
    b ≤ v + trill A r (T+b-v) x := by
  rcases eq_or_ne x 0 with rfl|n
  · rw [trill.zero]
    linarith only [ht]
  rw [trill.ne A n,add_min]
  refine le_min (by linarith only [ht]) (bv.trans (le_add_of_nonneg_right ?_))
  exact mul_nonneg hr (A.val_nonneg (mt A.ι_eq_zero.mp n))

namespace Tables.Reads
variable {w h} [LinearOrder I] [HarnessLaw S]
    {t : Tables O (Option S.Panel) I}
    {l : Lace (w.sailModel O h).special.gd (Option S.Panel) I}
    {q : Inspection (w.sailModel O h).space} {c : Option S.Panel → I → q.ι}
    {D : Dialect J C S.Panel I}
    (r : t.Reads w h l (D.slope f.speed) q c)
    {u : ℝ}

include r

lemma nonneg (hu : 0 < u)
    (a : (w.sailModel O h).farm.param.Touch) (alg : IsAlgClosed a.A.K)
    {δ : R.meadow S.Rung a.A.R}
    (e : Bridle ((w.sailView O h).app a.x) δ)
    (v i) (ht : 0 ≤ D.T v i) :
    0 ≤ D.impute f u t a.A δ ((w.sailModel O h).map.app a.x) v i := by
  have ht' := mul_nonneg ht hu.le
  refine div_nonneg (sub_nonneg.mpr ?_) hu.le
  rw [Dialect.fare]
  by_cases nz : ∀ j, e.m j ≠ 0
  · obtain ⟨b,-,eqn⟩ := r.pull a.A alg a.x δ e nz
    rw [eqn]
    exact bump _ _ (r.pos ..).le ht' (D.rebate_le e nz v)
  push Not at nz
  rw [r.vanish a.A alg a.x δ e nz]
  exact le_add_of_nonneg_left ht'

variable [LinearOrder J] [LinearOrder C] [Fintype J] [Fintype C] [Nonempty C]
    {m : Bean (w.sailModel O h).farm.param.Touch (Option S.Panel) I}

lemma decodes (law : m.Law) {P} (clean : D.Clean m P u) (box : 12 / D.a < D.D)
    (exact : ∀ v i, Fret.Catches m q (c v i) (t.rate v i) v i P) :
    Decodes w h m D u t := by
  refine ⟨r.toCash,?_⟩
  intro a alg δ e cap hc
  have hu := clean.trial.money
  have hd : 0 ≤ D.D := by linarith only [clean.depth]
  have lo := fun v i => r.nonneg hu a alg e v i (clean.trial.hier.pos ..).le
  symm
  refine Speech.Echo.eq clean.toFit
    (Dialect.say_good hu hd hc (fun v i => div_nonneg (law.values ..) hu.le))
    (Dialect.say_good hu hd hc lo) ⟨rfl,?_⟩
  intro b
  have high (j) : D.z f u a.A δ j < D.D :=
    b.elim (fun h => (h.2 j).2.trans_lt box) (fun h => (h.2 j).2.trans_lt box)
  obtain ⟨z,g,eqn⟩ := r.pull a.A alg a.x δ e fun j => (D.clip_true e hu (high j)).1
  refine ⟨rfl,Speech.through clean.toFit rfl
    (Fret.mirror law clean.trial exact alg g lo ?_)⟩
  intro v i
  dsimp only [Dialect.say]
  rw [Dialect.impute,div_mul_cancel₀ _ hu.ne',Dialect.fare,eqn]
  dsimp only
  rw [← D.rebate_true e hu high, add_sub_cancel_right, add_sub_cancel_left,
    min_eq_right (trill.cap ..)]

end Tables.Reads
end OAI.NumberTheory.Langlands.LatticeModifications.Link

/-!
## Lamp — Beams into positive heights

Evaluate cone prices on a family of test points. We may start on a
meadow, for example. Each beam gives a Verdant height.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open _root_.CategoryTheory AG Space Wall Till

variable {J C I : Type}

namespace Speech
variable {A : Type} [Fintype A]
    [LinearOrder J] [LinearOrder C] [Fintype J] [Fintype C] [Nonempty C]
    {D : Dialect J C A I} {s : Speech A I}

lemma bound (f : D.Fit) (g : s.Good D) (b : D.Beam) :
    (s.sounds D).bill b ∈ Set.Icc 0 (D.d * s.cap) := by
  have rate : s.cap ≤ D.d * s.cap :=
    le_mul_of_one_le_left g.cap (by exact_mod_cast f.dim)
  have c (j) : s.chunk D j ≤ s.cap :=
    (min_le_right ..).trans (min_le_right ..)
  rcases b with (_|j)|⟨k,b⟩
  · have pd : 0 ≤ D.D := by linarith only [f.depth]
    have pp : 0 ≤ D.unit := mul_nonneg f.small_.sigma.le D.pos.le
    refine ⟨le_min ?_ (le_min ((mul_nonneg pd pp).trans (g.gate_high f)) g.cap),
      (min_le_right ..).trans ((min_le_right ..).trans rate)⟩
    rw [Dialect.offset,Simplex.bias,← mul_assoc D.σ,mul_comm (D.σ * D.j),
      ← show D.unit = D.σ * D.j from rfl,← add_mul]
    apply mul_nonneg _ pp
    rw [show Simplex.read s.z none = 0 from rfl]
    have lo : ∑ _ : A, -D.D ≤ ∑ i, s.z i := Finset.sum_le_sum fun i _ => g.lo i
    rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul] at lo
    linarith only [pd,mul_le_mul_of_nonneg_left lo D.common.le,
      mul_le_mul_of_nonneg_right D.small pd]
  · exact ⟨g.chunk_high f j,(c j).trans rate⟩
  · have de := g.deep f k
    have sh : (s.tip D k).deep ≤ (s.tip D k).shallow :=
      min_le_min le_rfl (sub_le_sub_left (by linarith only [f.κ]) _)
    have ta := (s.tip_good f k).shallow_le
    have ap : (s.tip D k).apex ≤ D.d * s.cap := by
      change ∑ j ∈ k.keep, s.chunk D j ≤ _
      simpa only [Finset.sum_const,k.card_keep f.enough,nsmul_eq_mul] using
        (Finset.sum_le_sum (s := k.keep) fun j _ => c j)
    rcases b with _|(_|_)
    · exact ⟨de.trans (sh.trans ta),ap⟩
    · exact ⟨de.trans sh,ta.trans ap⟩
    · exact ⟨de,sh.trans (ta.trans ap)⟩

end Speech

lemma cashTotal {B : Type*} {f : B → ℝ} (a : ∀ i, Cash (f i)) (s : Finset B) :
    Cash (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Cash.zero
  | insert i _ e ih => rw [Finset.sum_insert e]; exact (a i).add ih

variable {R : Roster} {S : Shape R} {O : Layer S} (f : Fan S)
    {X : Space R.k} {G : GD X} {t : Parameter G}

lemma fan_rat (j) : Cash (f.speed j) :=
  (Cash.nat _).div (Cash.nat _)

namespace Dialect.Cashy
variable {D : Dialect J C S.Panel I}

lemma slope (h : D.Cashy) (v i) : Cash (D.slope f.speed v i) := by
  refine (h.j.mul (h.a.add ?_)).div (fan_rat f i)
  split
  · exact Cash.one
  · exact Cash.zero

lemma entry (h : D.Cashy) (v) : Cash (D.entry f v) :=
  cashTotal (fun j => (h.slope f v j).mul ((fan_rat f j).mul h.D)) _

end Dialect.Cashy

lemma sounding_green (δ : X ⟶ R.meadow S.Rung) (j : S.Panel)
    {c : t.Touch → ℝ} (g : Green c) :
    Green (fun x => sounding x.A (δ.app x.x) j (c x)) := by
  let p (i : Option (S.Seat j)) (x : t.Touch) :=
    i.elim (c x) (fun k => trill x.A 1 (c x) (cell (δ.app x.x) j k))
  refine Green.lowest (f := p) ?_
  rintro (_|k)
  · exact g
  · refine Green.rate g Cash.one zero_lt_one (fun x => cell (δ.app x) j k) ?_
    intro A B e x
    rw [δ.naturality]
    exact congrArg (fun m => m.hom (δ.app x (Shape.toRung ⟨j.1, j.2, k⟩))) (core.map_proj R.p e).symm

namespace Dialect

def display (D : Dialect J C S.Panel I) (f : Fan S) (u : ℝ)
    (a : Tables O (Option S.Panel) I)
    (A : ValEnv R.k) (δ : R.meadow S.Rung A.R) (x : O.space A.R) (cap : ℝ) :=
  D.say f u A δ cap (D.impute f u a A δ x)

variable {D : Dialect J C S.Panel I}
    [LinearOrder J] [LinearOrder C] [Fintype J] [Fintype C] [Nonempty C]

lemma bill_green (fit : D.Fit) (c : D.Cashy) {u} (hu : 0 < u) (r : Cash u)
    {a : Tables O (Option S.Panel) I} (ha : a.Cash)
    (δ : X ⟶ R.meadow S.Rung) (o : X ⟶ O.space)
    {cap : t.Touch → ℝ} (cp : Green cap) (b : D.Beam) :
    Green (fun x =>
      ((D.display f u a x.A (δ.app x.x) (o.app x.x) (cap x)).sounds D).bill b) := by
  have tone : Resonant (Green (t := t)) := ⟨Green.const, Green.add,
    fun cc p => Green.mul cc p, Green.clip⟩
  have cl (j) : Green (fun x : t.Touch => D.clip f u x.A (δ.app x.x) j) :=
    sounding_green δ j (tone.const
      (((show Cash 2 from ⟨2,by norm_num⟩).mul c.D).mul ((fan_rat f j).mul r)))
  refine Singer.bills tone fit c ⟨cp,?_,?_⟩ b
  · intro j
    exact tone.sub c.D ((cl j).div ((fan_rat f j).mul r) (mul_pos (fan_pos ..) hu).le)
  intro v i
  have reb : Green (fun x : t.Touch => D.rebate f u x.A (δ.app x.x) v) :=
    tone.sum fun j _ => (cl j).mul (c.slope f v j) (D.slope_pos _ _ _ (fan_pos ..)).le
  have raw : Green (fun x : t.Touch => D.fare f u a x.A (δ.app x.x) (o.app x.x) v i) := by
    let q := prod.lift o δ ≫ a.polynomial v i
    refine Green.rate ((tone.const ((c.T v i).mul r)).add reb)
      (ha.rat ..) (ha.pos ..) (fun x => core.proj R.p _ (q.app x)) ?_
    intro A B e x
    rw [q.naturality]
    exact congrArg (fun m => m.hom (q.app x)) (core.map_proj R.p e).symm
  exact (tone.sub (c.entry f v) (raw.div r hu.le)).congr fun x =>
    (D.fare_entry f a _ _ hu _ v i).symm

end Dialect
end OAI.NumberTheory.Langlands.LatticeModifications.Link
