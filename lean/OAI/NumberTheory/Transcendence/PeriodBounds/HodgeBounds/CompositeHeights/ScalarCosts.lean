module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Palette
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Press
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.LineVariation
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Hold

/-!
# Scalar prices for arc points and Taylor expansions

Via Loom's pitch voice, then Thread uptake of the arc.
API: `pigments`, `all_reeds`.

For each stage choose admissible slopes z and s ≥ z.
The vertical slope z can be chosen before picking extra vertices.
At all endpoints:

* price of line itself, mesh-wide, offset s (no extra term for
  complexity of the level).
* prices of Taylor coefficients: at order k, offset k * s plus
  some level/element-dependent (but k-independent) term.
* markets include archimedean ℓ¹ estimates.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights

open VolumeComparison Puiseux MarkedSystems PuiseuxBounds HahnSeries

open Arith Real
open scoped PowerSeries

@[expose] public noncomputable section

/-- Two slopes in use. -/
structure Ink where
  s : Airy qbar
  z : Airy qbar
  zs (v) : z v ≤ s v
  lamp (v) : infinity v.base ≤ s v

def Ink.h (w : Ink) (v) := fuse (w.s v) (w.z v)

lemma Ink.nn (w : Ink) (v) : 0 ≤ w.h v := by
  rintro (_|_)
  · exact w.z.nonneg v
  · exact w.s.nonneg v

variable {A : Type} [CommRing A] {G : Type} [Group G] {m : Option (Sheet A)}
  {C : PuncturedLineData A} {c : A} {b : A →+* qbar} {F : Torsor C.B G} {u : Polynomial qbar} {e : ℕ+}

def Spot (w : Ink) (r : Reed m C c b F u e) : Prop :=
  ∀ v : Emb qbar,
    Bill (mesh e) v.base v.cHom (w.h v) 0 (w.s v) (r.π (Jet.coord C F))

def Runs (w : Ink) (r : Reed m C c b F u e) : Prop :=
  ∃ t, Jet.IsSlide C F r.π 1 t ∧
    ∀ y, ∃ (p : ℕ) (o : Airy qbar), ∀ (v : Emb qbar) k,
      Bill (mesh e) v.base v.cHom (w.h v) (pin e (k + p)) (o v + w.s v * k)
        (PowerSeries.coeff k (t y))

lemma Runs.reed {w : Ink} {r : Reed m C c b F u e} (h : Runs w r) (y : F) :
    ∃ (p : ℕ) (o : Airy qbar), ∀ v : Emb qbar,
      Bill (mesh e) v.base v.cHom (w.h v) (pin e p) (o v) (r.π y) := by
  obtain ⟨_, ht, h⟩ := h
  obtain ⟨p, o, h⟩ := h y
  exact ⟨p, o, fun v => by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply, ht.center] using h v 0⟩

variable {I : Type} [Finite I] {B : I → Build A} {V : I → Finset A} {i : I} {x : Option A}

def Lit (w : Ink) (a : Rig B) (m : Option (Sheet A)) (V : I → Finset A) : Prop :=
  ∀ (j : a.J) {x}, inside V (a.i j) x → ∀ r : a.Tip m j x, Spot w r ∧ Runs w r

end

noncomputable section

variable {A : Type} [CommRing A] {G : Type} [Group G] {m : Option (Sheet A)}
  {C : PuncturedLineData A} {c : A} {b : A →+* qbar} {F : Torsor C.B G} {u : Polynomial qbar} {e : ℕ+}

variable {I : Type} [Finite I] {B : I → Build A} {V : I → Finset A} {i : I} {x : Option A}

/-- Recipe: bound bulk costs from pointwise bounds with unit
archimedean loss in slopes. -/
private lemma from_coeff (f : Puiseux Bool qbar) (v : Emb qbar) (p : ℕ)
    {a d b : ℝ} (ha : 0 ≤ a) (hd : a + infinity v.base ≤ d)
    (pole : ∀ i ∈ f.support, 0 ≤ i + pin e p)
    (cost : ∀ i ∈ f.support, v.abv (f.coeff i) ≤ exp (b + a * weight e i)) :
    Bill (mesh e) v.base v.cHom (fun _ => d) (pin e p) (b + v.arch (geo (mesh e) 1)) f := by
  have hp : Pole (pin e p) (box f) :=
    fun i hi => pole i (fun hf => hi (Matrix.ext fun _ _ => hf))
  have guard : Guard (mesh e) (pin e p) v.base v.cHom b (fun _ => a) (box f) := by
    intro i
    rw [unit_op]
    change ‖v.cHom (f.coeff i)‖ ≤ _
    by_cases hi : f.coeff i = 0
    · simpa [hi] using (exp_pos _).le
    rw [Emb.norm_cHom, depth_add_right, depth_pin]
    refine (cost i hi).trans (exp_le_exp.mpr ?_)
    rw [weight, depth_mesh]
    linarith only [mul_nonneg ha (Nat.cast_nonneg p)]
  have ad := (le_add_of_nonneg_right (infinity_nonneg _)).trans hd
  by_cases hv : v.base = none
  · rw [show v.arch (geo (mesh e) 1) = geo (mesh e) 1 by simp [Emb.arch, hv]]
    rw [hv, infinity_none] at hd
    exact ⟨hp, (guard.bulk hp (d := 1) (fun _ => zero_lt_one)).mono hp le_rfl le_rfl
      (fun _ => hd) (fun _ => ha.trans ad)⟩
  · rw [show v.arch (geo (mesh e) 1) = 0 by simp [Emb.arch, hv], add_zero]
    exact ⟨hp, (guard.bulk_nonarch hv).mono hp le_rfl le_rfl (fun _ => ad)
      (fun _ => ha.trans ad)⟩

private lemma mesh_change {v : Option Nat.Primes} {σ : qbar →+* completedAt v}
    {s b : ℝ} {f : Puiseux Bool qbar}
    (h : Bill (mesh 1) v σ (fun _ => s) 0 b f) (flat : ∀ n ∈ f.support, n false = 0)
    (z : ℝ) :
    Bill (mesh e) v σ (fuse s z) 0 b f := by
  have eq : fiberCost (mesh e) 0 v σ (fuse s z) (box f) =
      fiberCost (mesh 1) 0 v σ (fun _ => s) (box f) := by
    ext i
    rw [fiberCost_box, fiberCost_box]
    by_cases hi : f.coeff i = 0
    · simp [hi]
    simp [depth_mesh, flat i hi]
  exact ⟨h.quote.pole, by rw [eq]; exact h.quote.bulk.single, by rw [eq]; exact h.quote.bulk.range⟩

private def Covers (w : Ink) (x : Option A) (t : Emb qbar → ℝ) : Prop :=
  ∀ v, t v ≤ w.s v ∧ (x = none → t v ≤ w.z v)

omit [CommRing A] in
private lemma Covers.mono {w : Ink} {t u : Emb qbar → ℝ}
    (h : Covers w x u) (le : t ≤ u) : Covers w x t :=
  fun v => ⟨(le v).trans (h v).1, fun hx => (le v).trans ((h v).2 hx)⟩

variable [Algebra ℚ A] [Algebra.Smooth ℚ A]

private lemma motion_tint (L : Principle) (m : Option (Sheet A))
    (B : I → Build A) (hx : inside V i x) :
    ∃ d : Dye B, Palette m V d ∧ ∀ a v (w : Ink), d a v ≤ w.s v →
      Bill (mesh a.e) v.base v.cHom (w.h v) 0 (d a v)
        (gx m a.b ((B i).atPt x)) := by
  let c := (B i).atPt x
  let law := L.motion m
  obtain ⟨n, t, h⟩ := law.height c
  let d (a : Rig B) v := n * desk m t a.b v
  have pd : Palette m V d := (palette_desk t).scale n
  obtain ⟨k, hk⟩ := exists_nat_ge (geo (mesh 1) 1)
  refine ⟨_, ((pd.add ((palette_at (B := B) hx))).add (palette_heat.scale k)).add palette_heat,
    fun a v w hv => ?_⟩
  have hd := pd.nonneg a v
  have hf := fee_nonneg v (a.b ((B i).atPt x))
  have he : v.arch 1 = infinity v.base := by cases hh : v.base <;> simp [Emb.arch, infinity, hh]
  have ha := v.arch_nonneg (zero_le_one' ℝ)
  have hk0 := mul_nonneg (Nat.cast_nonneg k) ha
  by_cases hexc : (m.isNone && v.base.isNone) = true
  · rw [law.still (by simp at hexc; exact hexc.1)]
    apply bill_C
    rw [Emb.norm_cHom]
    exact (fee_ok ..).trans (exp_le_exp.mpr (by linarith only [hd, ha, hk0]))
  have hk' : v.arch (geo (mesh 1) 1) ≤ k * v.arch 1 := by
    unfold Emb.arch; cases v.base <;> simp [hk]
  have sup := (law.spec a.b).support c
  have g : Bill (mesh 1) v.base v.cHom (fun _ => w.s v) 0
      (d a v + v.arch (geo (mesh 1) 1)) (gx m a.b c) := by
    rw [← pin_zero 1]
    apply from_coeff _ _ _ hd (by linarith only [hf, hv, hk0, he])
    · intro i hi
      rw [pin_zero, add_zero]
      rintro (_|_)
      · exact (sup i hi).2.symm.le
      · exact (sup i hi).1
    · intro i hi
      refine (h _ _ i).trans (exp_le_exp.mpr ?_)
      unfold d
      rw [desk, ite_eq_right hexc]
      simp [weight, (sup i hi).2, mul_add]
  exact (mesh_change g (fun i hi => (sup i hi).2) _).mono_b (by linarith only [hk', hf, ha])

omit [Algebra ℚ A] [Algebra.Smooth ℚ A] in
private lemma arc_paid (a : Rig B) (v) {d : ℝ} (hd : arcSlope a.u v ≤ d)
    (h : (a.u i).coeff 0 = 0) (k) :
    ‖v.cHom ((atArc (a.u i) x).coeff k)‖ ≤ exp (d * k) := by
  cases x
  · by_cases hk : k = 0
    · simp [atArc, hk, h]
    rw [Emb.norm_cHom, mul_comm d]
    exact (abv_coeff_le _ v i k hk).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)))
  · simp [atArc, (exp_pos _).le]

private lemma spot_palette (L : Principle) (m : Option (Sheet A))
    (B : I → Build A) (hx : inside V i x) :
    ∃ d : Dye B, Palette m V d ∧ ∀ (a : Rig B), (a.u i).coeff 0 = 0 →
      ∀ w, Covers w x (d a) →
      ∀ (v : Emb qbar), Bill (mesh a.e) v.base v.cHom (w.h v) 0 (w.s v)
        (gx m a.b ((B i).atPt x) + curve a.e (atArc (a.u i) x)) := by
  obtain ⟨d, p, h⟩ := motion_tint L m B hx
  let y (a : Rig B) v := d a v + wild v.base a.e.val + arcSlope a.u v
  have k : Palette m V y := (p.add palette_wild).add palette_arc
  refine ⟨_, k.scale 20, fun a h0 w cover v => ?_⟩
  obtain ⟨s, z⟩ := cover v
  norm_num at s z
  have yn := k.nonneg a v
  have inf := infinity_le_wild v.base a.e.val
  have dn := p.nonneg a v
  have an := arcSlope_nonneg a.u v
  have wn := wild_nonneg v.base a.e.val
  have yi : infinity v.base ≤ y a v := by unfold y; linarith
  have ya : arcSlope a.u v ≤ y a v := le_add_of_nonneg_left (add_nonneg dn wn)
  have yd : d a v ≤ y a v := by unfold y; linarith
  have ys : y a v ≤ w.s v := by linarith only [yn, s]
  refine ((h _ _ w (yd.trans ys)).mono_b yd).add (c := y a v) ?_ ?_ ?_
  · by_cases hx : x = none
    · have g := bill_curve (u := atArc (a.u i) x) (σ := v.cHom) (b := 0) a.e yi
        (fun n => by rw [zero_add]; exact arc_paid a v ya h0 n)
      rw [zero_add] at g
      refine g.mono ?_ (w.nn _) le_rfl le_rfl
      rintro (_|_)
      · exact z hx
      · exact s
    · rw [show atArc (a.u i) x = 0 from by cases x; contradiction; rfl, map_zero]
      exact bill_zero
  · intro arch
    rw [arch, infinity_none] at yi
    rw [← two_mul]
    calc
      _ ≤ exp 1 * exp (y a v) :=
        mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1]) (exp_pos _).le
      _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith only [s, yi])
  · intro _; rw [max_self]; exact ys

private lemma run_all {w : Ink} {r : Reed m C c b F u e}
    (h : Runs w r) (q : Reed m C c b F u e) : Runs w q := by
  obtain ⟨g, rfl⟩ := (r.unique_push q).exists
  obtain ⟨t, k, z⟩ := h
  refine ⟨F.push g t, ⟨fun _ => k.center _, fun y => ?_, ?_⟩, fun _ => z _⟩
  · simpa [Reed.push, Jet.origin] using k.base y
  · simpa [Reed.push, Jet.coord] using k.w

omit [Algebra ℚ A] [Algebra.Smooth ℚ A] in
private lemma raw_reed {d : ℕ+} {χ : F →+* Puiseux Bool qbar} (hf : IsVoice m C c b F d χ)
    (reg : ∀ y, Regular (c ∈ C.holes) (χ y)) (P : Thread d e (c ∈ C.holes) u) :
    ∃ (r : Reed m C c b F u e) (t : F →+* PowerSeries (Puiseux Bool qbar)),
      Jet.IsSlide C F r.π 1 t ∧ ∀ y, t y = P.stroke (χ y) := by
  let t : F →+* PowerSeries (Puiseux Bool qbar) := {
    toFun := fun y => P.stroke (χ y)
    map_one' := by rw [map_one, P.stroke_one]
    map_zero' := by rw [map_zero, P.stroke_zero]
    map_add' _ _ := by rw [map_add, P.stroke_add]
    map_mul' _ _ := by rw [map_mul, P.stroke_mul (reg _) (reg _)]
  }
  have fixed (x) : P.stroke (gx m b x) = PowerSeries.C (gx m b x) :=
    P.stroke_stationary (gx_start x).2
  have bt (x) : t (algebraMap C.B F (algebraMap A C.B x)) = PowerSeries.C (gx m b x) := by
    change P.stroke _ = _
    rw [hf.base, fixed]
  have wt : t (algebraMap C.B F C.w) =
      PowerSeries.C (gx m b c + curve e u) + PowerSeries.X := by
    change P.stroke _ = _
    rw [hf.line, P.stroke_add, fixed, map_add, add_assoc]
    exact congrArg _ P.stroke_w
  let r : Reed m C c b F u e := {
    «π» := PowerSeries.constantCoeff.comp t
    base := by simp [bt]
    line := by rw [RingHom.comp_apply, wt]; simp
  }
  refine ⟨r, t, ⟨fun _ => rfl, fun x => ?_, ?_⟩, fun _ => rfl⟩
  · rw [Jet.origin, RingHom.comp_apply, bt, r.base]
  · rw [Jet.coord, wt, r.line, map_one, one_mul]

private lemma voice_bill {d : ℕ+} (f : Puiseux Bool qbar) (t : Emb qbar → ℝ)
    (nn : ∀ v, 0 ≤ t v) (B : Airy qbar)
    (sup : ∀ i ∈ f.support, 0 ≤ i true)
    (bound : ∀ (v : Emb qbar) i, v.abv (f.coeff i) ≤ exp (B v + t v * weight d i))
    (a : Emb qbar → ℝ) (ok : ∀ (v : Emb qbar), t v + infinity v.base ≤ a v) :
    ∃ (p : ℕ) (o : Airy qbar), ∀ v : Emb qbar,
      Bill (mesh d) v.base v.cHom (fun _ => a v) (pin d p) (o v) f := by
  obtain ⟨n, hn⟩ := Puiseux.bddBelow f
  refine ⟨(n false).natAbs, B + Airy.arch (geo (mesh d) 1)
    (geo_nonneg _ (fun _ => zero_lt_one)), fun v => ?_⟩
  refine from_coeff f v _ (nn v) (ok v) ?_ (fun i _ => bound v i)
  intro i hi
  rintro (_|_)
  · rw [Pi.add_apply, pin_z]
    have bot : n false ≤ i false := hn hi false
    have : ((n false).natAbs : ℤ) ≤ d.val * (n false).natAbs :=
      le_mul_of_one_le_left (by positivity) (by exact_mod_cast d.pos)
    change (0 : ℤ) ≤ _
    omega
  · rw [Pi.add_apply, pin_s, add_zero]
    exact sup i hi

private lemma run_paint (L : Principle) [Finite G] (fit : FitArc C c b u)
    (he : Nat.card G ∣ e.val)
    (w : Ink) (a : Airy qbar)
    (wild_ok : ∀ (v : Emb qbar), wild v.base e.val ≤ a v)
    (arc_ok : ∀ (v : Emb qbar) n, ‖v.cHom (u.coeff n)‖ ≤ exp (a v * n))
    (paid : ∀ d : ℕ+, Pitch C c G d → ∀ χ, IsVoice m C c b F d χ →
      ∀ y, ∃ (t : Emb qbar → ℝ) (B : Airy qbar),
        (∀ (v : Emb qbar), 0 ≤ t v ∧ t v + infinity v.base ≤ a v) ∧
        ∀ (v : Emb qbar) i, v.abv ((χ y).coeff i) ≤ exp (B v + t v * weight d i))
    (cov : ∀ v, 25 * a v ≤ w.s v ∧ (25 * a v ≤ w.z v ∨ u = 0)) :
    Nonempty (Reed m C c b F u e) ∧ ∀ r : Reed m C c b F u e, Runs w r := by
  classical
  let d := if c ∈ C.holes then e else 1
  have pitch : Pitch C c G d := fun h => by simpa [d, h]
  let law := L.voice m fit.clear F pitch
  obtain ⟨χ, hf⟩ := law.exists_voice
  have reg (y) : Regular (c ∈ C.holes) (χ y) :=
    fun h i hi => (law.support hf y i hi).2.2 h
  obtain ⟨P⟩ := thread_exists (r := d) e (fun h => ite_eq_right h) (fun h => ite_eq_left h) fit.zero fit.first
  obtain ⟨r, t, k, eq⟩ := raw_reed hf reg P
  refine ⟨⟨r⟩, run_all (r := r) ⟨t, k, fun y => ?_⟩⟩
  obtain ⟨rate, B, ok, bound⟩ := paid d pitch χ hf y
  obtain ⟨p, o, h⟩ := voice_bill _ rate (fun v => (ok v).1) B
    (fun i hi => (law.support hf y i hi).1) bound a (fun v => (ok v).2)
  have dvd : d.val ∣ e.val := by unfold d; split <;> simp
  refine ⟨p, o + a.scale (25 * p) (by positivity), fun v j => ?_⟩
  rw [eq]
  have le : 20 * a v ≤ 25 * a v := by linarith only [a.nonneg v]
  refine (P.rate (reg _) (h v) ((wild_dvd e.ne_zero dvd _).trans (wild_ok v)) (wild_ok v)
    (arc_ok v) j (le.trans (cov v).1) (w.z.nonneg v)
    ((cov v).2.imp_left (le.trans ·))).mono_b ?_
  change _ ≤ (o v + (25 * p) * a v) + _
  exact add_le_add (le_of_eq (by ring)) (by gcongr; exact (cov v).1)

/-- Runs at a single endpoint. -/
private def Well (a : Rig B) (m : Option (Sheet A)) (i : I) (x : Option A) (w : Ink) : Prop :=
  FitArc (B i).C ((B i).atPt x) a.b (atArc (a.u i) x) → (a.u i).coeff 0 = 0 →
  ∀ {G : Type} [Group G] [Finite G] (F : Torsor (B i).C.B G),
    Reduces (B i).p F (B i).lowF → Nat.card G ∣ a.e.val →
    let R := Reed m (B i).C ((B i).atPt x) a.b F (atArc (a.u i) x) a.e
    Nonempty R ∧ ∀ r : R, Runs w r

private lemma run_palette (L : Principle) (m : Option (Sheet A))
    (B : I → Build A) (hx : inside V i x) :
    ∃ d : Dye B, Palette m V d ∧ ∀ a w, Covers w x (d a) → Well a m i x w := by
  let c := (B i).atPt x
  obtain ⟨δ, dpos, dsm, db, dle⟩ := fine_exists
  obtain ⟨n, t, H⟩ := L.height m c (B i).p.property (B i).lowF
  let f (a : Rig B) v := desk m t a.b v + chord (B i).C c a.b v + wild v.base a.e.val
  have pf : Palette m V f :=
    ((palette_desk t).add (palette_chord hx)).add palette_wild
  let d (a : Rig B) v :=
    (n * f a v + δ v.base + wild v.base a.e.val) + arcSlope a.u v
  have pd : Palette m V d :=
    (((pf.scale n).add (palette_unit _ db (fun _ => dle _))).add palette_wild).add palette_arc
  refine ⟨_, pd.scale 25, ?_⟩
  intro a w cov fit h0 G _ _ F red div
  let pay : Airy qbar := ⟨d a, pd.nonneg a, pd.light a⟩
  have pos (v) : 0 ≤ n * f a v + δ v.base :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg n) (pf.nonneg a v)) (dpos _).le
  refine run_paint L fit div w pay (fun v => le_add_of_le_of_nonneg
    (le_add_of_nonneg_left (pos v)) (arcSlope_nonneg ..))
    (fun v => arc_paid a v
      (le_add_of_nonneg_left (add_nonneg (pos v) (wild_nonneg ..))) h0)
    ?_ (fun v => ?_)
  · intro e pitch χ isv y
    obtain ⟨B', nn, light, hd⟩ := H a.b fit.clear F red e pitch isv y δ dpos dsm
    refine ⟨_, ⟨B', nn, light⟩, fun v => ?_, hd⟩
    have dn := (palette_desk (m := m) (V := V) t).nonneg a v
    have cn := (palette_chord (m := m) hx).nonneg a v
    refine ⟨add_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (add_nonneg dn cn) (fee_nonneg ..))) (dpos _).le,
      le_add_of_le_of_nonneg (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)) le_rfl)
        (infinity_le_wild ..)) (arcSlope_nonneg ..)⟩
    exact add_le_add le_rfl ((fee_nat v _).trans (wild_dvd a.e.ne_zero div v.base))
  · obtain ⟨s, z⟩ := cov v
    norm_num at s z
    refine ⟨s, ?_⟩
    cases x
    · exact Or.inl (z rfl)
    · exact Or.inr rfl

private lemma band (L : Principle) (m : Option (Sheet A))
    (B : I → Build A) (V : I → Finset A) :
    ∃ d : Dye B, Palette m V d ∧
      ∀ (a : Rig B), a.Good V →
        ∀ w j x, inside V (a.i j) x → Covers w x (d a) →
          ∀ r : a.Tip m j x, Spot w r ∧ Runs w r := by
  classical
  let P := {p : I × Option A // inside V p.1 p.2}
  have : Finite P := by
    apply Finite.of_surjective
      (fun p : (i : I) × Option ↥(V i) =>
        (⟨(p.1, p.2.map Subtype.val), by
          rcases p with ⟨i, _|x⟩
          · trivial
          · exact x.property⟩ : P))
    rintro ⟨⟨i, _|x⟩, h⟩
    · exact ⟨⟨i, none⟩, rfl⟩
    · exact ⟨⟨i, some ⟨x, h⟩⟩, rfl⟩
  let := Fintype.ofFinite P
  choose s ps hs using fun p : P => spot_palette L m B p.property
  choose r pr hr using fun p : P => run_palette L m B p.property
  let d (p) (a) (v) := s p a v + r p a v
  have pd p : Palette m V (d p) := (ps p).add (pr p)
  refine ⟨_, Palette.sum (s := Finset.univ) (fun p _ => pd p), fun a good w j x hx cov t => ?_⟩
  let p : P := ⟨(a.i j, x), hx⟩
  have c := cov.mono (t := d p a) fun v =>
    Finset.single_le_sum (f := fun p => d p a v)
      (fun p _ => (pd p).nonneg a v) (Finset.mem_univ p)
  have h := (good.fit.center (a.i j)).zero
  constructor
  · intro v
    rw [Jet.coord, t.line]
    exact hs p a h w (c.mono (fun v => le_add_of_nonneg_right ((pr p).nonneg a v))) v
  · exact (hr p a w (c.mono (fun v => le_add_of_nonneg_left ((ps p).nonneg a v)))
      (good.fit.arc hx) h (a.W j).F (good.reduces j) (good.dvd j)).2 t

/-- First choose the vertical slope. Then for any vertex set
choose both slopes, keeping that vertical slope. -/
public lemma pigments (L : Principle) (m : Option (Sheet A)) (B : I → Build A) :
    ∃ z : Dye B, Palette m (fun _ => ∅) z ∧
      ∀ V, ∃ w : Rig B → Ink, Palette m V (fun a => (w a).s) ∧
        ∀ a, (w a).z.val = z a ∧ (a.Good V → Lit (w a) a m V) := by
  obtain ⟨z, pz, hz⟩ := band L m B (fun _ => ∅)
  refine ⟨z, pz, fun V => ?_⟩
  obtain ⟨d, pd, hd⟩ := band L m B V
  let f (a : Rig B) v := (z a v + d a v) + wild v.base a.e.val
  have pf : Palette m V f :=
    ((pz.expand (fun _ => Finset.empty_subset _)).add pd).add palette_wild
  let w (a : Rig B) : Ink := {
    s := ⟨_, pf.nonneg a, pf.light a⟩
    z := ⟨_, pz.nonneg a, pz.light a⟩
    zs v := le_add_of_le_of_nonneg (le_add_of_nonneg_right (pd.nonneg a v)) (wild_nonneg ..)
    lamp v := le_add_of_nonneg_of_le
      (add_nonneg (pz.nonneg a v) (pd.nonneg a v)) (infinity_le_wild ..)
  }
  refine ⟨w, pf, fun a => ⟨rfl, ?_⟩⟩
  intro good j x hx
  cases x
  · refine hz a ?_ (w a) j none trivial (fun v => ⟨(w a).zs v, fun _ => le_rfl⟩)
    exact ⟨⟨good.fit.center, by simp⟩, good.reduces, good.dvd⟩
  · exact hd a good _ j _ hx (fun v => ⟨le_add_of_le_of_nonneg
      (le_add_of_nonneg_left (pz.nonneg a v)) (wild_nonneg ..),
      fun h => by cases h⟩)

public lemma all_reeds (L : Principle) [Finite G] (m : Option (Sheet A))
    (h : FitArc C c b u) (F : Torsor C.B G) (he : Nat.card G ∣ e.val) :
    Nonempty (Reed m C c b F u e) ∧ ∀ r : Reed m C c b F u e, r.Upper := by
  let B (_ : Unit) : Build A := {
    C := C
    c := c
    p := ⟨2, Nat.prime_two⟩
    lowG := G
    lowF := F
  }
  let a : Rig B := {
    b := b
    u := fun _ => u
    e := e
    J := Empty
    i := Empty.elim
    W j := j.elim
  }
  obtain ⟨d, p, hwell⟩ := run_palette L m B (show inside (fun _ => ∅) () none from trivial)
  have k := p.add palette_wild
  let s : Airy qbar := ⟨_, k.nonneg a, k.light a⟩
  let w : Ink := ⟨s, s, fun _ => le_rfl, fun v =>
    le_add_of_nonneg_of_le (p.nonneg a v) (infinity_le_wild ..)⟩
  have hw v : d a v ≤ s v := le_add_of_nonneg_right (wild_nonneg ..)
  have red : Reduces 2 F F := by
    refine ⟨MonoidHom.id G, Function.surjective_id, ?_, ⟨⟨AlgHom.id _ _, fun _ _ => rfl⟩⟩⟩
    intro g
    exact ⟨0, by rw [pow_zero, pow_one]; exact Subtype.ext g.2⟩
  obtain ⟨ne, runs⟩ := hwell a w (fun v => ⟨hw v, fun _ => hw v⟩) h h.zero F red he
  refine ⟨ne, fun r y i hi => ?_⟩
  obtain ⟨_, _, paid⟩ := (runs r).reed y
  let v := Emb.ofCompleted none (algebraMap qbar ℂ)
  have k := (paid v).support i hi true
  rw [Pi.add_apply, pin_s, add_zero] at k
  exact k

end

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights
