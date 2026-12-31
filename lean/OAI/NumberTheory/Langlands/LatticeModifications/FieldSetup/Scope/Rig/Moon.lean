module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Twist
public import OAI.NumberTheory.Langlands.LatticeModifications.Native
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sat
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.BoxChordAPI.BoxChord
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Forecast
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Tail

/-!
# Moon test: joint potential to escape tests

A potential u on pairs with a relabeling parameter, tested on simultaneous arcs.
At depth D take its satellite minimum along rotated native balls, over both
satellite and relabeling. Radial chord control compares minima at all depths.
Transporting a near-minimizer along an arc from the test point for the
single-slot potential deliberately starts with a slightly *deeper* satellite.
By that radial control, this only costs proportional to the pole.
This certifies full arc tests for the minimum at bounded cost.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
namespace FieldSetup.Scope.Rig

open AlgebraicGeometry.Langlands
open Tags.String Gale MGL Quake Wall

variable {a : l.Rig} {z : S.Timbre p}
  {w : S.clock.Panel → ℝ}

def COn (p : Nat.Primes) : Prop :=
  ∀ X : Sheet p, ∀ x ∈ {x | Berk.Covered (K p) x}, x ∈ Berk.inner (K p) X.A

abbrev Moon (a : l.Rig) (z : S.Timbre p) :=
  AutoSpace S.n F → l.J → a.String z → a.String z → ℝ

def Loop (X : Sheet p) (k : ℕ) (b : ℝ) (x : X.Pt → a.String z) : Prop :=
  (∃ y, ∀ t, x t = y) ∨
  ∃ path : (a.scene z).Path X.A, path.Harbor b k ∧ ∀ t, path.strings t () = x t

namespace Moon

structure Good (u : a.Moon z) (k : ℕ) (R C M : ℝ) : Prop where
  radius : 0 < R
  range {d} (hd : d ∈ levels S k) (j) {x y : a.String z}
    (hx : x.Bounded k) (hy : y.Bounded k) :
    u d j x y ∈ Set.Icc 0 M
  shift d i x y j :
    u (l.view d (1,j,1)) (i*j) ((a.cue z).shift j⁻¹ x) ((a.cue z).shift j⁻¹ y) = u d i x y
  test {d} (hd : d ∈ levels S k) (j)
    (X : Sheet p) {b : ℝ} (hb : b ∈ Set.Icc 0 R)
    {x y : X.Pt → a.String z}
    (px : Loop X k b x) (py : Loop X k b y)
    (hx : ∀ t, (x t).Bounded k) (hy : ∀ t, (y t).Bounded k) :
    X.AW (C*b) (fun t => u d j (x t) (y t))

def prices (u : a.Moon z) (w : S.clock.Panel → ℝ) (t : ℝ)
    (d : AutoSpace S.n F) (x : a.String z) : Set ℝ :=
  {b | ∃ y, Seal w t x y ∧ ∃ i, u d i x y = b}

def low (u : a.Moon z) (w : S.clock.Panel → ℝ) (t : ℝ) : a.U z :=
  fun d x => sInf (u.prices w t d x)

variable {u : a.Moon z} {d : AutoSpace S.n F} {x y : a.String z} {t D R C M : ℝ} {k : ℕ}

lemma prices_nonempty : (u.prices w t d x).Nonempty :=
  ⟨_, x, Tags.String.Contact.refl x, 1, rfl⟩

lemma exists_lt_low {b : ℝ} (h : u.low w t d x < b) :
    ∃ y, Seal w t x y ∧ ∃ j, u d j x y < b := by
  obtain ⟨_,⟨y,s,j,rfl⟩,lt⟩ := exists_lt_of_csInf_lt prices_nonempty h
  exact ⟨y,s,j,lt⟩

lemma seal_shift {q : l.Quake} {s} {x y : q.String s} (j : l.J) :
    Seal w t (q.shift j x) (q.shift j y) ↔ Seal w t x y := by
  unfold Seal Tags.String.Contact
  rw [← link_iff, ← link_iff]
  exact l.field.linkBox_shift j

namespace Good

lemma price_shift (g : u.Good k R C M) (d) (x) (j : l.J) :
    u.prices w t (l.view d (1,j,1)) ((a.cue z).shift j⁻¹ x) = u.prices w t d x := by
  ext b
  constructor
  · rintro ⟨y,h,i,rfl⟩
    have eq : (a.cue z).shift j⁻¹ ((a.cue z).shift j y) = y := by
      rw [← shift_mul, inv_mul_cancel, shift_one]
    refine ⟨(a.cue z).shift j y, ?_, i*j⁻¹, ?_⟩
    · rwa [← seal_shift j⁻¹, eq]
    rw [← g.shift _ _ _ _ j, inv_mul_cancel_right, eq]
  · rintro ⟨y,h,i,rfl⟩
    exact ⟨_, (seal_shift _).mpr h, _, g.shift ..⟩

variable (g : u.Good k R C M) (fast : Profile.Fast p (a.arr.boxSpeed p w))
  (hd : d ∈ levels S k) (hx : x.Bounded k)

include fast hx in
lemma bounded (ht : 0 < t) (h : Seal w t x y) : y.Bounded k :=
  (Tags.String.Box.bounded_iff h (fast.scale ht).toNative).mp hx

include g fast hd hx

lemma floor (ht : 0 < t) : 0 ∈ lowerBounds (u.prices w t d x) := by
  rintro _ ⟨y,s,i,rfl⟩
  exact (g.range hd i hx (bounded fast hx ht s)).1

lemma nonneg (ht : 0 < t) : 0 ≤ u.low w t d x :=
  le_csInf prices_nonempty fun _ h => g.floor fast hd hx ht h

lemma low_le (ht : 0 < t) (s : Seal w t x y) (j) :
    u.low w t d x ≤ u d j x y :=
  csInf_le ⟨_, g.floor fast hd hx ht⟩ ⟨y,s,j,rfl⟩

lemma ceiling (ht : 0 < t) : u.low w t d x ≤ M :=
  (g.low_le fast hd hx ht (Tags.String.Contact.refl _) 1).trans (g.range hd 1 hx hx).2

omit g fast hd hx in
private abbrev roof (a : l.Rig) (w : S.clock.Panel → ℝ) (t : ℝ) :
    (a.shape.one a.side a.neutral).Depths :=
  fun _ j => a.arr.boxSpeed p w j * t

private lemma flat (ht : 0 < t) (j) :
    (a.scene z).FlatWS (fun y => u d j x (y ()))
      ((a.scene z).box (fun _ => x) (roof a w t)) := by
  intro A _ _ _ _ _ _ curve path ok
  let X := Sheet.of (p := p) A
  obtain ⟨v,ws,abs⟩ := g.test hd j X ⟨le_rfl,g.radius.le⟩
    (x := fun _ => x) (y := fun z => path.strings z ())
    (.inl ⟨x,fun _ => rfl⟩)
    (.inr ⟨path.path, path.harbor.mono le_rfl (Nat.zero_le _), fun _ => rfl⟩)
    (fun _ => hx) (fun z => bounded fast hx ht (ok z ()))
  have eq : (fun z => u d j x (path.strings z ())) = v :=
    funext fun z => by simpa [sub_eq_zero] using abs z
  rw [← eq] at ws
  exact ws curve

open Filter _root_.Topology

omit g fast hd hx in
private lemma chord_mul {c w : ℝ} (hc : 0 < c) (pos : 0 < t-c*D) (hw : 0 ≤ w) :
    (1-c)*(w*(t-c*D)) + c*(w*D) ≤ w*t := by
  linarith [mul_nonneg hw (mul_pos hc pos).le]

lemma radial (box : Scene.BoxChordAPI) (ht : 0 < t) (le : t ≤ D) :
    t * u.low w D d x ≤ D * u.low w t d x := by
  have hD := ht.trans_le le
  suffices t / D * u.low w D d x ≤ u.low w t d x by
    rwa [div_mul_eq_mul_div, div_le_iff₀' hD] at this
  have tend : Tendsto (fun c => c) (𝓝[<] (t/D)) (𝓝 (t/D)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  apply le_of_tendsto (tend.mul_const _)
  filter_upwards [Ioo_mem_nhdsLT (div_pos ht hD)] with c hc
  have hc' := (lt_div_iff₀ hD).mp hc.2
  have lt := hc.2.trans_le ((div_le_one hD).mpr le)
  let s := t - c*D
  have pos : 0 < s := sub_pos.mpr hc'
  have le' : s ≤ D := (sub_le_self _ (mul_nonneg hc.1.le hD.le)).trans le
  apply le_csInf prices_nonempty
  rintro _ ⟨y,sealed,j,rfl⟩
  rw [← zero_add (c * _), ← mul_zero (1-c)]
  exact box.full (C := a.scene z) (x := fun _ => x)
    (u := fun y => u d j x (y ())) (t := c) (a := roof a w s) (b := roof a w D)
    (fun _ => (fast.scale pos).toNative)
    (fun _ => (fast.scale hD).toNative)
    (fun _ i => mul_le_mul_of_nonneg_left le' (fast.pos i).le)
    (g.flat fast hd hx pos j)
    (fun _ h => (g.range hd j hx (bounded fast hx pos (h ()))).1)
    (fun _ h => g.low_le fast hd hx hD (h ()) j)
    ⟨hc.1.le, lt.le⟩ (fun _ => y) (by
      intro _
      refine Tags.String.Box.mono sealed Tags.depth_antitone (fun i => ?_)
      exact chord_mul hc.1 pos (fast.pos i).le)

private lemma deepen (box : Scene.BoxChordAPI) (hD : 0 < D) {A r : ℝ}
    (top : M ≤ D * A) (hr : 0 ≤ r) :
    u.low w (D+r) d x ≤ u.low w D d x + r * A := by
  apply le_of_mul_le_mul_left _ hD
  have := g.radial fast hd hx box hD (le_add_of_nonneg_right (a := D) hr)
  have q := mul_le_mul_of_nonneg_left ((g.ceiling fast hd hx hD).trans top) hr
  linarith

omit hd hx

lemma tested (inner : COn p) (box : Scene.BoxChordAPI)
    {c} (bounds : SatBounds (a.shape.one a.side a.neutral) c)
    {m} (hm : 0 < m) (lower : ∀ i, m ≤ a.arr.boxSpeed p w i)
    (hD : 0 < D) {A : ℝ} (ha : 0 ≤ A) (top : M ≤ D * A) :
    Tested (u.low w D) k (C + (c/m)*A) := by
  refine ⟨R, g.radius, ?_, ?_, ?_⟩
  · intro d hd
    exact ⟨0,fun _ hx => g.nonneg fast hd hx hD⟩
  · intro d x j
    simp only [low, g.price_shift]
  · intro d hd X path b hr hp _ hx t _ curve ε he
    let r := c/m*b
    have hr0 : 0 ≤ r := mul_nonneg (div_pos bounds.pos hm).le hp.nonneg
    obtain ⟨y,near,j,cheap⟩ := exists_lt_low
      ((g.deepen fast hd (hx t) box hD top hr0).trans_lt
        (lt_add_of_pos_right _ he))
    have near' : (a.scene z).Near (roof a w D + Shape.Depths.const (c*b))
        (path.strings t) (fun _ => y) := by
      rintro ⟨⟩
      refine Tags.String.Box.mono near Tags.depth_antitone (fun i => ?_)
      change _ * D + c*b ≤ a.arr.boxSpeed p w i * (D+r)
      rw [mul_add]
      have eq : m*r = c*b := by dsimp [r]; field_simp
      exact add_le_add le_rfl
        (eq.symm.trans_le (mul_le_mul_of_nonneg_right (lower _) hr0))
    obtain ⟨path', hp', thru, mark, -⟩ :=
      bounds.perturb hp (fun _ => (fast.scale hD).toNative) near'
    obtain ⟨v,ws,abs⟩ := g.test hd j X ⟨hp.nonneg,hr⟩
      (.inr ⟨path,hp,fun _ => rfl⟩)
      (.inr ⟨path',hp',fun _ => rfl⟩)
      hx (fun s => bounded fast (hx s) hD (thru s ()))
    refine ⟨v,fun _ h => ws curve _ (inner X _ h),?_,?_⟩
    · intro s
      have := g.low_le fast hd (hx s) hD (thru s ()) j
      have nn := mul_nonneg hr0 ha
      unfold r at nn
      linarith [(abs_le.mp (abs s)).2]
    · have := (abs_le.mp (abs t)).1
      simp only [mark] at this
      unfold r at cheap
      linarith

end Good
end Moon
end FieldSetup.Scope.Rig
end OAI.NumberTheory.Langlands.LatticeModifications
