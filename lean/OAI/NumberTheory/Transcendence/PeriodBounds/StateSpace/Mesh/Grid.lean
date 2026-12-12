/- Includes code from StateSpace.Step.Motion.Window (product, itself adapting
the original iprod here). Project credits apply. -/

module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Chamber
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Decay
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Ops
import Mathlib.LinearAlgebra.Matrix.Vec
import all OAI.NumberTheory.Transcendence.Exponential.Transport.GridApprox

-- Reuse the private grid counting theorem (and cube sites).

/-!
# Implementation calculus

Convert between convenient probability/error budget formulations and
`Tracks` / `Implements`. For the cost of the edge of the chambers, use
the previous volume estimate and the counting lemma from `GridApprox`.
Prove composition and inversion, quantitatively.

We also package some elementary probability tools in terms of a “mostly”
quantifier with respect to the uniform law; leveraging `Law`. Likewise
loss accounting by converting to exponential bonds.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter Set Metric Matrix OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open scoped Classical

section
variable [Digit] {X Y : Type} [Alphabet X] [Alphabet Y]
open scoped Alphabet

def MostlyGrid (ε : ℝ) (p : X → Prop) : Prop :=
  (unif X).prob (fun x => ¬p x) ≤ ε

namespace MostlyGrid

variable {p q : X → Prop} {ε δ : ℝ}

lemma nonneg (h : MostlyGrid ε p) : 0 ≤ ε := (Law.prob_nonneg ..).trans h

lemma weaken (h : MostlyGrid ε p) (le : ε ≤ δ) : MostlyGrid δ p := le_trans h le

lemma mono (h : MostlyGrid ε p) (imp : ∀ x, p x → q x) : MostlyGrid ε q :=
  le_trans (Law.prob_mono _ fun x _ => mt (imp x)) h

lemma every (he : 0 ≤ ε) (h : ∀ x, p x) : MostlyGrid ε p :=
  le_trans (not_lt.mp <| mt (Law.prob_pos ..).mp fun ⟨x,_,hn⟩ => hn (h x)) he

lemma pull (h : MostlyGrid ε p) {f : Y → X} (hf : (unif Y).map f = unif X) :
    MostlyGrid ε fun y => p (f y) := by
  rwa [MostlyGrid,←hf,Law.prob_map] at h

lemma equiv (h : MostlyGrid ε p) (f : Y ≃ X) :
    MostlyGrid ε fun y => p (f y) := h.pull (map_unif f)

lemma fst (h : MostlyGrid ε p) : MostlyGrid ε fun y : X × Y => p y.1 :=
  h.pull (by rw [unif_prod,Law.map_fst_prod])

lemma snd (h : MostlyGrid ε p) : MostlyGrid ε fun y : Y × X => p y.2 :=
  h.pull (by rw [unif_prod,Law.map_snd_prod])

lemma eval {ι : Type} [Finite ι] (h : MostlyGrid ε p) (i : ι) :
    MostlyGrid ε fun x : ι → X => p (x i) :=
  h.fst.equiv (Equiv.piSplitAt i (fun _ => X))

lemma all {ι : Type} [Fintype ι] {e : ι → ℝ} {g : ι → X → Prop}
    (h : ∀ i, MostlyGrid (e i) (g i)) :
    MostlyGrid (∑ i, e i) fun x => ∀ i, g i x := by
  apply le_trans _ (Finset.sum_le_sum fun i _ => h i)
  exact Law.union_bound _ _ _ fun x _ hx =>
    let ⟨i,hi⟩ := not_forall.mp hx
    ⟨i, Finset.mem_univ _, hi⟩

lemma and (hp : MostlyGrid ε p) (hq : MostlyGrid δ q) :
    MostlyGrid (ε + δ) fun x => p x ∧ q x := by
  have h (i : Bool) : MostlyGrid (if i then ε else δ) (if i then p else q) :=
    match i with | true => hp | false => hq
  simpa [And.comm] using all h

lemma card_iff (eq : ∀ x, (¬p x) ↔ q x) :
    MostlyGrid ε p ↔ (Nat.card {x // q x} : ℝ) ≤ ε * Nat.card X := by
  rw [MostlyGrid,show (fun x => ¬p x) = q from funext fun x => propext (eq x), prob_unif,
    div_le_iff₀ (by exact_mod_cast Nat.card_pos)]

end MostlyGrid
end

namespace Cube
variable {ι : Type}

/-! ### Loss -/

lemma loss_nonneg {K : ℝ} (h : 0 ≤ K) (n : ℕ) : 0 ≤ loss K n := mul_nonneg h (Real.exp_pos _).le

lemma loss_mono {K L : ℝ} (h : 0 < K) (h' : K ≤ L) (n : ℕ) :
    loss K n ≤ loss L n := by
  unfold loss
  rw [neg_div,neg_div]
  gcongr
  exact h.le.trans h'

lemma loss_major {f : ℕ → ℝ} (hf : Bond.Decays f) :
    ∀ᶠ L : ℝ in atTop, ∀ n, f n ≤ loss L n := by
  obtain ⟨a,ha⟩ := hf
  filter_upwards [eventually_ge_atTop a.amp, eventually_ge_atTop a.rate⁻¹] with L hl hr n
  refine (le_abs_self _).trans ((ha n).trans ?_)
  have nn := a.amp_nn.trans hl
  unfold Bond.fee loss
  rw [div_eq_mul_inv, neg_mul, neg_mul, mul_comm (n:ℝ)]
  gcongr
  simpa using one_div_le_one_div_of_le (inv_pos.mpr a.rate_pos) hr

lemma loss_decay {K : ℝ} (h : 0 < K) : Bond.Decays (loss K) :=
  ((Bond.Decays.exp (inv_pos.mpr h)).const_mul K).congr fun _ =>
    by rw [loss,div_eq_mul_inv,neg_mul,neg_mul,mul_comm K⁻¹]

/-! ### Sites -/

variable [Digit] {n : ℕ}

lemma mesh_pos (n : ℕ) : 0 < mesh n := by
  have := Digit.prime.pos
  unfold mesh; positivity

lemma mesh_decay : Bond.Decays mesh := by
  have hp : (1:ℝ) < Digit.val := by exact_mod_cast Digit.prime.one_lt
  exact (Bond.Decays.radix (one_lt_pow₀ hp (by decide : 2 ≠ 0))).congr fun _ =>
    by rw [mesh,pow_mul]

abbrev pitch (n : ℕ) := Digit.val ^ (Region.radius n).len
lemma pitch_eq (n : ℕ) : pitch n = Digit.val ^ (2*n) := by simp [pitch]
lemma pitch_mesh (n : ℕ) : mesh n = 1 / (pitch n : ℝ) := by simp [pitch_eq,mesh]

lemma site_div (x : box ι n) (i : ι) : x.site i = (x i).val / (pitch n : ℝ) := by
  rw [box.site,DigitRing.frac,pitch,Nat.cast_pow]
  rfl

lemma site_eq (x : box ι n) (i : ι) : x.site i = (x i).val * mesh n := by
  rw [site_div,pitch_mesh, ←mul_div_assoc,mul_one]

lemma site_mem (x : box ι n) : x.site ∈ half ι :=
  fun _ => DigitRing.frac_mem _

lemma xy_eq (x : box ι n) : x.xy = ((Digit.val : ℝ) ^ n) • x.site := by
  ext i
  simpa [box.site] using Word.xy_eq (x i)

lemma site_inj : Function.Injective (box.site : box ι n → _) :=
  fun _ _ e => Labels.xy_injective (by rw [xy_eq,xy_eq,e])

lemma sites (n : ℕ) : BijOn (box.site : box ι n → _) univ
    {x | ∀ i, x i ∈ equidistant (Digit.val ^ (2*n))} := by
  rw [←pitch_eq]
  refine ⟨fun x _ i => ⟨_,ZMod.val_lt _,site_div x i⟩,site_inj.injOn, ?_⟩
  intro x hx
  change ∀ i, ∃ k : ℕ, k < pitch n ∧ x i = k / (pitch n : ℝ) at hx
  choose y hy e using hx
  refine ⟨fun i => y i,trivial,funext fun i => ?_⟩
  rw [site_div,e i]
  exact congrArg (fun k : ℕ => (k:ℝ) / pitch n) (ZMod.val_natCast_of_lt (hy i))

variable [Fintype ι]

open MeasureTheory OAI.NumberTheory.Transcendence.Exponential.Transport.GridApprox in
lemma edges (s : Finset (Wall ι)) (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (Nat.card {x : box ι n // ∃ y ∉ off s, dist x.site y ≤ r} : ℝ)
      ≤ edgeK ι * (1 + s.card) * (mesh n + r) * Nat.card (box ι n) := by
  let S : Set (box ι n) := {x | ∃ y ∉ off s, dist x.site y ≤ r}
  let K := {z | closedBall z (mesh n + r) ⊆ off s}
  have hp := add_pos_of_pos_of_nonneg (mesh_pos n) hr
  change (Nat.card S : ℝ) ≤ _
  rw [Nat.card_coe_set_eq]
  apply count (n := pitch n) K (mul_pos (mul_pos edgeK_pos (by positivity)) hp) _ S
  · rintro (x : box ι n) z (hz : closedBall z _ ⊆ _) hd ⟨y,hy,hxy⟩
    have dz : dist z x.site ≤ mesh n := by
      rw [←pitch_mesh,dist_pi_le_iff (mesh_pos n).le] at hd
      rw [dist_pi_le_iff (mesh_pos n).le]
      intro i
      specialize hd i
      erw [point,incl_apply,incl_apply,Complex.isometry_ofReal.dist_eq] at hd
      rw [site_div]
      exact hd
    exact hy (hz (mem_closedBall'.mpr ((dist_triangle ..).trans (add_le_add dz hxy))))
  · refine (measure_mono ?_).trans (edge_volume s hp)
    exact fun _ h => ⟨room_sub (fun i => h.1 i trivial), h.2⟩

lemma edge_most (s : Finset (Wall ι)) {K r : ℝ} (hk : (s.card : ℝ) ≤ K) (hr : 0 ≤ r) :
    MostlyGrid (edgeK ι * (1 + K) * (mesh n + r))
      (fun x : box ι n => closedBall x.site r ⊆ off s) := by
  rw [MostlyGrid.card_iff
    (q := fun x : box ι n => ∃ y ∉ off s, dist x.site y ≤ r)
    (fun _ => not_subset.trans (exists_congr fun _ => and_comm.trans
      (and_congr_right fun _ => mem_closedBall')))]
  refine (edges s n r hr).trans ?_
  have := edgeK_pos (ι := ι)
  have := mesh_pos n
  gcongr

/-- Most points interior and close agreement. -/
def lands (s : Finset (Wall ι)) (f : (ι → ℝ) → ι → ℝ)
    (p : Equiv.Perm (box ι n)) (K : ℝ) (x : box ι n) :=
  x.site ∈ off s ∧ dist (p x).site (f x.site) ≤ K * mesh n

variable {s t : Finset (Wall ι)} {g h : Matrix ι ι ℝ} {f e : (ι → ℝ) → ι → ℝ}
  {p q : Equiv.Perm (box ι n)} {J K L : ℝ}

lemma shadow_iff {d : ℝ} :
    (Nat.card {x : box ι n // x.site ∈ off s ∧ K * mesh n <
      dist (p x).site (f x.site)} : ℝ) ≤ d * Nat.card (box ι n) ↔
    MostlyGrid d (fun x => x.site ∈ off s → dist (p x).site (f x.site) ≤ K * mesh n) :=
  (MostlyGrid.card_iff (fun _ => by simp)).symm
lemma Tracks.pos (hp : Tracks K s g f p) : 0 < K :=
  zero_lt_one.trans_le hp.one_le

lemma Tracks.mono (hp : Tracks K s g f p) (le : K ≤ L) : Tracks L s g f p :=
  ⟨hp.toModel,hp.one_le.trans le,hp.walls.trans le, shadow_iff.mpr <|
    ((shadow_iff.mp hp.shadows).weaken (loss_mono hp.pos le n)).mono
      fun _ hx m => (hx m).trans (mul_le_mul_of_nonneg_right le (mesh_pos n).le)⟩

lemma imono (hp : Implements K g p) (le : K ≤ L) : Implements L g p := by
  obtain ⟨h,h',s,f,hp⟩ := hp
  exact ⟨fun z => (h z).trans (by gcongr), fun z => (h' z).trans (by gcongr),
    s,f,hp.mono le⟩

/-- Certify implementations under *any* number of auxiliary
parameters without threading the quantifiers through the existence of
a budget. For all sufficiently large budgets we just have to give model
data bounded in terms of *three* parameters. -/
lemma certify (walls scale : ℝ) {d : ℕ → ℝ} (hd : Bond.Decays d) :
    ∀ᶠ L : ℝ in atTop, ∀ {s g f n} {p : Equiv.Perm (box ι n)},
      Model s g f → (s.card : ℝ) ≤ walls →
      MostlyGrid (d n)
        (fun x => x.site ∈ off s → dist (p x).site (f x.site) ≤ scale * mesh n) →
      Tracks L s g f p := by
  filter_upwards [loss_major hd, eventually_ge_atTop walls, eventually_ge_atTop scale,
    eventually_ge_atTop 1] with L hl hw hc ho s g f n p hf hs hm
  exact ⟨hf,ho,hs.trans hw,shadow_iff.mpr <| (hm.weaken (hl n)).mono fun _ hx m =>
    (hx m).trans (mul_le_mul_of_nonneg_right hc (mesh_pos n).le)⟩

/-- Edge budget for a ball of radius `|C|` grid units. -/
def brim (ι : Type) [Fintype ι] (K C : ℝ) (n : ℕ) :=
  edgeK ι * (1 + K) * (mesh n + |C| * mesh n)

lemma brim_decay (ι : Type) [Fintype ι] (K C : ℝ) : Bond.Decays (brim ι K C) :=
  (mesh_decay.add (mesh_decay.const_mul _)).const_mul _

lemma brim_most (hw : (s.card : ℝ) ≤ K) (C : ℝ) :
    MostlyGrid (brim ι K C n)
      (fun x : box ι n => closedBall x.site (|C| * mesh n) ⊆ off s) :=
  edge_most _ hw (mul_nonneg (abs_nonneg _) (mesh_pos n).le)

/-- Total defect budget (also count any failure of interiority). -/
def tarnish (ι : Type) [Fintype ι] (K : ℝ) (n : ℕ) :=
  loss (max 1 K) n + brim ι K 0 n

lemma tarnish_decay (ι : Type) [Fintype ι] (K : ℝ) : Bond.Decays (tarnish ι K) :=
  (loss_decay (by positivity)).add (brim_decay ι K _)

lemma Tracks.landing (hp : Tracks K s g f p) :
    MostlyGrid (tarnish ι K n) (lands s f p K) := by
  rw [tarnish,max_eq_right hp.one_le]
  apply ((shadow_iff.mp hp.shadows).and (brim_most hp.walls 0)).mono
  rintro x ⟨h,m⟩
  have mem := m (mem_closedBall_self (by simp))
  exact ⟨mem,h mem⟩

omit [Digit] in
lemma pow_count {k : ℕ} (h : (k:ℝ) ≤ K) :
    (↑((2:ℕ)^k):ℝ) ≤ 2^⌈K⌉₊ := by
  push_cast
  exact pow_le_pow_right₀ (by norm_num) (by exact_mod_cast h.trans (Nat.le_ceil _))

/-- Wall bound of reverse. -/
def outerK (ι : Type) [Fintype ι] (K : ℝ) : ℝ :=
  2^⌈K⌉₊ * (K + 2 * Fintype.card ι)

omit [Digit] in
lemma reverse_card {a b : ℕ} (h : b ≤ 2^a * (a + 2 * Fintype.card ι))
    (ha : (a:ℝ) ≤ K) : (b : ℝ) ≤ outerK ι K := by
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_mul]
  refine mul_le_mul (pow_count ha) ?_ (Nat.cast_nonneg _) (by positivity)
  push_cast
  gcongr

variable [DecidableEq ι]

lemma implement (ι : Type) [Fintype ι] [DecidableEq ι] (K : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {s g f n} {p : Equiv.Perm (box ι n)},
      |(g : Matrix ι ι ℝ).det| = 1 → Tracks K s g f p → Implements L g p := by
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop (warpK ι K),
    eventually_ge_atTop (warpK ι (outerK ι K))] with L le direct rev s g f n p hg hp
  obtain ⟨_,_,bd,model,_⟩ := hp.toModel.reverse hg
  refine ⟨fun z => (hp.toModel.warp hp.walls z).trans (by gcongr),
    fun z => ?_,s,f,hp.mono le⟩
  have h := model.warp (reverse_card bd hp.walls) (g *ᵥ z)
  rw [mulVec_mulVec,nonsing_inv_mul _ (unit hg),one_mulVec] at h
  exact h.trans (by gcongr)

/-- Alternative version landing directly in `Implements`. -/
lemma stamp (walls scale : ℝ) {d : ℕ → ℝ} (hd : Bond.Decays d) :
    ∀ᶠ L : ℝ in atTop, ∀ {s g f n} {p : Equiv.Perm (box ι n)},
      |(g : Matrix ι ι ℝ).det| = 1 → Model s g f → (s.card : ℝ) ≤ walls →
      MostlyGrid (d n)
        (fun x => x.site ∈ off s → dist (p x).site (f x.site) ≤ scale * mesh n) →
      Implements L g p := by
  obtain ⟨K,h⟩ := (certify (ι := ι) walls scale hd).exists
  filter_upwards [implement ι K] with _ h' _ _ _ _ _ hg hf hs hm
  exact h' hg (h hf hs hm)

theorem grids : GridResults ι where
  sites := sites
  edges := ⟨_,edgeK_pos,edges⟩
  mono hp := hp.mono
  repair K := by
    apply Eventually.exists (f:=atTop)
    filter_upwards [implement ι K, eventually_ge_atTop K,
      loss_major (tarnish_decay ι K)] with L h le d s g f n p hg hp
    refine ⟨h hg hp, ?_⟩
    rw [←MostlyGrid.card_iff (p := lands s f p L) (fun _ => by
      rw [lands,not_and_or,not_le])]
    exact (hp.landing.weaken (d n)).mono fun _ hx =>
      ⟨hx.1,hx.2.trans (mul_le_mul_of_nonneg_right le (mesh_pos n).le)⟩
  tracks K a := by
    obtain ⟨L,h⟩ := (certify (ι := ι) K K a.decay_fee).exists
    exact ⟨_, fun hf hs hm => h hf hs (shadow_iff.mp hm)⟩

/-! ### Composition and inversion -/

omit [Digit] [DecidableEq ι] in
lemma Model.dist_le (hf : Model s g f) (hs : (s.card : ℝ) ≤ K)
    {x y : ι → ℝ} {r : ℝ} (h : closedBall x r ⊆ off s) (d : dist x y ≤ r) :
    dist (f x) (f y) ≤ warpK ι K * r := by
  rw [dist_eq_norm,hf.affine _ (h (mem_closedBall_self (dist_nonneg.trans d))) _
    (h (mem_closedBall'.mpr d)) (samePiece_of_ball h d)]
  exact (hf.warp hs _).trans (mul_le_mul_of_nonneg_left d (warpK_pos K).le)

lemma combine (ι : Type) [Fintype ι] [DecidableEq ι] (K : ℝ) :
    ∃ L, ∀ {s t : Finset (Wall ι)} {g h : Matrix ι ι ℝ} {f e : (ι → ℝ) → ι → ℝ},
      |g.det| = 1 → |h.det| = 1 → Model s g f → Model t h e →
      |(h*g).det| = 1 ∧
      ∃ u, off u ⊆ off s ∩ f ⁻¹' (off t) ∧ Model u (h * g) (e ∘ f) ∧
       ∀ {n} {p q : Equiv.Perm (box ι n)}, Tracks K s g f p → Tracks K t h e q →
        Tracks L u (h * g) (e ∘ f) (p.trans q) := by
  have d := (tarnish_decay ι K).add ((tarnish_decay ι K).add (brim_decay ι K K))
  obtain ⟨L,cert⟩ := (certify (ι := ι) (K + 2^⌈K⌉₊ * K)
    (K + warpK ι K * K) d).exists
  refine ⟨L, ?_⟩
  intro s t g h f e hg hh hf he
  obtain ⟨u,bd,sub,m⟩ := hf.combine hg he
  refine ⟨by rw [det_mul,abs_mul,hg,hh,one_mul],u,sub,m,?_⟩
  intro n p q hp hq
  apply cert m
  · refine (Nat.cast_le.mpr bd).trans ?_
    rw [Nat.cast_add,Nat.cast_mul]
    exact add_le_add hp.walls (mul_le_mul (pow_count hp.walls) hq.walls
      (Nat.cast_nonneg _) (by positivity))
  · apply (hp.landing.and ((hq.landing.and (brim_most hq.walls K)).equiv p)).mono
    rintro x ⟨⟨_,a⟩,⟨_,b⟩,c⟩ -
    rw [abs_of_pos hp.pos] at c
    rw [add_mul,mul_assoc]
    exact (dist_triangle ..).trans (add_le_add b (he.dist_le hq.walls c a))

lemma reverse (ι : Type) [Fintype ι] [DecidableEq ι] (K : ℝ) :
    ∃ L, ∀ {s : Finset (Wall ι)} {g : Matrix ι ι ℝ} {f : (ι → ℝ) → ι → ℝ},
      |g.det| = 1 → Model s g f →
      |(g⁻¹).det| = 1 ∧ g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 ∧
      ∃ t e, Model t g⁻¹ e ∧ MapsTo e (off t) (off s) ∧
       LeftInvOn e f (off s) ∧ RightInvOn e f (off t) ∧
       ∀ {n} {p : Equiv.Perm (box ι n)}, Tracks K s g f p → Tracks L t g⁻¹ e p.symm := by
  let B := outerK ι K
  obtain ⟨L,cert⟩ := (certify (ι := ι) B (warpK ι B * K)
    ((tarnish_decay ι K).add (brim_decay ι B K))).exists
  refine ⟨L, ?_⟩
  intro s g f hg hf
  obtain ⟨t,e,bd,m,maps,left,right⟩ := hf.reverse hg
  refine ⟨det_inv hg,mul_nonsing_inv _ (unit hg),nonsing_inv_mul _ (unit hg),
    t,e,m,maps,left,right,?_⟩
  intro n p hp
  have h := reverse_card bd hp.walls
  apply cert m h
  apply ((hp.landing.equiv p.symm).and (brim_most h K)).mono
  rintro y ⟨⟨x,close⟩,ball⟩ -
  rw [abs_of_pos hp.pos] at ball
  rw [Equiv.apply_symm_apply] at close
  rw [←left x,mul_assoc,dist_comm]
  exact m.dist_le h ball close

lemma itrans (ι : Type) [Fintype ι] [DecidableEq ι] (J K : ℝ) :
    ∃ L, ∀ {n : ℕ} {p q : Equiv.Perm (box ι n)} {g h : Matrix ι ι ℝ},
      |g.det| = 1 → |h.det| = 1 →
      Implements J g p → Implements K h q →
      Implements L (h * g) (p.trans q) := by
  obtain ⟨M,hc⟩ := combine ι (max J K)
  obtain ⟨L,hi⟩ := (implement ι M).exists
  refine ⟨L,?_⟩
  rintro n p q g h hg hh ⟨_,_,s,f,hp⟩ ⟨_,_,t,e,hq⟩
  obtain ⟨hd,_,_,_,mk⟩ := hc hg hh hp.toModel hq.toModel
  exact hi hd (mk (hp.mono (le_max_left ..)) (hq.mono (le_max_right ..)))

lemma isymm (ι : Type) [Fintype ι] [DecidableEq ι] (K : ℝ) :
    ∃ L, ∀ {n : ℕ} {p : Equiv.Perm (box ι n)} {g : Matrix ι ι ℝ},
      |g.det| = 1 → Implements K g p → Implements L g⁻¹ p.symm := by
  obtain ⟨M,hc⟩ := reverse ι K
  obtain ⟨L,hi⟩ := (implement ι M).exists
  refine ⟨L,?_⟩
  rintro n p g hg ⟨_,_,s,f,hp⟩
  obtain ⟨hd,_,_,_,_,_,_,_,_,mk⟩ := hc hg hp.toModel
  exact hi hd (mk hp)

end Cube

/-! ### Products of implementations -/

namespace Cube
open scoped Kronecker

variable {ι κ : Type}

def project (i : κ → ι) : (ι → ℝ) →ₗ[ℝ] κ → ℝ where
  toFun x := x ∘ i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma project_surj {i : κ → ι} (hi : Function.Injective i) :
    Function.Surjective (project i) :=
  fun f => ⟨Function.extend i f 0, funext (fun _ => hi.extend_apply ..)⟩

def lift {i : κ → ι} (hi : Function.Injective i) (s : Finset (Wall κ)) :=
  pull s (project_surj hi) 0

lemma lift_card {i : κ → ι} {hi : Function.Injective i} {s : Finset (Wall κ)} :
    (lift hi s).card ≤ s.card := card_pull

lemma lift_off {i : κ → ι} {hi : Function.Injective i} {s : Finset (Wall κ)}
    {x : ι → ℝ} (hx : x ∈ off (lift hi s)) : x ∘ i ∈ off s :=
  ⟨fun j => hx.1 (i j),fun w hw => by simpa only [add_zero] using! pull_ne hx hw⟩

lemma SamePiece.project {i : κ → ι} {hi : Function.Injective i} {s : Finset (Wall κ)}
    {x y : ι → ℝ} (h : SamePiece (lift hi s) x y) : SamePiece s (x ∘ i) (y ∘ i) := by
  simpa only [add_zero] using! h.pull

variable [Digit]

lemma Tracks.works [Fintype ι] {s : Finset (Wall ι)} {g : Matrix ι ι ℝ}
    {f : (ι → ℝ) → ι → ℝ} {n : ℕ} {K L : ℝ} {p : Equiv.Perm (box ι n)}
    (hp : Tracks K s g f p) (le : K ≤ L) :
    MostlyGrid (tarnish ι K n) fun x =>
      ∀ i, dist ((p x).site i) (f x.site i) ≤ L * mesh n :=
  hp.landing.mono fun _ hx _ =>
    (dist_le_pi_dist ..).trans (hx.2.trans (mul_le_mul_of_nonneg_right le (mesh_pos n).le))

lemma ireindex {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (e : ι ≃ κ) (K : ℝ) :
    ∃ L, ∀ {n : ℕ} {p : Equiv.Perm (box ι n)} {g : Matrix ι ι ℝ},
      |g.det| = 1 → Implements K g p →
      let r : box ι n ≃ box κ n := ((radial n).relabel e).toEquiv
      Implements L (g.submatrix e.symm e.symm)
        (r.symm.trans (p.trans r)) := by
  obtain ⟨L,cert⟩ := (stamp (ι := κ) K K (tarnish_decay ι K)).exists
  refine ⟨L, ?_⟩
  rintro n p g hg ⟨_,_,s,f,hp⟩ r
  apply cert (s := lift e.injective s)
    (f := fun x => f (x ∘ e) ∘ e.symm)
  · rw [det_submatrix_equiv_self,hg]
  · refine ⟨fun _ hx _ => hp.maps _ (lift_off hx) _,?_,?_⟩
    · intro x hx y hy eq
      exact e.surjective.injective_comp_right (hp.inj (lift_off hx) (lift_off hy)
        (e.symm.surjective.injective_comp_right eq))
    · intro x hx y hy h
      rw [submatrix_mulVec_equiv]
      exact congrArg (fun v => v ∘ e.symm)
        (hp.affine _ (lift_off hx) _ (lift_off hy) h.project)
  · exact (Nat.cast_le.mpr lift_card).trans hp.walls
  · apply ((hp.works le_rfl).equiv r.symm).mono
    intro x hx _
    rw [dist_pi_le_iff (mul_nonneg hp.pos.le (mesh_pos n).le)]
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    have site (z : box ι n) : (r z).site (e i) = z.site i :=
      congrArg DigitRing.frac ((radial n).relabel_apply e z i)
    rw [Equiv.trans_apply,Equiv.trans_apply,site,Function.comp_apply,e.symm_apply_apply]
    exact hx i

end Cube
namespace StateSpace.Window

open Cube
variable [Digit] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Like `Cube.iprod`, exposing specifically the model and walls. -/
lemma product (κ : Type) [Fintype κ] [DecidableEq κ] (J K : ℝ) :
    ∃ L, ∀ (s : Finset (Cube.Wall ι)) (t : Finset (Cube.Wall κ)),
    ∃ u : Finset (Cube.Wall (ι ⊕ κ)),
      (∀ x ∈ Cube.off u, x ∘ Sum.inl ∈ Cube.off s ∧ x ∘ Sum.inr ∈ Cube.off t) ∧
      ∀ {n : ℕ} {p : Equiv.Perm (box ι n)} {q : Equiv.Perm (box κ n)}
        {g : Matrix ι ι ℝ} {h : Matrix κ κ ℝ} {f e},
        |g.det| = 1 → |h.det| = 1 →
        Cube.Tracks J s g f p → Cube.Tracks K t h e q →
        let G := Matrix.fromBlocks g 0 0 h
        let r := (radial (ι := ι ⊕ κ) n).divide.toEquiv
        |G.det| = 1 ∧ Cube.Tracks L u G
          (fun x => Sum.elim (f (x ∘ Sum.inl)) (e (x ∘ Sum.inr)))
          (r.trans ((p.prodCongr q).trans r.symm)) := by
  obtain ⟨L,cert⟩ := (certify (ι := ι ⊕ κ) (J+K) (max J K)
    ((tarnish_decay ι J).add (tarnish_decay κ K))).exists
  refine ⟨L,?_⟩
  intro s t
  let u : Finset (Wall (ι ⊕ κ)) := lift Sum.inl_injective s ∪ lift Sum.inr_injective t
  have l {x} (hx : x ∈ off u) : x ∘ Sum.inl ∈ off s :=
    lift_off (off_anti Finset.subset_union_left hx)
  have r' {x} (hx : x ∈ off u) : x ∘ Sum.inr ∈ off t :=
    lift_off (off_anti Finset.subset_union_right hx)
  refine ⟨u, fun _ hx => ⟨l hx,r' hx⟩,?_⟩
  intro n p q g h f e hg hh hp hq G r
  refine ⟨by unfold G; rw [det_fromBlocks_zero₂₁, abs_mul, hg, hh, one_mul],cert ?_ ?_ ?_⟩
  · constructor
    · rintro x hx (i|i)
      · exact hp.maps _ (l hx) i
      · exact hq.maps _ (r' hx) i
    · intro x hx y hy eq
      funext i
      cases i with
      | inl i => exact congrFun (hp.inj (l hx) (l hy)
          (funext fun j => congrFun eq (.inl j))) i
      | inr i => exact congrFun (hq.inj (r' hx) (r' hy)
          (funext fun j => congrFun eq (.inr j))) i
    · intro x hx y hy same
      unfold G
      rw [fromBlocks_mulVec,zero_mulVec,zero_mulVec,add_zero,zero_add]
      funext i
      cases i with
      | inl i => exact congrFun (hp.affine _ (l hx) _ (l hy)
          (same.mono Finset.subset_union_left).project) i
      | inr i => exact congrFun (hq.affine _ (r' hx) _ (r' hy)
          (same.mono Finset.subset_union_right).project) i
  · refine (Nat.cast_le.mpr ((Finset.card_union_le ..).trans
      (Nat.add_le_add lift_card lift_card))).trans ?_
    rw [Nat.cast_add]
    exact add_le_add hp.walls hq.walls
  · apply (((hp.works (le_max_left J K)).fst.and (hq.works (le_max_right J K)).snd).equiv r).mono
    rintro x ⟨a,b⟩ -
    rw [dist_pi_le_iff (mul_nonneg (hp.pos.le.trans (le_max_left ..)) (mesh_pos n).le)]
    rintro (i|i)
    · exact a i
    · exact b i

end StateSpace.Window
namespace Cube

open scoped Kronecker
variable [Digit]

lemma iprod (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (J K : ℝ) :
    ∃ L, ∀ {n : ℕ} {p : Equiv.Perm (box ι n)} {q : Equiv.Perm (box κ n)}
      {g : Matrix ι ι ℝ} {h : Matrix κ κ ℝ},
      |g.det| = 1 → |h.det| = 1 →
      Implements J g p → Implements K h q →
      let r : box (ι ⊕ κ) n ≃ box ι n × box κ n := (radial n).divide.toEquiv
      Implements L (Matrix.fromBlocks g 0 0 h)
        (r.trans ((p.prodCongr q).trans r.symm)) := by
  obtain ⟨M,hc⟩ := StateSpace.Window.product (ι := ι) κ J K
  obtain ⟨L,hi⟩ := (implement (ι ⊕ κ) M).exists
  refine ⟨L,?_⟩
  rintro n p q g h hg hh ⟨_,_,s,f,hp⟩ ⟨_,_,t,e,hq⟩ r
  obtain ⟨_,_,mk⟩ := hc s t
  obtain ⟨hd,hpq⟩ := mk hg hh hp hq
  exact hi hd hpq

lemma ipower (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (K : ℝ) :
    ∃ L, ∀ {n : ℕ} {p : Equiv.Perm (box ι n)} {g : Matrix ι ι ℝ},
      |g.det| = 1 → Implements K g p →
      let r : box (κ × ι) n ≃ (κ → box ι n) := (radial n).rows.toEquiv
      Implements L ((1 : Matrix κ κ ℝ) ⊗ₖ g)
        (r.trans ((Equiv.piCongrRight (fun _ => p)).trans r.symm)) := by
  obtain ⟨L,cert⟩ := (stamp (ι := κ × ι) (Fintype.card κ * K) K
    ((tarnish_decay ι K).const_mul (Fintype.card κ))).exists
  refine ⟨L,?_⟩
  rintro n p g hg ⟨_,_,s,f,hp⟩ r
  have inj (j : κ) : Function.Injective (Prod.mk j : ι → κ × ι) :=
    fun _ _ h => congrArg Prod.snd h
  let u := Finset.univ.biUnion fun j => lift (inj j) s
  have sub (j) : lift (inj j) s ⊆ u :=
    Finset.subset_biUnion_of_mem (fun j => lift (inj j) s) (Finset.mem_univ j)
  have part {x} (hx : x ∈ off u) (j) : x ∘ Prod.mk j ∈ off s :=
    lift_off (off_anti (sub j) hx)
  apply cert (s := u) (f := fun x i => f (x ∘ Prod.mk i.1) i.2)
  · simp [det_kronecker,abs_pow,hg]
  · refine ⟨fun _ hx i => hp.maps _ (part hx _) _,?_,?_⟩
    · intro x hx y hy eq
      exact funext fun ⟨j,i⟩ => congrFun (hp.inj (part hx j) (part hy j)
        (funext fun k => congrFun eq (j,k))) i
    · intro x hx y hy same
      let A := Matrix.of (fun i j => (x-y) (j,i))
      rw [show x-y = vec A from rfl, ←vec_mul_eq_mulVec]
      exact funext fun ⟨j,i⟩ => congrFun (hp.affine _ (part hx j) _ (part hy j)
        (same.mono (sub j)).project) i
  · refine (Nat.cast_le.mpr (Finset.card_biUnion_le_card_mul _ _ _ (fun _ _ => lift_card))).trans ?_
    rw [Finset.card_univ,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hp.walls (by positivity)
  · have h (j : κ) : MostlyGrid (tarnish ι K n) fun x : κ → box ι n =>
        ∀ i, dist ((p (x j)).site i) (f (x j).site i) ≤ K * mesh n :=
      (hp.works le_rfl).eval j
    have hall := (MostlyGrid.all h).equiv r
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hall
    apply hall.mono
    intro x hx _
    rw [dist_pi_le_iff (mul_nonneg hp.pos.le (mesh_pos n).le)]
    exact fun ⟨j,i⟩ => hx j i

end Cube
end OAI.NumberTheory.Transcendence.PeriodBounds
