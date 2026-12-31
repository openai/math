module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourRow

/-!
# Gale Core: aggregation of row certificates

Here we derive translations for potential values on seats. Endpoints
use fixed poses or arc seats. This is all on finite grids.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open Filter Set Real

variable {p : Nat.Primes} {ι : Type} [Fintype ι]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {v : Venue l y} {Z : Finset ℕ}
  {J : ι → LeafJob S.chassis}

open Rates

namespace Tour

variable (t : Tour v Z J)

def song (i : ι) (r : (J i).Row) : Song l :=
  Song.row (v.quake (t.slot i)) (t.side i) (t.color i) (J i) r

def price (i : ι) (r : (J i).Row) (ξ : Arrays S Z) :=
  (t.song i r).price (ξ (t.slot i) (t.side i))

omit [Fintype ι] in
lemma price_job (i : ι) (ξ : Arrays S Z) :
    ∑ a, donation S (J i) (t.color i) a * ξ (t.slot i) (t.side i) a =
      ∑ r, (J i).wt r * (J i).amp * t.price i r ξ := by
  simp only [donation, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hd (b) (m) : (S.dial b m).color = S.clock.variantColor b m := by
    unfold FieldSetup.dial
    split <;> rfl
  simp only [price, song, Song.row, Song.price, hd, Finset.mul_sum, mul_assoc]

lemma cost_votes (ξ : Arrays S Z) :
    cost t.votes ξ = ∑ i, ∑ r, (J i).wt r * (J i).amp * t.price i r ξ := by
  simp only [cost, votes, Finset.sum_apply, Finset.sum_mul]
  simp_rw [← price_job]
  simp_rw [Finset.sum_comm (t := Finset.univ (α := ι))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ite_apply, Pi.zero_apply, ite_mul, zero_mul, @ite_and,
    ← Finset.ite_sum_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Tour

/-- Tour equipped with certificates. -/
structure Engine (v : Venue l y) (Z : Finset ℕ)
    (J : ι → LeafJob S.chassis) where
  W : World
  α : ℝ
  δ : ℝ
  t : Tour v Z J
  allowed : Set (v.Pose Z)
  ok : W.Ok
  alpha : 0 < α
  delta : 0 < δ
  geom : t.InBounds W.K allowed
  method (i r) : (t.song i r).Method W
  scanFn : Routes J p → ℝ → ℝ
  sweeps : Sweeps J p W.H α W.C δ scanFn

abbrev Orchestra (p : Nat.Primes) (J : ι → LeafJob S.chassis) (n : ℕ) :=
  (i : ι) → (r : (J i).Row) → Grid.Seat p ((J i).Axis r) n

abbrev Parts (J : ι → LeafJob S.chassis) :=
  (i : ι) → (r : (J i).Row) → Period ((J i).Axis r)

namespace Engine

variable (e : Engine v Z J) {n : ℕ}

def part (x : v.Pose Z) : Parts J :=
  fun i r => (e.t.routes x i r).Λ

def deck (n : ℕ) (L : Parts J) : Deck J p where
  loft i := {
    env := fun r => Grid.env p (L i r) n
    base := fun r => (e.method i r).base }

def value (L : Parts J) : Orchestra p J n → ℝ :=
  (e.sweeps (e.deck n L)).choose

lemma cert (n) (L) :
    Potential (e.deck n L) e.W.H e.α e.W.C e.δ e.scanFn (e.value L) :=
  (e.sweeps _).choose_spec

def Fits (x : v.Pose Z) (u : Orchestra p J n) :=
  ∀ i r, Grid.Good e.W (e.t.song i r).slice (e.method i r).base
    (e.t.routes x i r) (u i r)

def Move (x : v.Pose Z) (b : ℝ) (ξ : Arrays S Z) (u u' : Orchestra p J n) :=
  ∀ i r, Grid.Slide e.W (e.t.song i r).slice (e.method i r).base
    (e.t.routes x i r) b (e.t.price i r ξ) (u i r) (u' i r)

def aperture (J : ι → LeafJob S.chassis) := ∑ i, (J i).aperture

def bound := e.W.H + e.δ * e.W.H + e.W.C * e.W.H * aperture J

def error := 5 * e.δ + aperture J * e.W.err

variable {e} {x : v.Pose Z} {u u' : Orchestra p J n}
  {b : ℝ} {ξ : Arrays S Z}

lemma Fits.deckFits (h : e.Fits x u) :
    (e.deck n (e.part x)).Fits e.W.H e.W.C u (e.t.routes x) :=
  fun i => {
    sane := fun r => (h i r).sane
    bounded := fun r => (h i r).bounded
    holds := fun r => (h i r).holds
    deviation := fun r => (h i r).deviation }

lemma Fits.good (h : e.Fits x u) : (e.deck n (e.part x)).Good e.W.H e.W.C u :=
  ⟨_, h.deckFits⟩

lemma Fits.bound (h : e.Fits x u) :
    |e.value (e.part x) u| ≤ e.bound := by
  have c := e.cert n (e.part x)
  have h1 := abs_le.mp (c.estimate h.deckFits)
  obtain ⟨h2, h3⟩ := (c.valid h.deckFits).mem e.alpha
  have h4 : |(e.deck n (e.part x)).correction u| ≤ e.W.C * e.W.H * aperture J := by
    erw [Deck.correction, aperture, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ =>
      (h.deckFits i).abs_correction_le)
  rw [abs_le, Engine.bound]
  constructor <;> linarith only [h1, h2, h3, abs_le.mp h4]

namespace Move

variable (h : e.Move x b ξ u u')
include h

lemma src : e.Fits x u := fun i r => (h i r).zig.1
lemma dst : e.Fits x u' := fun i r => (h i r).zig.2.1

lemma zig :
    Zig (e.Fits x) ((e.deck n (e.part x)).Tiny e.W.H (e.W.t b))
      (e.deck n (e.part x)).Affine (e.W.t b) u u' :=
  Zig.prod fun i => Zig.prod fun r => (h i r).zig

set_option backward.isDefEq.respectTransparency.types false in
lemma fare :
    |(e.deck n (e.part x)).correction u' - (e.deck n (e.part x)).correction u -
       cost e.t.votes ξ| ≤ aperture J * (e.W.err * b) := by
  simp only [Deck.correction, LeafJob.Loft.correction, Tour.cost_votes, ← Finset.sum_sub_distrib,
    aperture, LeafJob.aperture_eq, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun r _ => ?_))
  have hnn := mul_nonneg ((J i).wt_pos r).le (J i).amp_pos.le
  rw [← mul_sub, sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_nonneg hnn,
    mul_assoc (_ * _) (exp _)]
  exact mul_le_mul_of_nonneg_left (h i r).fare hnn

lemma value_le (hb : b ∈ Icc 0 e.W.P) :
    |e.value (e.part x) u' - e.value (e.part x) u + cost e.t.votes ξ| ≤ e.error * b := by
  have c := e.cert n (e.part x)
  have ht := e.ok.t_mem hb
  have h1 := h.zig.estimate
    (fun v => e.value (e.part x) v + (e.deck n (e.part x)).correction v)
    (e.δ * e.W.H * e.W.t b)
    (fun _ _ h k => c.tiny h.good k.good ht)
    (fun _ h k => c.affine k (fun s hs => (h s hs).deckFits) ht)
  rw [abs_le, error]
  constructor <;> linarith only [abs_le.mp h1, abs_le.mp h.fare,
    mul_le_mul_of_nonneg_left (e.ok.mul_t_le hb) e.delta.le]

end Move

variable (e)

def plain (n : ℕ) (x : v.Pose Z) : Orchestra p J n :=
  fun i r => (e.method i r).plain n (e.t.site i x)

def scanVal (x : v.Pose Z) := scan e.W.H e.α (e.scanFn (e.t.routes x))

lemma plain_est (hx : x ∈ e.allowed) :
    ∀ᶠ n in atTop, e.Fits x (e.plain n x) ∧
      |e.value (e.part x) (e.plain n x) - e.scanVal x| ≤ e.δ * e.W.H := by
  have h1 := eventually_all.mpr fun i => eventually_all.mpr fun r =>
    (e.method i r).plain_good (e.t.site i x) (e.geom.bounded x hx i r)
  filter_upwards [h1] with n hn
  have hf : e.Fits x (e.plain n x) := fun i r => (hn i r).1
  have h0 : (e.deck n (e.part x)).correction (e.plain n x) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ =>
      mul_eq_zero_of_right _ (sub_eq_zero.mpr (hn i r).2)
  have h := (e.cert ..).estimate hf.deckFits
  rw [h0, add_zero] at h
  exact ⟨hf, h⟩

def canopy (n : ℕ) (c : Camp v Z) (d : c.D) : Orchestra p J n :=
  fun i r => (e.method i r).canopy (fun d => e.t.site i (c.pose d))
    (c.canopy (e.t.slot i) (e.t.side i)) n d

variable {c : Camp v Z}

lemma canopy_move (hc : c.Good e.W.P e.W.N) {d : c.D} (hd : c.pose d ∈ e.allowed) :
    ∀ᶠ n in atTop, e.Move (c.pose d) e.W.P (c.volt d)
      (e.plain n (c.pose d)) (e.canopy n c d) :=
  eventually_all.mpr fun i => eventually_all.mpr fun r =>
    (e.method i r).canopy_slide (x := fun d => e.t.site i (c.pose d)) (hc ..)
      d (e.geom.bounded _ hd i r)

/-- Arc certificate. -/
structure Plays (X : Sheet p) (x : X.Pt → v.Pose Z)
    (u : ∀ n, X.Pt → Orchestra p J n) : Prop where
  fits : ∀ᶠ n in atTop, ∀ z, e.Fits (x z) (u n z)
  drift (i r) : Grid.Drift X (fun z => e.t.routes (x z) i r) (fun n z => u n z i r)

lemma trace (hc : c.Good e.W.P e.W.N) (hb : b ∈ Icc 0 e.W.P)
    (X : Sheet p) {f ξ} (ha : c.Accent X e.W.P b e.W.N f ξ)
    (hf : ∀ z, c.pose (f z) ∈ e.allowed) :
    ∃ u, e.Plays X (c.pose ∘ f) u ∧
      ∀ z, ∀ᶠ n in atTop, e.Move (c.pose (f z)) b (ξ z) (e.canopy n c (f z)) (u n z) := by
  choose u h1 h2 h3 using fun i r => (e.method i r).trace
    (x := fun d => e.t.site i (c.pose d)) (hc ..) hb X (ha.slot ..)
    (fun z => e.geom.bounded _ (hf z) i r)
    (fun z z' => e.geom.label i (ha.label z z') (ha.offset z z'))
  refine ⟨fun n z i r => u i r n z, ⟨?_, h1⟩, fun z =>
    eventually_all.mpr fun i => eventually_all.mpr fun r => h3 i r z⟩
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (h2 i)] with n h
  exact fun z i r => h i r z

namespace Plays

open AlgebraicGeometry.Langlands

open scoped Berk
open BLine

variable {e} {X : Sheet p} {x : X.Pt → v.Pose Z}
  {u : ∀ n, X.Pt → Orchestra p J n} (h : e.Plays X x u)
include h

lemma part (a : Berk X.A) :
    ∃ L, ∀ᶠ z in a.cn (K p), e.part (x z) = L := by
  choose L hL using fun i r => (h.drift i r).period a
  use L
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hL i)] with z hz
  exact funext fun i => funext (hz i)

lemma uniform (L : Parts J) (z : X.Pt) (hz : e.part (x z) = L) :
    ∃ U ∈ nhds z, ∀ᶠ n in atTop, ∀ z' ∈ U, e.part (x z') = L →
      e.value L (u n z') = e.value L (u n z) := by
  choose U hU hU' using fun i r => (h.drift i r).uniform z
  refine ⟨⋂ i, ⋂ r, U i r, iInter_mem.mpr fun i => iInter_mem.mpr (hU i), ?_⟩
  filter_upwards [h.fits, eventually_all.mpr fun i => eventually_all.mpr (hU' i)] with n hf he
  intro z' hz' heq
  have hg := (hf z).good
  have hg' := (hf z').good
  rw [hz] at hg
  rw [heq] at hg'
  exact (e.cert n L).same hg' hg fun i r =>
    he i r z' (mem_iInter.mp (mem_iInter.mp hz' i) r)

lemma motion (s : Study (K p)) (ha : s.Admissible)
    {V : Set (BLine (K p))} (ho : IsOpen V) (hs : V ⊆ s.region)
    (pull : K p → X.Pt)
    (reg : ∀ b : Ban (K p) X.A, s.RegOn V (fun t => Ban.eval (pull t) b))
    {L} (hL : ∀ t, pt t ∈ V → e.part (x (pull t)) = L) :
    ∀ᶠ n in atTop, WPSHOn V (fun t => -e.value L (u n (pull t))) := by
  have h1 := eventually_all.mpr fun i => eventually_all.mpr fun r =>
    (h.drift i r).arc s ho hs pull reg (Λ := L i r)
      (fun t ht => congrFun (congrFun (hL t ht) i) r)
  filter_upwards [h.fits, h1] with n hf hm
  refine (e.cert n L).motion (x := fun t => u n (pull t)) ha hs ho
    (fun i => ⟨fun r => (hm i r).1, fun r => (hm i r).2⟩) ?_
  intro t ht
  have hg := (hf (pull t)).good
  rw [hL t ht] at hg
  exact hg

end Plays

end Engine

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
