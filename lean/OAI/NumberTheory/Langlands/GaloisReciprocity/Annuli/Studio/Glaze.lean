module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Studio.Pots
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Pricing.Tariff
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Store.LocalAPI
public import OAI.NumberTheory.Langlands.Study.StudyWitt

/-!
# Glazes: normalized-angle interface

The F5/F6 evaluation will produce these at finitely many normalized slopes,
independently of scale calibration.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands OAI.NumberTheory.Langlands Digit Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Studio

open Pricing Play Store Transport

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {I : Type} [Fintype I]

/-- Order tests by sample size and accuracy. -/
instance : Preorder (Gauge p) :=
  Preorder.lift (fun x => (x.samples, x.accuracy))

instance : IsDirectedOrder (Gauge p) := by
  classical
  exact ⟨fun a b => ⟨⟨a.samples ⊔ b.samples, max a.accuracy b.accuracy⟩,
    ⟨le_sup_left, le_max_left ..⟩, ⟨le_sup_right, le_max_right ..⟩⟩⟩

instance : Nonempty (Gauge p) := ⟨⟨∅, 0⟩⟩

structure Hall (p : ℕ) [Fact p.Prime] where
  ch : Chart p
  c : ℝ
  low : Gauge p
  high : Gauge p

abbrev Hall.root (H : Hall p) := H.ch.AtRoot H.c H.low H.high

/-- Study predicate of venue motions. -/
def Within (H : Hall p) (S : Study (F p)) (O : Set (BLine (F p))) :=
  IsOpen O ∧ O ⊆ H.ch.dom ∧ O ⊆ S.region ∧ S.RegOn O id

abbrev PotFun (p n : ℕ) [Fact p.Prime] (I : Type) := F p → Vessel p n I

def twirl (B : Dress p I) (U : Vessel p n I) :=
  U.map (DA.loc p (B.act n).toAddMonoidHom)

/-- Finite generators in DA. -/
def Garnished (S : Study (F p)) (O : Set (BLine (F p))) (U : PotFun p n I) :=
  ∃ (A : Type) (_ : Finite A) (w : A → F p → DA p (Vec p n I)),
    (∀ i, S.MRegOn O (w i)) ∧
    ∀ z, BLine.pt z ∈ O →
      U z = (Submodule.span (AinfC p) (Set.range (fun i => w i z))).map (inc p _)

/-- Positive pot at slope s, rotated at roots, analytic, constant length. -/
structure Glaze (H : Hall p) (c : I → Shade) (B : Gp p → Dress p I)
    (t : Taper) (s : ℝ) (U : PotFun p n I) : Prop where
  cage (z) : H.ch.In z → Cage t s (U z)
  match_root (g z) : H.root g z → U z = twirl (B g) (pot p n t c s)
  agree (z w) : H.ch.In z → H.ch.In w →
    H.high.Near (H.ch.mv z) (H.ch.mv w) → U z = U w
  cost (z w) : H.ch.In z → H.ch.In w →
    boxGap p (std p _) (U z) = boxGap p (std p _) (U w)
  gen (S O) : Within H S O → ∀ a : ℤ, Garnished S O (fun z => frobRaw a (U z))

variable {H : Hall p} {c : I → Shade} {B : Gp p → Dress p I}

lemma Glaze.frob [PeriodAPI] {t : Taper} {s} {U : PotFun p n I}
    (g : Glaze H c B t s U) (a : ℤ) :
    Glaze H c B t (p ^ a * s) (fun z => frobRaw a (U z)) := by
  refine ⟨fun z h => (g.cage z h).frob a, ?_, ?_, ?_, ?_⟩
  · intro r z h
    rw [g.match_root r z h, twirl, twirl, ←map_frobRaw, frob_pot]
  · intro z w hz hw k
    rw [g.agree z w hz hw k]
  · intro z w hz hw
    rw [←frobRaw_std a, gap_frobRaw _ (isLat_std ..) (g.cage z hz).lat,
      gap_frobRaw _ (isLat_std ..) (g.cage w hw).lat, g.cost z w hz hw]
  · intro S O h b
    simpa only [←frobRaw_add] using g.gen S O h (b + a)

/-- Normalized spanning angles give matching endpoint glazes. -/
def Display (n : ℕ) (H : Hall p) (c : I → Shade) (B : Gp p → Dress p I)
    (T : Tariff) (g : Grid p) (t : Taper) : Prop :=
  ∀ i : g.Piece, ∃ U : g.Step → PotFun p n I,
    (∀ d, Glaze H c B t (g.angle i d) (U d)) ∧
    (∀ z, U g.stop z = frobRaw 1 (U g.start z)) ∧
    (∀ d e : g.Step, d < e →
      ∀ z, H.ch.In z → ∀ x : ℝ, 0 < x → H.ch.Contact z (min (4 * t.D) (x - 1)) →
        Swap t c (g.angle i d) (g.angle i e) (U d z) (U e z)
          (if d = g.start then T.charge t.D x else 0))

def Supplied (c : I → Shade) (B : Gp p → Dress p I) (T : Tariff) : Prop :=
  ∃ cutoff low D, ∀ n g t, g.Clear t.toApron → D ≤ t.D →
    ∀ᶠ high in atTop, ∀ ch, ch.Good low high →
      Display n ⟨ch, cutoff, low, high⟩ c B T g t

variable [PeriodAPI] {g : Grid p} {t : Taper} {T : Tariff}

def excess (t : Taper) (c : I → Shade) (s r : ℝ) (U V : Vessel p n I) :=
  (fiber p _).dSq U V - (fiber p _).dSq (pot p n t c s) (pot p n t c r)

def rent (g : Grid p) (t : Taper) (T : Tariff) (n : ℕ) (j) (f : ℝ) :=
  2 * (logP p) ^ 2 * (f * g.gap j) * n * (f * g.price j * g.r) * T.charge t.D (g.price j)

/-- Unroll a radial piece. -/
lemma Display.unroll (D : Display n H c B T g t) (l : g.Clear t.toApron)
    (k : ℤ) (i : g.Piece) :
    ∃ W : ℤ → PotFun p n I,
      (∀ j, Glaze H c B t (g.factor i k * g.price j) (W j)) ∧
      ∀ j z, H.ch.In z → H.ch.Contact z (min (4 * t.D) (g.price j - 1)) →
        excess t c (g.factor i k * g.price j) (g.factor i k * g.price (j + 1))
          (W j z) (W (j + 1) z) ≤
            if i = g.res j then rent g t T n j (g.factor i k) else 0 := by
  obtain ⟨U, u, seam, pair⟩ := D i
  obtain ⟨W, eW⟩ := g.unroll i (fun d a z => frobRaw (k + 1 + a) (U d z))
    (fun a => by funext z; rw [seam, ←frobRaw_add, add_assoc (k + 1)])
  refine ⟨W, fun j => ?_, ?_⟩
  · obtain ⟨d, _, a, rfl, _⟩ := g.edge i j
    rw [eW, ←g.angular]
    exact (u d).frob _
  intro j z hz hc
  obtain ⟨d, e, a, hd, he, de⟩ := g.edge i j
  have lt : d < e := show d.val < e.val by omega
  have cd := (u d).cage z hz
  have ce := (u e).cage z hz
  have swap := (pair d e lt z hz _ (g.pos j) hc).frob cd.lat ce.lat (k + 1 + a)
  have pos := zpow_pos g.pp (k + 1 + a)
  have pp f := (mul_pos pos (g.angle_pos i f)).le
  have est := swap.estimate (pp d) (pp e) (by
    unfold Apron.hi Apron.lo
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (l.2.2.2 i d e lt).le pos.le) (cd.frob _) (ce.frob _)
  rw [←congrFun (eW d a) z, ←congrFun (eW e a) z, g.angular, g.angular, hd, he, ←mul_sub,
    ←Grid.gap] at est
  refine est.trans ?_
  have := logP_pos p
  have := g.factor_pos i k
  have := g.pos j
  have := g.gap_pos j
  have := g.rp
  have := T.charge_nonneg t.D (g.price j)
  by_cases q : d = g.start
  · have bd : (p:ℝ) ^ (k + 1 + a) ≤ g.factor i k * g.price j * g.r := by
      rw [←hd, ←g.angular, mul_assoc]
      exact le_mul_of_one_le_right pos.le (q ▸ g.start_close i)
    rw [ite_eq_left q, ite_eq_left (show i = g.res j by rw [←hd, q, g.cross])]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right bd this) (by positivity)) (by positivity)).trans_eq ?_
    unfold rent
    ring
  · rw [ite_eq_right q, mul_zero, zero_mul, mul_zero]
    unfold rent
    split <;> positivity

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Studio
