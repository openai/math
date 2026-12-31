module

public import OAI.NumberTheory.Langlands.LMS.Family
public import OAI.NumberTheory.Langlands.LMS.Average

/-!
# Pools and their points

A pool of random families is closed under operations and a.e. limits
(with finite second moment). Take its points modulo a.e. equality.
This file constructs the basic operations and ranked lattice on points;
the next files the BT metric and LMS structure.
-/

public section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory Filter

open Topology

noncomputable section

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*} [MeasurableSpace Ω]

structure Pool (μ : Measure Ω) [IsProbabilityMeasure μ] (L : Ω → LMS C)
    extends Family L where
  sup {A} {f g : ∀ i, L i A} : has f → has g → has (f ⊔ g)
  inf {A} {f g : ∀ i, L i A} : has f → has g → has (f ⊓ g)
  proj {A B} (h : Row.Same A B) {f} : has f → has (fun i => (L i).proj h (f i))
  int_dist_sq {A} {f g : ∀ i, L i A} :
    has f → has g → Integrable (fun i => dist (f i) (g i) ^ 2) μ
  int_rk {A} {f : ∀ i, L i A} :
    has f → Integrable (fun i => rk (f i)) μ
  closed {A} {x : ℕ → ∀ i, L i A} {f : ∀ i, L i A} :
    (∀ n, has (x n)) →
    (∀ᵐ i ∂μ, Tendsto (fun n => x n i) atTop (𝓝 (f i))) →
    Integrable (fun i => dist (f i) 0 ^ 2) μ → has f

namespace Pool

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
  (P : Pool μ L) (A : Row C)

private def setoid : Setoid {f : (i : Ω) → L i A // P.has f} where
  r x y := ∀ᵐ i ∂μ, x.val i = y.val i
  iseqv := {
    refl _ := Eventually.of_forall fun _ => rfl
    symm h := h.mono fun _ hi => hi.symm
    trans h h' := (h.and h').mono fun _ hi => hi.1.trans hi.2
  }

/-- Points of the aggregation, identified modulo a.e. equality. -/
def Pt := Quotient (P.setoid A)

namespace Pt

variable {P A} {B : Row C} {x y : P.Pt A} {z : P.Pt B}
  {f g : (i : Ω) → L i A} {k : (i : Ω) → L i B}

def rep (x : P.Pt A) : (i : Ω) → L i A := (Quotient.out x).val

theorem mem (x : P.Pt A) : P.has x.rep := (Quotient.out x).property

@[expose] def Matches (x : P.Pt A) (f : (i : Ω) → L i A) : Prop :=
  ∀ᵐ i ∂μ, x.rep i = f i

theorem matches_rep (x : P.Pt A) : Matches x x.rep :=
  Eventually.of_forall fun _ => rfl

theorem Matches.congr (hx : Matches x f) (h : ∀ᵐ i ∂μ, f i = g i) : Matches x g :=
  (Eventually.and hx h).mono fun _ hi => hi.1.trans hi.2

theorem ext (h : ∀ᵐ i ∂μ, x.rep i = y.rep i) : x = y := by
  rw [← Quotient.out_eq x, ← Quotient.out_eq y]
  exact Quotient.sound h

theorem Matches.eq_ae (hx : Matches x f) (hy : Matches y g)
    (h : ∀ᵐ i ∂μ, f i = g i) : x = y :=
  ext ((Eventually.and (hx.congr h) hy).mono fun _ hi => hi.1.trans hi.2.symm)

theorem Matches.eq (hx : Matches x f) (hy : Matches y g)
    (h : ∀ i, f i = g i) : x = y :=
  hx.eq_ae hy (Eventually.of_forall h)

def pack (hf : P.has f) : P.Pt A := Quotient.mk (P.setoid A) ⟨f, hf⟩

theorem matches_pack (hf : P.has f) : Matches (pack hf) f :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (P.setoid A) ⟨f, hf⟩))

instance : PartialOrder (P.Pt A) where
  le x y := ∀ᵐ i ∂μ, x.rep i ≤ y.rep i
  le_refl _ := Eventually.of_forall fun _ => le_rfl
  le_trans _ _ _ h h' := (h.and h').mono fun _ hi => hi.1.trans hi.2
  le_antisymm _ _ h h' := ext ((h.and h').mono fun _ hi => le_antisymm hi.1 hi.2)

theorem le_def : x ≤ y ↔ ∀ᵐ i ∂μ, x.rep i ≤ y.rep i := Iff.rfl

theorem Matches.le (hx : Matches x f) (hy : Matches y g) :
    x ≤ y ↔ ∀ᵐ i ∂μ, f i ≤ g i := by
  rw [le_def]
  apply eventually_congr
  unfold Matches at hx hy
  filter_upwards [hx, hy] with i hi hi'
  rw [hi, hi']

instance : Zero (P.Pt A) := ⟨pack (P.zero A)⟩

variable (P A) in
lemma matches_zero : Matches (0 : P.Pt A) (fun _ => 0) := matches_pack (P.zero A)

instance : Max (P.Pt A) := ⟨fun x y => pack (P.sup x.mem y.mem)⟩

instance : Min (P.Pt A) := ⟨fun x y => pack (P.inf x.mem y.mem)⟩

def act (e : A.Iso B) (x : P.Pt A) : P.Pt B := pack (P.act x.mem e)

def sum (h : A.Same B) (x : P.Pt A) (y : P.Pt B) : P.Pt h.sum :=
  pack (P.sum x.mem y.mem h)

def mul (x : P.Pt A) (y : P.Pt B) : P.Pt (A * B) :=
  pack (P.mul x.mem y.mem)

lemma Matches.act (hx : Matches x f) (e : A.Iso B) :
    Matches (act e x) (fun i => (L i).act e (f i)) :=
  (matches_pack (P.act x.mem e)).congr
    (Eventually.mono hx fun _ hi => congrArg _ hi)

lemma Matches.sum (hx : Matches x f) (hz : Matches z k) (h : A.Same B) :
    Matches (sum h x z) (fun i => (L i).sum h (f i) (k i)) :=
  (matches_pack (P.sum x.mem z.mem h)).congr
    ((Eventually.and hx hz).mono fun _ hi => congrArg₂ _ hi.1 hi.2)

lemma Matches.mul (hx : Matches x f) (hz : Matches z k) :
    Matches (mul x z) (fun i => (L i).mul (f i) (k i)) :=
  (matches_pack (P.mul x.mem z.mem)).congr
    ((Eventually.and hx hz).mono fun _ hi => congrArg₂ _ hi.1 hi.2)

lemma Matches.sup (hx : Matches x f) (hy : Matches y g) :
    Matches (x ⊔ y) (fun i => f i ⊔ g i) :=
  (matches_pack (P.sup x.mem y.mem)).congr
    ((Eventually.and hx hy).mono fun _ hi => congrArg₂ (· ⊔ ·) hi.1 hi.2)

lemma Matches.inf (hx : Matches x f) (hy : Matches y g) :
    Matches (x ⊓ y) (fun i => f i ⊓ g i) :=
  (matches_pack (P.inf x.mem y.mem)).congr
    ((Eventually.and hx hy).mono fun _ hi => congrArg₂ (· ⊓ ·) hi.1 hi.2)

instance : Lattice (P.Pt A) where
  sup := max
  inf := min
  le_sup_left x y := (x.matches_rep.le (x.matches_rep.sup y.matches_rep)).mpr
    (Eventually.of_forall fun _ => le_sup_left)
  le_sup_right x y := (y.matches_rep.le (x.matches_rep.sup y.matches_rep)).mpr
    (Eventually.of_forall fun _ => le_sup_right)
  inf_le_left x y := ((x.matches_rep.inf y.matches_rep).le x.matches_rep).mpr
    (Eventually.of_forall fun _ => inf_le_left)
  inf_le_right x y := ((x.matches_rep.inf y.matches_rep).le y.matches_rep).mpr
    (Eventually.of_forall fun _ => inf_le_right)
  sup_le x y z h h' := ((x.matches_rep.sup y.matches_rep).le z.matches_rep).mpr
    (((le_def.mp h).and (le_def.mp h')).mono fun _ hi => sup_le hi.1 hi.2)
  le_inf x y z h h' := (x.matches_rep.le (y.matches_rep.inf z.matches_rep)).mpr
    (((le_def.mp h).and (le_def.mp h')).mono fun _ hi => le_inf hi.1 hi.2)

def value (x : P.Pt A) : ℝ := ∫ i, rk (x.rep i) ∂μ

lemma Matches.avg_value (hx : Matches x f) :
    Average μ (value x) (fun i => rk (f i)) :=
  (show Average μ (value x) (fun i => rk (x.rep i)) from ⟨P.int_rk x.mem, rfl⟩).congr
    (Eventually.mono hx fun _ hi => congrArg rk hi)

instance : Ranked (P.Pt A) where
  rk := value
  rk_strictMono := by
    intro x y h
    have hle := le_def.mp h.le
    have hrk : (fun i => rk (x.rep i)) ≤ᵐ[μ] fun i => rk (y.rep i) :=
      hle.mono fun _ hi => rk_mono hi
    have hx := x.matches_rep.avg_value
    have hy := y.matches_rep.avg_value
    refine lt_of_le_of_ne (hx.le hy hrk) fun he => h.ne (ext ?_)
    filter_upwards [hle, (hx.eq_iff hy hrk).mp he] with i hi hi'
    exact eq_of_le_of_rk_ge hi hi'.ge
  rk_sup_add_rk_inf x y :=
    let hx := x.matches_rep
    let hy := y.matches_rep
    ((hx.sup hy).avg_value.add (hx.inf hy).avg_value).eq
      (hx.avg_value.add hy.avg_value) (Eventually.of_forall fun _ => rk_sup_add_rk_inf ..)

lemma Matches.avg_rk (hx : Matches x f) :
    Average μ (rk x) (fun i => rk (f i)) := hx.avg_value

lemma Matches.avg_gap (hx : Matches x f) (hy : Matches y g) :
    Average μ (gap x y) (fun i => gap (f i) (g i)) :=
  hx.avg_rk.sub (hx.inf hy).avg_rk

end Pt
end Pool
end

end OAI.NumberTheory.Langlands.LMS
