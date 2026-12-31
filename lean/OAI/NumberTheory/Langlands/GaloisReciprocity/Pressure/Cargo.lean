module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Insured
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Book.External
public import OAI.NumberTheory.Langlands.Prism.Loss
import OAI.NumberTheory.Langlands.RectReads

/-!
# Packing blocks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure

open Langlands


open _root_.MeasureTheory ProbabilityTheory _root_.Finset
open scoped BigOperators Classical

structure Round where
  T : ℝ
  N : ℕ
  f : ℝ → ℝ

namespace Round

variable (r : Round)

abbrev Q := 3*r.T
abbrev θ := Annuli.Baseline.shift r.T r.N
abbrev steps := Finset.range r.N

structure Fit : Prop where
  n : 0 < r.N
  mono : Monotone r.f
  watt : Watt (gaussianReal 0 1) r.f (m2 r.f)
  variance : m2 r.f ≤ 1
  θ k : k ∈ r.steps → r.θ k ∈ Set.Icc 0 r.Q
  age k : k ∈ r.steps → ∀ t, r.θ k + r.f t ∈ Set.Icc 0 r.Q

lemma fit (hn : 0 < r.N) {R η} (hf : Clip r.f R η) (h : R ≤ r.T) :
    r.Fit := by
  have ht : 0 ≤ r.T := ((abs_nonneg _).trans (hf.le 0)).trans h
  have hs k (hk : k ∈ r.steps) : r.T ≤ r.θ k ∧ r.θ k ≤ 2*r.T := by
    have : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
    have hk : (k:ℝ) ≤ r.N := by exact_mod_cast (mem_range.mp hk).le
    have np : 0 < (r.N:ℝ) := by exact_mod_cast hn
    have hh := mul_le_mul_of_nonneg_right hk (div_nonneg ht np.le)
    rw [mul_div_cancel₀ _ np.ne'] at hh
    exact ⟨le_add_of_nonneg_right (by positivity), by unfold θ Annuli.Baseline.shift; linarith⟩

  refine ⟨hn,hf.mono,hf.watt 1,hf.unit_le,fun k hk => ?_,fun k hk t => ?_⟩
  · unfold Q; constructor <;> linarith [hs k hk]
  · unfold Q; constructor <;> linarith [hs k hk, abs_le.mp (hf.le t)]

lemma Fit.nonempty {r : Round} (h : r.Fit) : r.steps.Nonempty := ⟨0,mem_range.mpr h.n⟩

end Round

/-- Price indices, branch-independent. -/
structure Rates where
  round : Round
  u : ℝ
  δ : ℝ
  ρ : ℝ
  rate : ℝ
  ε : ℝ

structure Rates.Ok (p : Rates) : Prop where
  fits : p.round.Fit
  unit : 0 ≤ p.u
  rho : 1 ≤ p.ρ
  rate : 0 ≤ p.rate
  error : 0 ≤ p.ε

structure Fleet (a : Arena) (J : Type) where
  hull : J → ℝ → a.A
  S : Score a.B
  V : ℝ
  η : ℝ
  C : ℝ

namespace Fleet

variable {a : Arena} {J : Type} [Fintype J] (v : Fleet a J)
variable (b : Book J) (p : Rates)

structure Ready : Prop extends b.Law p.δ, b.Rails a v.hull v.C p.u where
  tight : b.Tight p.δ p.ρ p.round.Q p.ε
  warm : b.Warm v.η p.ε
  fits : ∑ j, b.width j * p.round.Q ≤ v.C
  watt : Watt v.S.law p.round.f v.V

variable {I : Type} [Fintype I] (j : J) (r : Rowboat a I)

structure White (Z : Score a.B) : Prop where
  watt : Watt Z.law p.round.f (m2 p.round.f)
  same i : r.mark i = Z
  meets : a.Q.Carries (v.S.pairGrid Z)
  heat : b.bonus j ≠ 0 →
    b.hit j ≤ 2 * Book.cov p.round.f v.S Z - b.load j * v.V + v.η

structure Gray : Prop where
  watt i : Watt (r.mark i).law p.round.f (m2 p.round.f)
  dry : b.bonus j = 0
  mild : b.Mild p.round.Q p.ε
  insured : ∃ w, r.Insured p.ρ p.round.T p.round.N p.round.f (p.rate + p.ε) w

structure Cargo : Prop where
  width : (Fintype.card I : ℝ) * r.u = p.u * b.width j
  rod : r.σ = b.rod j
  row : r.δ = b.row j
  hull {z} : z ∈ Set.Icc 0 p.round.Q → (⨆ i, r.rail i z) = v.hull j (b.width j * z)
  balanced : ∃ w, r.Balanced p.ρ p.round.T w
  color : (∃ Z, v.White b p j r Z) ∨ Gray b p j r

variable {v b p j r}

lemma Ready.charge (h : v.Ready b p) (hp : p.Ok) {k} (hk : k ∈ p.round.steps) :
    b.Charge a p.round.f v.S v.hull p.δ v.C p.u p.round.Q (p.round.θ k)
      (m2 p.round.f) v.V v.η p.ε where
  toLaw := h.toLaw
  toRails := h.toRails
  fits := h.fits
  pos := (hp.fits.θ k hk).1
  le := (hp.fits.θ k hk).2
  warm := h.warm
  slack := hp.error
  variance := m2_nonnegative _
  mono := hp.fits.mono
  bounds t := by have := hp.fits.age k hk t; constructor <;> linarith [this.1,this.2]
  watt := h.watt

lemma Cargo.color_hull (h : v.Cargo b p j r) (hp : p.Ok) {k} (hk : k ∈ p.round.steps)
    {x : I → a.C} (hx : r.slits (p.round.θ k) p.round.f x) (hi : iSupIndep x) :
    (∃ Z, b.Clean a p.round.f v.S v.hull (p.round.θ k) (m2 p.round.f) v.V v.η j (⨆ i, x i) Z) ∨
    b.Dirty a v.hull p.u (p.round.θ k) p.round.Q p.ε j (⨆ i, x i) := by
  rcases h.color with ⟨Z,hc⟩|hc
  · left
    refine ⟨Z,hc.watt,hc.meets,hc.heat,?_⟩
    have he (i : I) : (a.I.reader Z.grid).Reads
        (fun t => r.rail i (p.round.θ k + p.round.f t)) (x i) := by
      rw [← hc.same i]; exact hx i
    exact (RectReader.reads_iSup he).congr (.of_forall fun t => h.hull (hp.fits.age k hk t))
  right
  obtain ⟨w,bal⟩ := h.balanced
  have size i : rk (x i) = r.u * p.round.θ k := by
    have := a.prob_score (r.mark i)
    rw [(hx i).rk_eq]
    simp_rw [fun t => (bal.rail i).rank (hp.fits.age k hk t)]
    exact (((hc.watt i).shifted _).mul _).eqn
  refine ⟨hc.mild,hc.dry,?_,?_⟩
  · simp only [hi.rk_iSup,size,sum_const,card_univ,nsmul_eq_mul]
    rw [← mul_assoc, h.width, mul_assoc, Book.center]
  · rw [← h.hull ⟨by unfold Round.Q; exact mul_nonneg (by norm_num) bal.time,le_rfl⟩]
    apply iSup_le
    intro i
    refine ((hx i).le_iff (RectReader.reads_left _ _)).mpr (.of_forall fun t => ?_)
    exact le_iSup_of_le i (bal.mono i (hp.fits.age k hk t).2)

lemma Cargo.insured (h : v.Cargo b p j r) (hp : p.Ok) :
    ∃ w, r.Insured p.ρ p.round.T p.round.N p.round.f (p.rate + p.ε) w := by
  rcases h.color with ⟨Z,hc⟩|hc
  · obtain ⟨w,bal⟩ := h.balanced
    exact ⟨w, bal.insured_clean hc.same hc.watt hp.fits.n (add_nonneg hp.rate hp.error) hp.fits.age⟩
  exact hc.insured

lemma Cargo.area (h : v.Cargo b p j r) : r.area p.ρ = p.u * p.ρ * b.weight j := by
  rw [Rowboat.area, ← mul_assoc _ r.u, h.width, h.rod, Book.weight]
  ring

lemma Cargo.internal (h : v.Cargo b p j r) (hp : p.Ok)
    {x : ℕ → I → a.C} (hx : ∀ k ∈ p.round.steps, r.slits (p.round.θ k) p.round.f (x k))
    (hi : ∀ k ∈ p.round.steps, a.D.Proper (x k)) :
    𝔼 k ∈ p.round.steps, (p.u * p.ρ * b.inside (p.round.θ k) j - 2 * a.D.loss (x k)) ≤
      p.u * p.ρ * b.weight j * (p.rate + p.ε - b.row j * m2 p.round.f) := by
  obtain ⟨w, hw⟩ := h.insured hp
  rw [← h.area, ← h.row]
  refine le_trans (expect_le_expect fun k hk => ?_) (hw x hx)
  refine sub_le_sub (le_of_eq ?_) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  · rw [h.area, h.row, Book.inside, ← mul_assoc, ← mul_assoc]
  · simpa only [waste, Prism.rk_rect, Prism.deficit, Prism.added, (hi k hk).indep.rk_iSup]
      using (hi k hk).deficit_le w

end Fleet

namespace Book

variable {J : Type} [Fintype J] (b : Book J) (p : Rates)

/-- Branch scalar bill. -/
def scalar (θ : ℝ) := p.u * p.ρ * ∑ j, (b.inside θ j + b.cross θ j)

/-- Branch budget. -/
def budget := ∑ j, p.u * p.ρ * b.weight j *
  (b.fee j + p.rate + 3 * p.ε - p.δ * m2 p.round.f)

end Book

namespace Fleet

variable {a : Arena} {J : Type} [Fintype J] {v : Fleet a J} {b : Book J} {p : Rates}

theorem Ready.bound (h : v.Ready b p) (hp : p.Ok)
    {I : J → Type} [∀ j, Fintype (I j)] {r : ∀ j, Rowboat a (I j)}
    (hc : ∀ j, v.Cargo b p j (r j))
    {x : ℕ → ∀ j, I j → a.C} {X : ℕ → ℝ}
    (hx : ∀ k ∈ p.round.steps, ∀ j, (r j).slits (p.round.θ k) p.round.f (x k j))
    (hi : ∀ k ∈ p.round.steps, ∀ j, a.D.Proper (x k j))
    (hs : ∀ k ∈ p.round.steps, a.D.Proper (fun j => ⨆ i, x k j i))
    (loss : ∀ k ∈ p.round.steps,
      X k = a.D.loss (fun j => ⨆ i, x k j i) + ∑ j, a.D.loss (x k j)) :
    𝔼 k ∈ p.round.steps, (b.scalar p (p.round.θ k) - 2 * X k) ≤ b.budget p := by
  let S k := b.scalar p (p.round.θ k) / 2
  have e k : b.scalar p (p.round.θ k) - 2 * X k = 2 * (S k - X k) := by unfold S; ring
  simp_rw [e]
  refine h.toLaw.bound h.tight (m2_nonnegative _) hp.fits.variance hp.rho hp.error hp.unit
    hp.fits.nonempty (fun k hk => (hp.fits.θ k hk).1) (fun k hk => (hp.fits.θ k hk).2)
    (fun k _ => by unfold S Book.scalar; ring) ?_
    (x := fun k j => a.D.loss (x k j))
    (fun j => (hc j).internal hp (fun k hk => hx k hk j) (fun k hk => hi k hk j))
  intro k hk
  rw [loss k hk, add_sub_cancel_right]
  obtain ⟨c,hc'⟩ := (Set.finite_range (fun j => b.d j j * v.C)).bddAbove
  let w : PosReal := ⟨max 1 c, zero_lt_one.trans_le (le_max_left ..)⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((hs k hk).deficit_le w) (by norm_num))
  rw [Prism.deficit, (hs k hk).indep.rk_iSup]
  exact (h.charge hp hk).external
    (fun j => (hc' ⟨j,rfl⟩).trans (le_max_right ..)) _
    (fun j => (hc j).color_hull hp hk (hx k hk j) (hi k hk j).indep)

end Fleet
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
