module

public import OAI.NumberTheory.ShaAV.Smooth.System
public import OAI.NumberTheory.ShaAV.Disc.Defs
public import OAI.NumberTheory.ShaAV.Metric.API

/-!
# Disc constants

A budget at one world collects bounds on finitely many coefficients and
archimedean losses. Budgets always exist. If the data is algebraic they
can moreover be taken to form an adelic slack.
-/

public section

open OAI.NumberTheory.RankCircuits.EC (World)
open Filter OAI.NumberTheory.ShaFiniteness

namespace SAV.AV.Params

variable {X : AV} {p : X.Params} {x : X}

/-- Budget at one world. -/
structure Budget (s : p.System x) (w : World) (C : ℝ) : Prop where
  reg : p.Reg x
  one : 1 ≤ C
  eight : w.loss 8 ≤ C
  g : w.loss (Fintype.card (Fin X.g)) ≤ C
  card : w.loss (Fintype.card X.ι) ≤ C
  mat : ∀ a j, w.v (p.mat a j) ≤ C
  aff : ∀ j, w.v (X.aff x X.den j) ≤ C
  den : w.v (X.coord x X.den) ≤ C
  A : ∀ j a, w.v (s.A j a) ≤ C
  q : ∀ j d, w.v ((s.q j).coeff d) ≤ C
  qcard : ∀ j, w.loss (s.q j).support.card ≤ C
  slack : X.slack w ≤ C
  add_card : ∀ i j, w.loss (X.addPoly i j).support.card ≤ C

private theorem eventually_budget
    {s : p.System x} (hr : p.Reg x) {F : Amb} (hp : p.Defined F) (hx : X.Rat F x)
    (hA : ∀ j a, s.A j a ∈ F) (hq : ∀ j d, (s.q j).coeff d ∈ F)
    {I J : Type*} (W : I → World) (C : J → I → ℝ) (l : Filter J)
    (hs : ∀ c : Slack, ∀ᶠ k in l, ∀ i, c (W i) ≤ C k i)
    (hv : ∀ z ∈ F, ∀ᶠ k in l, ∀ i, (W i).v z ≤ C k i) :
    ∀ᶠ k in l, ∀ i, Budget s (W i) (C k i) := by
  have hl (r : ℝ) : ∀ᶠ k in l, ∀ i, (W i).loss r ≤ C k i :=
    (hs (Slack.arch r)).mono fun k h i => (Slack.loss_le_arch _ _).trans (h i)
  have hqcard := eventually_all.mpr fun j => hl (s.q j).support.card
  have hadd := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    hl (X.addPoly i j).support.card
  have hmat := eventually_all.mpr fun a => eventually_all.mpr fun j => hv _ (hp a j)
  have ha := eventually_all.mpr fun j => hv (X.aff x X.den j) (F.div_mem (hx j) (hx _))
  have hA' := eventually_all.mpr fun j => eventually_all.mpr fun a => hv _ (hA j a)
  have hq' := eventually_all.mpr fun j =>
    eventually_all.mpr fun d : (s.q j).support => hv _ (hq j d)
  filter_upwards [hl 8, hl (Fintype.card (Fin X.g)), hl (Fintype.card X.ι),
      hmat, ha, hv _ (hx X.den), hA', hq', hqcard, hs X.slack, hadd] with
    k h8 hg hc hm ha hd hA hq hqc hsl had i
  have hone := (X.slack.one_le _).trans (hsl i)
  refine ⟨hr, hone, h8 i, hg i, hc i, fun a j => hm a j i, fun j => ha j i, hd i,
    fun j a => hA j a i, ?_, fun j => hqc j i, hsl i, fun j j' => had j j' i⟩
  intro j d
  by_cases h : (s.q j).coeff d = 0
  · rw [h, map_zero]
    exact zero_le_one.trans hone
  exact hq j ⟨d, MvPolynomial.mem_support_iff.mpr h⟩ i

theorem exists_budget (s : p.System x) (hr : p.Reg x) (w : World) :
    ∃ C, Budget s w C := by
  obtain ⟨C, hC⟩ := (eventually_budget (s := s) hr (F := ⊤) (fun _ _ => trivial)
    (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ : Unit => w) (fun k _ => k) atTop
    (fun c => (eventually_ge_atTop (c w)).mono fun _ h _ => h)
    (fun z _ => (eventually_ge_atTop (w.v z)).mono fun _ h _ => h)).exists
  exact ⟨C, hC ()⟩

theorem exists_adelic_budget
    {s : p.System x} (hr : p.Reg x) (hp : p.Defined alg) (hx : X.Rat alg x)
    (hA : ∀ j a, s.A j a ∈ alg) (hq : ∀ j d, (s.q j).coeff d ∈ alg) :
    ∃ C : Slack, ∀ w, Budget s w (C w) := by
  refine (eventually_budget hr hp hx hA hq id Slack.toFun atTop
    (fun c => eventually_ge_atTop c) ?_).exists
  intro z hz
  obtain ⟨c, hc⟩ := Slack.exists_majorant_v hz
  exact (eventually_ge_atTop c).mono fun _ h w => (hc w).trans (h w)

/-- Radius at which we solve the polynomial system. -/
@[expose] noncomputable def solveRadius (C : ℝ) : ℝ := (C ^ 5)⁻¹

/-- Final radius. -/
@[expose] noncomputable def discRadius (C : ℝ) : ℝ := (C ^ 20)⁻¹

@[mist_rule] lemma solveRadius_eq (C : ℝ) : solveRadius C = (C ^ 5)⁻¹ := rfl
@[mist_rule] lemma discRadius_eq (C : ℝ) : discRadius C = (C ^ 20)⁻¹ := rfl

namespace Budget

variable {s : p.System x} {w : World} {C : ℝ} (h : Budget s w C)
include h

lemma two : w.loss 2 ≤ C := by mist only [h.eight]

lemma pos : 0 < C := zero_lt_one.trans_le h.one

lemma solve_pos : 0 < solveRadius C := by mist only [h.one]

lemma disc_pos : 0 < discRadius C := by mist only [h.one]

lemma disc_le_solve : discRadius C ≤ solveRadius C := by mist only [h.one]

lemma relax {u : ℝ} (hu : u < discRadius C) : u < solveRadius C :=
  hu.trans_le h.disc_le_solve

end Budget

end SAV.AV.Params
