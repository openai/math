module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.ThreeVolumes
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.PolynomialSums

/-!
# Equation accounting

For the switch, the equations clearly come in two disjoint blocks.
Thus we can use the array law on their totals: re-view these as row
volumes of presentations with no equations and these very outputs.

Based on TensorArrays.Ops etc.; compare PadicSchanuel.LatticeGeometry.PresentationEstimates for a
related cancellation. See also there for further credits.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Strike

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice OAI.Analysis
open Matrix Filter Topology Tablet
open scoped Classical

section

variable {X : Type} [Fintype X] [DecidableEq X] (p q : Tablet X)

public lemma blocks (v : (p.join q).clay.Var → ℂ) :
    (p.join q).output *ᵥ v =
      p.output *ᵥ (v ∘ p.left q) + q.output *ᵥ (v ∘ p.right q) ∧
    ((p.join q).r *ᵥ v) ∘ (Sigma.mk false) = p.r *ᵥ (v ∘ p.left q) ∧
    ((p.join q).r *ᵥ v) ∘ (Sigma.mk true) = q.r *ᵥ (v ∘ p.right q) := by
  have e : (p.join q).rs *ᵥ v = Sum.elim ((p.sum q).r *ᵥ v)
      ((((p.sum q).output *ᵥ v) ∘ Sum.inl) + (((p.sum q).output *ᵥ v) ∘ Sum.inr)) := by
    change (_ * (p.sum q).rs) *ᵥ v = _
    rw [← mulVec_mulVec, fromBlocks_mulVec, zero_mulVec,zero_mulVec, zero_add,add_zero,
      one_mulVec,fromCols_mulVec,one_mulVec,one_mulVec]
    rfl
  have k := Clay.diag_mulVec (bricks (p.sides q)) (fun i => (p.sides q i).rs) v
  exact ⟨funext fun x => (congrFun e (.inr x)).trans
      (congrArg₂ (· + ·) (k false (.inr x)) (k true (.inr x))),
    funext fun j => (congrFun e (.inl ⟨false,j⟩)).trans (k false (.inl j)),
    funext fun j => (congrFun e (.inl ⟨true,j⟩)).trans (k true (.inl j))⟩

end

variable (law : TabletCalculus)

private abbrev slip {X : Type} (p : Tablet X) : Tablet p.K :=
  fresh _ _ p.surj_r

private abbrev slips {X : Type} (p q : Tablet X) (i : Bool) :=
  slip (p.sides q i)

private lemma overSlip {X : Type} {p : Tablet X} {k} (h : p.Over k) :
    (slip p).Over k :=
  fresh_over _ _ _ h.1 (h.2.submatrix _ _)

section

variable {X : Type} (p q : Tablet X) (o : Wheel)

include law

private lemma weightSlip (a : p.clay.Ink) :
    (slip p).weight o a = equations o p a :=
  (law.2.2.1.weights o _ (slip p) a).bare (inferInstanceAs (IsEmpty Empty))

variable [Fintype X] [DecidableEq X]

private lemma weightSlips (w : (p.join q).clay.Ink) :
    (sigma (slips p q)).weight o w = equations o (p.join q) w := by
  rw [← weightSlip law]
  refine (law.2.2.1.weights _ _ (sigma (slips p q)) w).congr (slip (p.join q)) rfl (heq_of_eq
    (funext fun v => funext fun x => propext ?_)) _ .rfl
  obtain ⟨-,l,r⟩ := blocks p q v
  simp only [slips, slip, sol_sigma, sol_fresh]
  constructor
  · intro h
    ext ⟨_|_,k⟩
    · exact congrFun (l.trans (h false)) _
    · exact congrFun (r.trans (h true)) _
  · rintro rfl (_|_)
    · exact l.symm
    · exact r.symm

end

variable {ι : Type} [Hot] (C : PriceSystem ι) (R : Reg ι) (book : Run.Books C R.bulk)
  {p q : ∀ i, Tablet (R i)} (t : Tray C.mood R.bulk R p) (u : Tray C.mood R.bulk R q)
  (a : ∀ i, (p i).clay.Ink) (b : ∀ i, (q i).clay.Ink) (w : ∀ i, ((p i).join (q i)).clay.Ink)

private abbrev duo (p q : ∀ i, Tablet (R i)) : Run.Band (.const ι Bool) :=
  fun i => .mk fun j => ((p i).sides (q i) j).K

private abbrev pages (p q : ∀ i, Tablet (R i)) : Run.Pages (duo R p q) :=
  fun i => slips (p i) (q i)

omit [Hot] in
include t u in
private lemma row : Run.Row C.mood R.bulk (pages R p q) where
  over i j := overSlip (by cases j; exact t.over i; exact u.over i)
  clay := (t.sum u).clay
  count := ChargeScale.Polyn.const (Fintype.card Bool)

private abbrev ink : Run.Palette (pages R p q) :=
  fun i => (p i).sidesInk (q i) (a i) (b i)

variable (ha : Radius C a) (hb : Radius C b) (hw : Radius C w)

omit [Hot] in
include ha hb in
private lemma calm : Run.Calm C.toChargeScale _ (ink R a b) := by
  obtain ⟨A,ha⟩ := ha
  obtain ⟨B,hb⟩ := hb
  refine ⟨max A B, ?_⟩
  filter_upwards [ha,hb] with i h k
  rintro (_|_)
  · exact h.trans (le_max_left _ _)
  · exact k.trans (le_max_right _ _)

include law t u book ha hb hw

private lemma eqns :
    trim C.U (fun i => equations (C.wheel i) ((p i).join (q i)) (w i) / R.bulk i) =
      trim C.U (fun i => equations (C.wheel i) (p i) (a i) / R.bulk i) +
      trim C.U (fun i => equations (C.wheel i) (q i) (b i) / R.bulk i) := by
  have r := row C R t u
  have e := (book.account _ _ _ r).weight (ink R a b) (calm C R a b ha hb)
  have d := book.light _ r.tray w hw
  rw [← trim_add]
  refine Eq.trans ?_ (Eq.trans (d.symm.trans e) ?_)
  · refine congrArg (trim C.U) (funext fun i => ?_)
    rw [← weightSlips law]
  · refine congrArg (trim C.U) (funext fun i => ?_)
    rw [← weightSlip law, ← weightSlip law, Run.sumWeight, Fintype.sum_bool,
      ← add_div, add_comm]
    rfl

omit law u hb hw in
private lemma quoteVol :
    vol (t.lat C) =
      trim C.U (fun i => stacked (C.wheel i) (p i) (a i) / R.bulk i)
      - trim C.U (fun i => equations (C.wheel i) (p i) (a i) / R.bulk i) := by
  rw [book.light _ t a ha, ← trim_sub]
  exact congrArg (trim C.U) (funext fun _ => sub_div ..)

public lemma three : Three C R t u a b w := by
  have e := eqns law C R book t u a b w ha hb hw
  constructor
  · rw [← OAI.Analysis.trim_eq_zero_iff]
    simp only [sub_div, trim_sub]
    rw [e, add_sub_cancel_left, sub_self]
  · intro s y h
    have z := ((law.on_limit C R.bulk R).operations _ t).join u
    rw [call_eq_gap, ← h, gap, sup_comm, ← z, quoteVol C R book _ w hw,
      quoteVol C R book t a ha, e]
    simp only [sub_div, trim_sub]
    abel

end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Strike
