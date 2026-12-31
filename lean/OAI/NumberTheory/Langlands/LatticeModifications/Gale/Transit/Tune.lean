module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Cross
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Plain
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Tuned

import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Braid

/-!
# Calibration

Use a camp on all poses, trivially tuned for the seen side, and
the crossing relay for the unseen side. LC at `radius S c` compares
the static cost for nearby tags.
-/

section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale.Transit

open FieldSetup.Scope.Quake Wall Exchange

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {b c P : ℝ}

section Camp

variable {q : l.Quake} {D : Type} {x : D → q.Pair}

private structure Cal (s : Bool) (b P : ℝ)
    (a : (t : Bool) → Canopy (lines x t)) : Prop where
  good t : (a t).Good P 5
  plain : (a s).Good 0 0
  other : (a (!s)).volt = delta x s
  trace {X : Sheet p} {r : ℝ} (hr : r ∈ Set.Icc 0 b) {N : ℕ} {f : X.Pt → D}
      {ξ : X.Pt → S.clock.Panel → ℝ} (ha : (a s).Accent X r r N f ξ) (t : Bool) :
    (a t).Accent X P ((5:ℕ) * r) N f ξ

private lemma both {α : Bool → Type} (s : Bool) (u : α s) (v : α (!s)) :
    ∃ a : ∀ t, α t, a s = u ∧ a (!s) = v := by
  cases s
  · exact ⟨Bool.rec u v, rfl,rfl⟩
  · exact ⟨Bool.rec v u, rfl,rfl⟩

private lemma exists_cal [SwapAPI] (h : q.Toll c) (x : D → q.Pair) (s : Bool)
    (hb : 0 ≤ b) (hP : (5:ℕ) * max b c ≤ P) :
    ∃ a, Cal (x := x) s b P a := by
  have ge : b ≤ P := (le_max_left ..).trans ((le_mul_of_one_le_left
    (show 0 ≤ max b c by positivity) (by norm_num)).trans hP)
  obtain ⟨u,hu⟩ := Canopy.exists_plain (lines x s)
  obtain ⟨v,hv,he,ht⟩ := relay h x hb (hu.mono hb le_rfl)
  obtain ⟨a,rfl,rfl⟩ := both (α := fun t => Canopy (lines x t)) s u v
  rw [hu.volt_zero,zero_add] at he
  refine ⟨a,fun t => ?_,hu,he,?_⟩
  · rcases show t = s ∨ t = (!s) by cases s <;> cases t <;> simp with rfl|rfl
    · exact hu.mono (hb.trans ge) (by decide)
    · exact hv.mono hP le_rfl
  intro X r hr N f ξ ha t
  rcases show t = s ∨ t = (!s) by cases s <;> cases t <;> simp with rfl|rfl
  · exact ha.mono (hr.2.trans ge) (le_mul_of_one_le_left hr.1 (by norm_num)) le_rfl
  · exact (ht X hr (ha.mono hr.2 le_rfl le_rfl)).mono hP le_rfl le_rfl

end Camp

variable {y : ℕ → S.QuakeShape} {v₀ v : Venue l y} {I : Type} [Fintype I] [DecidableEq I]
  {w : Viewlet l y I}

private def named (w : Viewlet l y I) (i : I) (j : S.clock.Panel) : w.shape.Panel :=
  ⟨i, (((y (w.slot i)).arr (w.side i)).panelEquiv.symm j)⟩

private lemma panel_sum (g : w.shape.Panel → ℝ) :
    ∑ j, g j = ∑ i, ∑ j, g (named w i j) := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ =>
    ((((y (w.slot i)).arr (w.side i)).panelEquiv.symm).sum_comp (fun j => g ⟨i,j⟩)).symm

omit [DecidableEq I] in
private lemma side_cost {Z : Finset ℕ} (hv : w.Views Z) (u m : Arrays S Z) :
    cost u m = ∑ i, ∑ j,
      (u (hv.index i) (w.side i) j * m (hv.index i) (w.side i) j +
      u (hv.index i) (!w.side i) j * m (hv.index i) (!w.side i) j) := by
  rw [cost, ← hv.index.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_add_distrib,Fintype.sum_bool]
  cases w.side i
  · exact add_comm ..
  · rfl

variable {A : Badges} {s : Schedule S.clock} {x : Badge → Chip} {R : Reserve}
    {weight : w.shape.Panel → ℝ} {V : (w.scene v₀).Strings → ℝ} {votes : Arrays S A.slots}
    (h : w.Matched v₀ s x R A (w.scene v₀) weight V)
    (hv : w.Views A.slots)
    (eq : votes = (fun k : A.slots => s.tolls x R A k))

private def posed (v : Venue l y) {Z : Finset ℕ} (k : Z) (a : v.Pose Z) := a.pair k

variable {a : (k : A.slots) → (t : Bool) → Canopy (lines (posed v k) t)}
    (ha : ∀ i, Cal (w.side i) b P (a (hv.index i)))

private def base (a : (k : A.slots) → (t : Bool) → Canopy (lines (posed v k) t)) : Camp v A.slots :=
  ⟨_,id,a⟩

include h eq

include ha in
private lemma arc [MatchAPI] (X : Sheet p) {f : X.Pt → v.Pose A.slots}
    (lab : ∀ z z', (f z).label = (f z').label)
    (off : ∀ z z', (f z).offset = (f z').offset)
    (u : (w.scene v).Path X.A) {N r} (hr : r ∈ Set.Icc 0 b) (hu : u.Harbor r N)
    (path : ∀ z, w.strings hv.mem (f z) = u.strings z) :
    ∃ ξ, (base a).Accent X P ((5:ℕ)*r) N f ξ ∧ ∀ z, cost votes (ξ z) = u.current weight z := by
  let ξ (z : X.Pt) : Arrays S A.slots :=
    fun k _ j => u.voltage (named w (hv.index.symm k) j) z
  refine ⟨ξ, ⟨lab, off, ?_⟩, fun z => ?_⟩
  · intro k t
    obtain ⟨i,rfl⟩ := hv.index.surjective k
    simp only [ξ,hv.index.symm_apply_apply]
    refine (ha i).trace hr ?_ t
    exact (ha i).plain.accent_path (i := i) .refl f u hu (fun z => by rw [← path]; rfl)
  rw [side_cost hv,Scene.Path.current,panel_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [ξ,hv.index.symm_apply_apply]
  rw [← add_mul]
  congr 1
  have m : weight (named w i j) = votes (hv.index i) true j + votes (hv.index i) false j :=
    eq.symm ▸ h.curve .refl i j
  rw [m]
  cases w.side i
  · exact add_comm ..
  · rfl

variable [SwapAPI] (toll : ∀ k : A.slots, (v₀.quake k).Toll c)
    (ht : ∀ k : A.slots, TagSynch (radius S c) (v₀.tag k) (v.tag k))
include toll ht

include ha in
private lemma shift {z : (w.scene v₀).Strings} {m}
    (hz : Scene.CrossNear (fun _ _ => radius S c) z (w.strings hv.mem m)) :
    cost votes ((base a).volt m) = V z := by
  let e i := (toll (hv.index i)).complete.unify (w.side i) (z i)
  have hi i : z i = (e i).string (w.side i) :=
    ((toll (hv.index i)).complete.unify_string (w.side i) (z i)).symm
  rw [h.shift .refl z e hi, side_cost hv]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : (v₀.quake _).vchg (e i) = (v.quake _).vchg (m.pair (hv.index i)) := by
    refine (toll _).vchg_synch (s := w.side i) (ht (hv.index i)) _ _ ?_
    rw [← hi]
    exact ⟨hz.lat i,hz.aux i⟩
  change _ * (a (hv.index i) (w.side i)).volt m j + _ *
    (a (hv.index i) (!w.side i)).volt m j = _
  rw [(ha i).plain.volt_zero, Pi.zero_apply, Pi.zero_apply, mul_zero, zero_add,
    (ha i).other, eq, delta]
  change _ = _ * (v₀.quake (hv.index i)).vchg (e i) j * _
  rw [he,mul_assoc]; rfl

private lemma tune [MatchAPI] (hb : 0 ≤ b) (hP : (5:ℕ) * max b c ≤ P) :
    Nonempty (Tuned (v := v) .refl hv V weight votes b P 5 (radius S c)) := by
  have tq (k : A.slots) : (v.quake k.val).Toll c :=
    (toll k).perturb rfl (lt_radius S (toll k).1) (ht k)
  choose a ha using fun k => exists_cal (tq k) (posed v k) (w.side (hv.index.symm k)) hb hP
  have hi i : Cal (w.side i) b P (a (hv.index i)) := by
    simpa using ha (hv.index i)
  exact ⟨base a,id, fun _ => rfl, (mul_le_mul_of_nonneg_left (le_max_left _ c) (by positivity)).trans hP,
    fun k => (ha k).good, fun e => shift h hv eq hi toll ht e, arc h hv eq hi⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Gale.Transit
end

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale.Transit
open FieldSetup.Scope.Quake

theorem prove_tuning [Exchange.SwapAPI] [Wall.MatchAPI] : TuningAPI := by
  constructor
  intro p F _ _ S l y v₀ A I _ _ w Q C s x R weight V h sees hv legal votes eq b hb
  cases sees
  choose c hc using fun k : A.slots => Open.toll (q := v₀.quake k) (legal _ k.property).orders
  obtain ⟨u,hu⟩ := (Set.finite_range c).bddAbove
  let t := max 0 u
  have t0 : 0 ≤ t := le_max_left ..
  have toll (k : A.slots) : (v₀.quake k).Toll t := by
    refine ⟨t0, (hc k).2.imp_right ?_⟩
    rintro ⟨i,j,hf,g,hg,hg'⟩
    exact ⟨i,j,hf,g,hg,hg'.trans ((hu (Set.mem_range_self k)).trans (le_max_right ..))⟩
  refine ⟨(5:ℕ) * max b t + 1, by positivity,5, by decide, radius S t, t0.trans_lt (lt_radius S t0), ?_⟩
  intro v C' sees ht
  cases sees
  exact tune h hv eq toll ht hb (le_add_of_nonneg_right zero_le_one)

end OAI.NumberTheory.Langlands.LatticeModifications.Gale.Transit
