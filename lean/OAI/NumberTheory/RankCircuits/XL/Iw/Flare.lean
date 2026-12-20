module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Spark
public import OAI.NumberTheory.RankCircuits.XL.Iw.Pack
public import OAI.NumberTheory.RankCircuits.XL.Iw.Dice
public import Mathlib.Algebra.Order.Group.PiLex

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}

variable [Fintype ι] [DecidableEq ι]

/-- A graded lex key on multisets. -/
def beacon (a : Multiset ι) : Lex (Fin (Fintype.card ι + 1) → ℕ) :=
  toLex (Fin.cons a.card (fun k => a.count ((Fintype.equivFin ι).symm k)))

lemma beacon_add (a b : Multiset ι) : beacon (a+b) = beacon a + beacon b := by
  apply ofLex.injective
  funext i
  change ofLex (beacon _) i = ofLex (beacon a) i + ofLex (beacon b) i
  cases i using Fin.cases <;> simp [beacon]

lemma beacon_inj : Function.Injective (beacon (ι := ι)) := by
  intro a b e
  apply Multiset.ext'
  intro i
  simpa [beacon] using congrFun (congrArg ofLex e) ((Fintype.equivFin ι i).succ)

lemma beacon_lt {a b : Multiset ι} (h : a.card < b.card) : beacon a < beacon b := by
  exact ⟨0, fun i hi => False.elim ((Fin.zero_le i).not_gt hi), by simpa [beacon]⟩

lemma card_beacon {a b : Multiset ι} (h : beacon a ≤ beacon b) : a.card ≤ b.card :=
  le_of_not_gt fun h' => h.not_gt (beacon_lt h')

variable {a b c : Multiset (Option ι)}

/-- Find x detected, minimizing its highest nonzero ink symbol. -/
lemma crest (gr : Grade D) (xm : x ∈ M) (hx : Cool D d x) (ne : f x ≠ 0) :
    ∃ a : Multiset (Option ι), a.card < d ∧
      (∃ y ∈ M, Cool D (a.card+1) y ∧ f y ≠ 0 ∧
        ∀ b, beacon a < beacon b → ink D b y = 0) ∧
      ∀ z ∈ M, Cool D d z → (∀ b, beacon a ≤ beacon b → ink D b z = 0) → f z = 0 := by
  classical
  let s := (Finset.range d).biUnion fun k => (palette_finite (ι := Option ι) k).toFinset
  have hs (a) : a ∈ s ↔ a.card < d := by simp [s]
  let P (a : Multiset (Option ι)) := ∃ y ∈ M, Cool D d y ∧ f y ≠ 0 ∧
    ∀ b : Multiset (Option ι), beacon a < beacon b → ink D b y = 0
  have peak (y) (ym : y ∈ M) (hy : Cool D d y) (yn : f y ≠ 0) :
      ∃ a ∈ s.filter P, ink D a y ≠ 0 := by
    have nz : ink D 0 y ≠ 0 := by
      rw [ink_zero, End.one_apply]
      exact fun e => yn (by rw [e, map_zero])
    have mem (a) (ha : ink D a y ≠ 0) : a ∈ s.filter (fun b => ink D b y ≠ 0) :=
      Finset.mem_filter.mpr ⟨(hs a).mpr (lt_of_not_ge fun h => ha (hy.blank a h)), ha⟩
    obtain ⟨a, ha, top⟩ := (s.filter (fun b => ink D b y ≠ 0)).exists_max_image beacon
      ⟨0, mem 0 nz⟩
    obtain ⟨ha, nz⟩ := Finset.mem_filter.mp ha
    refine ⟨a, Finset.mem_filter.mpr ⟨ha, y, ym, hy, yn, ?_⟩, nz⟩
    intro b hb
    by_contra bn
    exact hb.not_ge (top b (mem b bn))
  obtain ⟨_, w, -⟩ := peak x xm hx ne
  obtain ⟨a, ha, low⟩ := (s.filter P).exists_min_image beacon ⟨_, w⟩
  obtain ⟨ha, y, ym, hy, yn, ht⟩ := Finset.mem_filter.mp ha
  refine ⟨a, (hs _).mp ha, ⟨y, ym, ?_, yn, ht⟩, ?_⟩
  · exact gr.descend ⟨d, hy⟩ (fun b hb _ => ht b (beacon_lt hb))
  · intro z zm hz vanish
    by_contra zn
    obtain ⟨b, hb, nz⟩ := peak z zm hz zn
    exact nz (vanish b (low b hb))

lemma Spark.high (hx : Spark D a x) (h : beacon a < beacon b) : ink D b x = 0 := by
  rcases (card_beacon h.le).eq_or_lt with e|e
  · exact hx.other e.symm (by rintro rfl; exact lt_irrefl _ h)
  · exact hx.cool.blank b e

/-- Above any detected vector, build one triangularly detected at any position. -/
lemma Fire.flash (fire : Fire D n M) (gr : Grade D) (holds : Holds D M)
    (cf : ∀ i, Commute f (D i))
    (xm : x ∈ M) (hx : Cool D d x) (ne : f x ≠ 0)
    (b : Multiset (Option ι)) (hb : d + b.card ≤ n) :
    ∃ y ∈ M, Cool D (d+b.card) y ∧ ink D b (f y) ≠ 0 ∧
      ∀ c, beacon b < beacon c → ink D c (f y) = 0 := by
  obtain ⟨a, ad, ⟨z, zm, hz, zn, ztop⟩, low⟩ := crest gr xm hx ne
  obtain ⟨y, ym, hy, e⟩ := fire (a+b) (by rw [Multiset.card_add]; omega)
    (ink D a z) (holds.tint zm a) ((hz.tint a).mono (by omega))
  have yc := hy.cool
  rw [Multiset.card_add] at yc
  refine ⟨y, ym, yc.mono (by omega), ?_, ?_⟩
  · have kill : f (z - ink D b y) = 0 := by
      apply low _ (M.sub_mem zm (holds.tint ym b)) ((hz.mono ad).sub ((yc.tint b).mono (by omega)))
      intro j hj
      rw [map_sub, gr.fuse yc j b (by have := card_beacon hj; omega), sub_eq_zero]
      rcases hj.eq_or_lt with he|hlt
      · rw [← beacon_inj he, e]
      rw [ztop j hlt]
      exact (hy.high (by rw [beacon_add, beacon_add]; exact add_lt_add_of_lt_of_le hlt le_rfl)).symm
    rw [map_sub, sub_eq_zero] at kill
    rwa [commutes_ink cf, ← kill]
  · intro c hc
    rw [commutes_ink cf]
    have bc := card_beacon hc.le
    apply low _ (holds.tint ym c) ((yc.tint c).mono (by omega))
    intro j hj
    rw [gr.fuse yc j c (by have := card_beacon hj; omega)]
    exact hy.high (by rw [beacon_add, beacon_add]; exact add_lt_add_of_le_of_lt hj hc)

lemma Fire.flare (fire : Fire D n M) (gr : Grade D) (holds : Holds D M)
    (cf : ∀ i, Commute f (D i))
    (xm : x ∈ M) (hx : Cool D d x) (ne : f x ≠ 0)
    (t r : ℕ) (hr : Fintype.card (Option ι) = r) (budget : d + r*t ≤ n) :
    ∃ s : Finset H, p.val ^ (t ^ r) ≤ s.card ∧
      ∀ y ∈ s, ∃ z ∈ M, Cool D (d+r*t) z ∧ f z = y := by
  let B := (M ⊓ chill D (d+r*t)).map f
  let j (i : Option ι → Fin t) := pack (fun k => (i k).val)
  obtain ⟨s, hs, mem⟩ := dice (M := B) (fun i => beacon (j i)) (fun i => ink D (j i)) (by
    intro i
    have size : (j i).card ≤ r*t := by
      unfold j
      rw [card_pack]
      calc
        _ ≤ ∑ _k : Option ι, t := Finset.sum_le_sum fun k _ => (i k).isLt.le
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, hr, smul_eq_mul]
    obtain ⟨y, ym, hy, yn, yt⟩ := fire.flash gr holds cf xm hx ne (j i) (by omega)
    refine ⟨f y, ⟨y, ⟨ym, hy.mono (by omega)⟩, rfl⟩, yn, fun k hk hne => yt _ (hk.lt_of_ne ?_)⟩
    intro e
    exact hne (funext fun a => Fin.ext (congrFun (pack_injective (beacon_inj e)) a)))
  rw [Fintype.card_fun, Fintype.card_fin, hr] at hs
  refine ⟨s, hs.ge, fun y hy => ?_⟩
  obtain ⟨z, ⟨zm, hz⟩, rfl⟩ := mem y hy
  exact ⟨z, zm, hz, rfl⟩

end OAI.NumberTheory.RankCircuits.XL.Iw
