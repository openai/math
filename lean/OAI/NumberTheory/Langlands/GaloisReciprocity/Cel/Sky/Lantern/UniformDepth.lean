module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Lantern.Postulates

/-! MS Uniform Duration: iterative confinement.

Confinement of the intersection says it lies below base slot plus low,
and therefore equals base slot plus the part of the intersection
below low. Length can then be read off in the shorter layer.
 -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup ArithmeticIntersections.Packet Elementary

namespace Lantern

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]
  {S : RankPP Mat} {d : ℝ} {l : Label K C} {W : Wire K ℤ S d} {t : ℤ} {V : ℝ → S.Window}
  {e A : Amp} {I : Finset ℤ} {J : Links C} {F : Palette l} {s : Segment e}


lemma dif_bounds (a b : Level A) : 0 ≤ dif a b ∧ dif a b ≤ A.val :=
  ⟨le_max_right _ _, max_le ((sub_le_self _ b.property.1).trans a.property.2) A.pos.le⟩

namespace Reading
variable (r : Reading W t V J F A I s)
  {x y : I → Level A}

def slot (r : Reading W t V J F A I s) (H : ℝ) (x : I → Level A) :=
  r.sp H (panel W t s x)

def Pins (u : ℝ) (x y : I → Level A) : Prop :=
  ∀ H, u ≤ H → r.slot H x ⊓ r.slot H y ≤ r.slot H (x ⊓ y) ⊔ r.low H u

lemma pins_symm {u} (p : r.Pins u x y) : r.Pins u y x := by
  intro H h
  rw [inf_comm, inf_comm y]; exact p H h

lemma pins_easy (h : x ≤ y) (u) : r.Pins u x y := by
  intro H _
  rw [inf_eq_left.mpr h]
  exact inf_le_left.trans le_sup_left

private lemma bottom_iff {U : Room} {A B : U.U} (h : B ≤ A) (L : U.U) :
    A ≤ B ⊔ L ↔ rk A - rk B = rk (A ⊓ L) - rk (B ⊓ L) := by
  have hb : B ⊔ L ≤ A ⊔ L := sup_le_sup h le_rfl
  have i := rk_sup_add_rk_inf A L
  have j := rk_sup_add_rk_inf B L
  constructor
  · intro t
    rw [← hb.antisymm (sup_le t le_sup_right)] at i
    linarith
  · intro t
    rw [eq_of_le_of_rk_ge hb (by linarith)]
    exact le_sup_left

private lemma top_pull {U : Room} {A B L : U.U} (h : B ≤ A)
    (e : rk A - rk B = rk (A ⊔ L) - rk (B ⊔ L)) :
    A ⊓ (B ⊔ L) ≤ B := by
  have i := rk_sup_add_rk_inf A (B ⊔ L)
  rw [← sup_assoc, sup_eq_left.mpr h] at i
  exact (eq_of_le_of_rk_ge (le_inf h le_sup_left) (by linarith)).ge

private lemma parcel {U : Room} {X W Z Y : U.U} (wx : W ≤ X) (wz : W ≤ Z) (yz : Y ≤ Z)
    (incl : X ⊓ Z ≤ W ⊔ Y) :
    rk (X ⊓ Y) = rk (X ⊓ Z) - rk W + rk (W ⊓ Y) := by
  have e : W ⊔ Y ⊓ X = X ⊓ Z := by
    refine le_antisymm (sup_le (le_inf wx wz) (le_inf inf_le_right (inf_le_left.trans yz))) ?_
    rw [← sup_inf_assoc_of_le _ wx]
    exact le_inf incl inf_le_left
  have i := rk_sup_add_rk_inf W (Y ⊓ X)
  rw [e, inf_comm Y X, ← inf_assoc W, inf_eq_left.mpr wx] at i
  linarith

/-- Kernel length. -/
def k (H) (x y : I → Level A) :=
  rk (r.slot H x ⊓ r.slot H y) - rk (r.slot H (x ⊓ y))

structure Volumes : Prop where
  mono {H} : 0 ≤ H → Monotone (r.slot H)
  balance {H} : 0 ≤ H → ∀ x y,
    rk (r.slot H (x ⊔ y)) + rk (r.slot H (x ⊓ y)) = rk (r.slot H x) + rk (r.slot H y)

variable (m : r.Volumes)

include m

/-- Confinement through low u is equivalent to kernel length unchanged from duration u. -/
lemma confined {u H} (hu : 0 ≤ u) (hH : u ≤ H) (x y : I → Level A) :
    r.slot H x ⊓ r.slot H y ≤ r.slot H (x ⊓ y) ⊔ r.low H u ↔
    r.k H x y = r.k u x y := by
  have n := m.mono (hu.trans hH)
  obtain ⟨g,f,_⟩ := r.lower hu hH
  have e := g.rk (g.meet (f (panel W t s x)) (f (panel W t s y)))
  rw [inf_inf_inf_comm, inf_idem] at e
  rw [bottom_iff (le_inf (n inf_le_left) (n inf_le_right))]
  unfold slot
  rw [e, g.rk (f _), add_zero, add_zero]
  rfl

lemma pins_later {u v} (hu : 0 ≤ u) (hv : u ≤ v) (p : r.Pins u x y) : r.Pins v x y := by
  have e (H) (hH : u ≤ H) := (r.confined m hu hH x y).mp (p _ hH)
  intro H hH
  rw [r.confined m (hu.trans hv) hH, e H (hv.trans hH), e v hv]

lemma k_stable {u H} (hu : 0 ≤ u) (hH : u ≤ H) (p : r.Pins u x y) :
    r.k H x y = r.k u x y :=
  (r.confined m hu hH x y).mp (p H hH)

/-- View kernel length equally as gap of specialized sum in its slot. -/
lemma defect {H} (hH : 0 ≤ H) (x y) :
    r.k H x y = rk (r.slot H (x ⊔ y)) - rk (r.slot H x ⊔ r.slot H y) := by
  unfold k
  linarith [rk_sup_add_rk_inf (r.slot H x) (r.slot H y), m.balance hH x y]

omit m in
private lemma sup_shift {X Y : Room} {b} (g : Lens X Y b) {x y u v}
    (a : g.hit x u) (c : g.hit y v) : rk (x ⊔ y) = rk (u ⊔ v) + b := by
  linarith [g.rk a, g.rk c, g.rk (g.meet a c), rk_sup_add_rk_inf x y, rk_sup_add_rk_inf u v]

/-- If removing the low period a does not change k then projecting off low is injective
on the sum gap. -/
lemma injects {a H} (ha : 0 ≤ a) (hH : a ≤ H) (e : r.k H x y = r.k (H-a) x y) :
    r.slot H (x ⊔ y) ⊓ (r.slot H x ⊔ r.slot H y ⊔ r.low H a) ≤ r.slot H x ⊔ r.slot H y := by
  have ah := ha.trans hH
  have hh := sub_nonneg.mpr hH
  obtain ⟨g,f,_⟩ := r.upper ha hh (add_sub_cancel _ H)
  apply top_pull (sup_le (m.mono ah le_sup_left) (m.mono ah le_sup_right))
  have i := sup_shift g (f (panel W t s x)) (f (panel W t s y))
  rw [sup_sup_sup_comm, sup_idem] at i
  rw [← r.defect m ah, e, r.defect m hh]
  unfold slot
  rw [g.rk (f _), i, add_sub_add_right_eq_sub]

/-- Split the positive increment at `x ⊓ z`. No need for coherence between
different duration cuts. At any duration ≥ a+b, in the factorization
via the split, each kernel is already stable. The gap for the b factor
is detectable above a; the kernel for the a factor is confined below a.
Thus that kernel lifts, giving additivity. -/
lemma pins_split {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {z : I → Level A}
    (arr : (x ⊓ z) ⊔ y = z) (p : r.Pins a x z) (q : r.Pins b (x ⊓ z) y) :
    r.Pins (a+b) x y := by
  have yz : y ≤ z := le_sup_right.trans arr.le
  have add (H) (hH : a+b ≤ H) : r.k H x y = r.k a x z + r.k b (x ⊓ z) y := by
    have ah : a ≤ H := by linarith
    have n := m.mono (ha.trans ah)
    have ka := r.k_stable m ha ah p
    have kb := r.k_stable m hb (show b ≤ H by linarith) q
    have kd := r.k_stable m hb (show b ≤ H-a by linarith) q
    have i := r.injects m ha ah (kb.trans kd.symm)
    rw [arr] at i
    have incl := le_trans (le_inf inf_le_right
      ((p H ah).trans (sup_le_sup le_sup_left le_rfl))) i
    rw [← ka, ← kb]
    unfold k
    rw [parcel (n inf_le_left) (n inf_le_right) (n yz) incl, inf_assoc x z y,
      inf_eq_right.mpr yz]
    ring
  intro H hH
  rw [r.confined m (add_nonneg ha hb) hH, add H hH, add _ le_rfl]

/-- Iterate over legs in the positive increment. -/
lemma accumulate (pos neg : Finset I) {c : ℝ} (hc : 0 ≤ c)
    (one : ∀ i ∈ pos, ∀ x y : I → Level A,
      Spots i x y → (∀ k ∉ neg, y k ≤ x k) → r.Pins c x y)
    (px : ∀ k ∉ pos, x k ≤ y k) (py : ∀ k ∉ neg, y k ≤ x k) :
    r.Pins (pos.card*c) x y := by
  induction pos using Finset.induction_on generalizing x y with
  | empty => exact r.pins_easy (fun k => px k (by simp)) _
  | @insert i pos hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    let z := fun k => if k = i then y k else y k ⊔ x k
    have yz : y ≤ z := fun k => by dsimp [z]; split; exact le_rfl; exact le_sup_left
    have arr : (x ⊓ z) ⊔ y = z := by
      apply le_antisymm (sup_le inf_le_right yz)
      rw [sup_inf_right]
      refine le_inf (fun k => ?_) le_sup_left
      dsimp [z]; split
      · exact le_sup_right
      exact le_of_eq (sup_comm _ _)
    apply r.pins_split m hc (by positivity) arr
    · apply one i (Finset.mem_insert_self _ _)
      · intro k hk; rw [show z k = _ from ite_eq_right hk]; exact le_sup_right
      · intro k hk
        dsimp [z]; split
        · exact py k hk
        exact sup_le (py k hk) le_rfl
    · apply ih (fun j hj => one j (Finset.mem_insert_of_mem hj))
      · intro k hk
        rw [Pi.inf_apply]
        by_cases h : k = i
        · simp [z,h]
        exact inf_le_left.trans (px k (by simp [hk,h]))
      · intro k hk; exact le_inf (py k hk) (yz k)

lemma pins_all {c : ℝ} (hc : 0 ≤ c)
    (maxc : ∀ i j : I, (A.val + A.val) * contact e i j s.b ≤ c) (x y : I → Level A) :
    r.Pins (I.card * (I.card * c)) x y := by
  have card : (Finset.univ : Finset I).card = I.card := by simp
  -- rewrite as finite univ count
  rw [← card]
  apply r.accumulate m Finset.univ Finset.univ (by positivity) _ (by simp) (by simp)
  intro i _ a b pos _
  apply r.pins_symm
  apply r.accumulate m Finset.univ {i} hc _ (by simp) (by simpa [Spots] using pos)
  intro j _ a b pos neg
  have ng : Spots i b a := by simpa [Spots] using neg
  by_cases eqi : j = i
  · subst j
    rcases le_total (a i) (b i) with h | h
    · exact r.pins_easy (fun k => by by_cases g : k = i; exact g ▸ h; exact pos k g) _
    · exact r.pins_symm (r.pins_easy (fun k => by by_cases g : k = i; exact g ▸ h; exact ng k g) _)
  have posc : 0 ≤ contact e j i s.b := (mul_pos e.pos (Real.exp_pos _)).le
  let u := (dif (a j) (b j) + dif (b i) (a i)) * contact e j i s.b
  have hu : 0 ≤ u := mul_nonneg (add_nonneg (dif_bounds ..).1 (dif_bounds ..).1) posc
  have uc : u ≤ c := (mul_le_mul_of_nonneg_right
    (add_le_add (dif_bounds ..).2 (dif_bounds ..).2) posc).trans (maxc j i)
  apply r.pins_later m hu uc
  intro H h
  rw [← min_eq_right h]; exact (r.pair (hu.trans h) j i eqi a b pos ng).2

lemma excess_exact (ap : Aperture W t V e A I)
    {c : ℝ} (hc : 0 ≤ c) (maxc : ∀ i j : I, (A.val + A.val) * contact e i j s.b ≤ c)
    (x y : I → Level A) {H} (hH : I.card * (I.card * c) ≤ H) :
    rk (r.slot H x ⊓ r.slot H y) = rk (r.slot H (x ⊓ y)) +
      clash (fun i j : I => charge s i j) x y := by
  obtain ⟨L,hL,el⟩ := ((eventually_ge_atTop H).and
    (ap Unit (fun _ => s) (by intro i j ne; exact (ne (Subsingleton.elim ..)).elim)
      (fun _ => x) (fun _ => y))).exists
  have pin := r.pins_all m hc maxc x y
  have u : 0 ≤ (I.card : ℝ) * (I.card * c) := by positivity
  have hp := (u.trans hH).trans hL
  simp only [Pi.inf_apply, Fintype.sum_unique] at el
  rw [← r.size hp, ← r.size hp, inf_idem] at el
  rw [add_comm, ← sub_eq_iff_eq_add]
  change r.k H x y = _
  rw [r.k_stable m u hH pin, ← r.k_stable m u (hH.trans hL) pin]
  rw [k, sub_eq_iff_eq_add, add_comm]
  exact el

end Reading
end Lantern
end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
