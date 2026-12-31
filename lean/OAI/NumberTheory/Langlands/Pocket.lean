module

public import OAI.NumberTheory.Langlands.Stripe
public import OAI.NumberTheory.Langlands.Traffic
import OAI.NumberTheory.Langlands.PagesOverlap
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
public import OAI.NumberTheory.Langlands.Book.Book

/-!
# Hiding a coordinate by an arbitrary section

If `read : Ω → R` is additive with (possibly nonadditive) section `showData`,
then the word splits as a product: the read token and a word with token erased.
We use the negative flag for that hidden token; its definition only needs the
zero-score partition, which records the erased word.
-/

@[expose] public section

noncomputable section

open OAI.Combinatorics.Langlands

namespace OAI.NumberTheory.Langlands

variable (Ω R : Type) [AddCommGroup Ω] [AddCommGroup R]

structure Pocket where
  read : Ω →+ R
  showData : R → Ω
  section_data : ∀ t, read (showData t) = t

namespace Pocket

variable {Ω R} (p : Pocket Ω R)

/-- Erased word. -/
def erase (x : Ω) : Ω := x - p.showData (p.read x)

@[simp] lemma read_erase (x : Ω) : p.read (p.erase x) = 0 := by
  rw [erase, map_sub, section_data, sub_self]

def split : Ω ≃ R × p.read.ker where
  toFun x := (p.read x, ⟨p.erase x, p.read_erase x⟩)
  invFun z := z.2.val + p.showData z.1
  left_inv x := sub_add_cancel _ _
  right_inv := by
    rintro ⟨t, x, (hx : p.read x = 0)⟩
    have h : p.read (x + p.showData t) = t := by rw [map_add, hx, section_data, zero_add]
    refine Prod.ext h (Subtype.ext ?_)
    change p.erase (x + p.showData t) = x
    rw [erase, h, add_sub_cancel_right]

/-- Read the erased word. -/
def peek : Reading Ω := (Equip.prod_snd.comp (.equiv p.split)).read

lemma peek_same (x y : Ω) : p.peek.part.same x y ↔ p.erase x = p.erase y :=
  Subtype.ext_iff

/-- Any reading unchanged under hidden translations records less than peek. -/
lemma le_peek (r : Reading Ω) (h : ∀ x t, r.part.same x (x + p.showData t)) :
    r ≤ p.peek := by
  rw [Reading.le_def, Partn.le_def]
  intro x y hxy
  rw [peek_same] at hxy
  have a z : r.part.same (p.erase z) z := by
    simpa [erase] using h (p.erase z) (p.read z)
  exact (a x).symm.trans (hxy.symm ▸ (a y))

variable [Finite Ω]

def token : BookPoint Ω := p.peek.negPoint

variable [Finite R]

set_option backward.isDefEq.respectTransparency.types false in
omit [Finite Ω] [Finite R] in
lemma peek_split : p.peek = ((⊥ : Reading R).prod ⊤).comap p.split := by
  ext x y
  change _ ↔ (((⊥ : Reading R).prod ⊤).part.same (p.split x) (p.split y))
  simp [peek_same, split]

lemma token_split :
    p.token = ((BookPoint.const (-1)).prod 0).comap p.split := by
  rw [token, peek_split, Reading.negPoint_comap, Reading.negPoint_prod]
  simp

lemma energy_token : p.token.energy = Real.log (Nat.card R) := by
  rw [token_split, BookPoint.energy_comap, BookPoint.energy_prod]
  simp
  rw [← (Page.one R).point_const, Page.energy_point]
  change (Page.one R).dot (-1) (-1) = _
  rw [Page.dot_neg_left, Page.dot_neg_right, neg_neg, Page.dot_one_one]

end Pocket

end OAI.NumberTheory.Langlands

/-!
## Traffic costs of few changes -/

namespace OAI.NumberTheory.Langlands.Equip

variable {Ω A : Type} [Finite Ω] [Nonempty Ω] [AddCommGroup A]
variable {f g : Ω → A} (hf : Equip f) (hg : Equip g)

lemma traffic_delta : hf.read.traffic hg.read ≤ logSize (Set.range fun x => f x - g x) := by
  obtain ⟨x, hx⟩ := hf.read.exists_traffic hg.read
  rw [hx]
  let ψ : hg.read.part.Label → A := Quotient.lift g (fun _ _ h => h)
  refine logSize_le_of_injOn (fun y => f x - ψ y) ?_ ?_ (Set.finite_range _)
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, congrArg (· - g z) ((hf.read_same x z).mp hz).symm⟩
  · rintro _ ⟨y, _, rfl⟩ _ ⟨z, _, rfl⟩ e
    exact Quotient.sound (sub_right_inj.mp e)

lemma toll_delta : hf.read.toll hg.read ≤ 2 * logSize (Set.range fun x => f x - g x) := by
  rw [two_mul]
  refine add_le_add (hf.traffic_delta hg) ((hg.traffic_delta hf).trans ?_)
  refine logSize_le_of_injOn Neg.neg ?_ neg_injective.injOn (Set.finite_range _)
  rintro _ ⟨x, rfl⟩
  exact ⟨x, (neg_sub ..).symm⟩

end OAI.NumberTheory.Langlands.Equip

/-!
## Spending the hidden token

Adding the token (negative reading on the pocket coordinate) to an
additive positive reading that reveals it leaves the same reading on
the erased word. We will use this calculation in a norm bound by
staircase displacement; it is purely a page calculation.
-/

namespace OAI.NumberTheory.Langlands.Pocket

variable {Ω R : Type} [AddCommGroup Ω] [AddCommGroup R] (p : Pocket Ω R)

variable {A : Type} [AddCommGroup A] (f : Ω →+ A)

/-- The reading `f` on erased words, without the token. -/
def onKer : Reading p.read.ker :=
  Reading.coset (f.comp p.read.ker.subtype).ker

lemma onKer_same (x y : p.read.ker) :
    (p.onKer f).part.same x y ↔ f x = f y := by
  simp [onKer, Reading.coset_same, AddMonoidHom.mem_ker, sub_eq_zero]

lemma read_split (h : f.ker ≤ p.read.ker) {r : Reading Ω}
    (hr : ∀ x y, r.part.same x y ↔ f x = f y) :
    r = ((⊤ : Reading R).prod (p.onKer f)).comap p.split := by
  ext x y
  change _ ↔ (((⊤ : Reading R).prod (p.onKer f)).part.same (p.split x) (p.split y))
  simp only [hr, Reading.part_prod, Reading.part_top, Partn.same_prod, Partn.same_top, onKer_same]
  change _ ↔ p.read x = p.read y ∧ f (p.erase x) = f (p.erase y)
  simp only [erase, map_sub]
  refine ⟨fun he ↦ ?_, fun ⟨he, ha⟩ ↦ ?_⟩
  · have ha := h (show x - y ∈ f.ker by simp [AddMonoidHom.mem_ker, he])
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at ha
    exact ⟨ha, by rw [ha, he]⟩
  · simpa only [he, sub_left_inj] using ha

set_option backward.isDefEq.respectTransparency.types false in
lemma erase_split {s : Reading Ω}
    (hs : ∀ x y, s.part.same x y ↔ f (p.erase x) = f (p.erase y)) :
    s = ((⊥ : Reading R).prod (p.onKer f)).comap p.split := by
  ext x y
  change _ ↔ (((⊥ : Reading R).prod (p.onKer f)).part.same (p.split x) (p.split y))
  simp [hs, split, onKer_same]

variable [Finite Ω] {X : Type*} [MetricSpace X] [Zero X]
variable [CAT0Cone X] (B : Book Ω X)

lemma pairing_token_pos {s : Reading Ω} (h : s ≤ p.peek) :
    pairing (B p.token) (B s.point) = 0 := by
  rw [token, B.pairing_negPoint, pairing_comm, B.pairing_of_le h, sub_self]

variable [Finite R]

lemma pairing_token_neg {s : Reading Ω} (h : s ≤ p.peek) :
    pairing (B p.token) (B s.negPoint) = B.rate * Real.log (Nat.card R) := by
  rw [token, B.pairing_negPoint₂, ← token, p.pairing_token_pos B h, zero_add,
    ← Reading.energy_negPoint', ← token, energy_token]

omit [CAT0Cone X] in
lemma pairing_token_free_neg (h : f.ker ≤ p.read.ker) {r : Reading Ω}
    (hr : ∀ x y, r.part.same x y ↔ f x = f y) :
    pairing (B p.token) (B r.negPoint) = 0 := by
  rw [token_split, p.read_split f h hr, Reading.negPoint_comap, Reading.negPoint_prod,
      Reading.negPoint_top]
  exact (B.relabel p.split).pairing_left_right ..

omit [AddCommGroup R] [Finite R] in
private lemma product_sector {S : Type} (C : Book (R × S) X) (z : BookPoint S) :
    coneAdd (C ((BookPoint.const (-1)).prod 0)) (C ((BookPoint.const 1).prod z)) =
      C ((0 : BookPoint R).prod z) := by
  obtain ⟨ι, _, q, x, rfl⟩ := z.exists_page
  let q' := Page.one R
  rw [← q'.point_const, ← q.point_zero, ← q'.point_const, ← q'.point_zero]
  simp only [← Page.point_prod, ← C.map_point_add]
  congr 2
  ext (_|_) <;> simp

lemma spend (h : f.ker ≤ p.read.ker) {r s : Reading Ω}
    (hr : ∀ x y, r.part.same x y ↔ f x = f y)
    (hs : ∀ x y, s.part.same x y ↔ f (p.erase x) = f (p.erase y)) :
    coneAdd (B p.token) (B r.point) = B s.point := by
  rw [token_split, p.read_split f h hr, Reading.point_comap, Reading.point_prod,
      Reading.point_top, p.erase_split f hs, Reading.point_comap, Reading.point_prod,
      Reading.point_bot]
  exact product_sector (B.relabel p.split) _

end OAI.NumberTheory.Langlands.Pocket

/-!
## Stripe lemma for a hidden token

When a stripe records a vector of words and each new token changes that
vector along a column, spending the token leaves the quotient by that
column. This is precisely the positive `coHyp` reading consumed by the
stripe staircase norm comparison.

Here we need one replica only.
-/

namespace OAI.NumberTheory.Langlands.Pocket

variable {Ω R ι : Type} [AddCommGroup Ω] [CommRing R] (p : Pocket Ω R)
variable (f : Ω →+ (ι → R)) (v : ι → R)

variable (hv : ∀ t, f (p.showData t) = t • v) (h : f.ker ≤ p.read.ker)
include h hv

lemma erase_eq_iff (x y : Ω) :
    f (p.erase x) = f (p.erase y) ↔ ∃ t : R, f x - f y = t • v := by
  simp only [erase, map_sub, hv]
  rw [sub_eq_sub_iff_sub_eq_sub, ← sub_smul]
  refine ⟨fun he ↦ ⟨_, he⟩, ?_⟩
  rintro ⟨t, ht⟩
  have he := h (show x - y - p.showData t ∈ f.ker by
    rw [AddMonoidHom.mem_ker, map_sub, map_sub, hv, sub_eq_zero, ht])
  rw [AddMonoidHom.mem_ker, map_sub, map_sub, section_data, sub_eq_zero] at he
  exact he.symm ▸ ht

variable [Finite Ω] [Finite R] [Fintype ι]
variable {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X] (B : Book Ω X)

lemma spend_stripe (s : Stripe Ω (Unit → ι → R)) (h0 : s.base = ⊥)
    (hs : ∀ x, s.x x () = f x) :
    coneAdd (B p.token) (B s.full.point) = B (s.coHyp v).point := by
  refine p.spend f B h ?_ ?_
  · intro x y
    rw [Stripe.full_same, h0, funext_iff]
    simp [hs]
  · intro x y
    rw [Stripe.coHyp_same, h0, p.erase_eq_iff f v hv h]
    simp [hs]

end OAI.NumberTheory.Langlands.Pocket

/-!
## Cost of changing a reading by erasure
-/

namespace OAI.NumberTheory.Langlands.Pocket

variable {Ω R : Type} [AddCommGroup Ω] [AddCommGroup R] (p : Pocket Ω R)

lemma erase_add (x y : Ω) (hy : y ∈ p.read.ker) : p.erase (x + y) = p.erase x + y := by
  rw [AddMonoidHom.mem_ker] at hy
  rw [erase, erase, map_add, hy, add_zero]
  abel

variable [Finite Ω] [Finite R] {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X]
variable {B : Book Ω X} {A : Type} [AddCommGroup A]

lemma pairing_erase_bound (hB : B.Sparse) {f : Ω → A} (hf : Equip f)
    (he : Equip (f ∘ p.erase)) {D : ℝ} (hc : logSize (Set.range (f - f ∘ p.erase)) ≤ D) :
    (pairing (B p.token) (B hf.read.point)) ^ 2 ≤
      B.rate ^ 2 * (200 * (1 + 2 * D) * Real.log (Nat.card R)) := by
  let x := B hf.read.point
  let y := B he.read.point
  let z := B p.token
  have hy : he.read ≤ p.peek := by
    intro a b h
    exact congrArg f ((p.peek_same a b).mp h)
  have hy' : pairing y z = 0 := (pairing_comm ..).trans (p.pairing_token_pos B hy)
  have hx : |pairing z x| ≤ dist x y * dist z 0 := by
    simpa only [pairing_comm z x, hy', sub_zero] using abs_pairing_sub_le x y z
  have hc' : hf.read.toll he.read ≤ 2 * D :=
    (hf.toll_delta he).trans (mul_le_mul_of_nonneg_left hc (by norm_num))
  have hd : dist x y ^ 2 ≤ 200 * B.rate * (1 + 2 * D) :=
    (hB ..).trans <| mul_le_mul_of_nonneg_left (by gcongr)
      (mul_nonneg (by norm_num) B.rate_nonneg)
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) hx 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans_eq ?_
  rw [show z = B p.token from rfl, B.dist_zero_sq, energy_token]
  ring

end OAI.NumberTheory.Langlands.Pocket
