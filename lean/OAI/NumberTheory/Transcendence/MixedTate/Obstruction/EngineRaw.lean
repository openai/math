module

public import OAI.NumberTheory.Transcendence.MixedTate.Obstruction.EngineSpec
public import OAI.NumberTheory.Transcendence.Tensor.Price.Width

/-! # Raw coordinates for transfer

A raw entry has:
* a sign (one of the two layouts);
* powered target index;
* hidden index: powered input entry and powered station bits at midpoint.

`encode` packs both tensors and the readout matrices into this one
format of controlled size. Later we apply a linear transformation
incorporating much larger auxiliary wires; for transfer we will only
pay for raw size.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor Real
open scoped Classical

namespace OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Engine.Scene

variable (c : Scene)

lemma num {x : ℝ} (hx : x ≤ 10^8) : x ≤ c.N := hx.trans c.big

lemma one : 1 ≤ c.N := c.num (by norm_num)

lemma pos : 0 < c.N := zero_lt_one.trans_le c.one

lemma pmono {i j : ℕ} (h : i ≤ j) : c.N ^ i ≤ c.N ^ j :=
  pow_le_pow_right₀ c.one h

lemma num_pow {x : ℝ} {i : ℕ} (hx : x ≤ 10^8) (hi : 1 ≤ i) : x ≤ c.N ^ i :=
  (c.num hx).trans (by simpa using c.pmono hi)

lemma absorb {x : ℝ} {i j : ℕ} (hx : x ≤ 10^8) (h : i < j) :
    x * c.N ^ i ≤ c.N ^ j := by
  calc
    _ ≤ c.N * c.N ^ i :=
      mul_le_mul_of_nonneg_right (c.num hx) (pow_nonneg c.pos.le _)
    _ ≤ _ := by simpa [pow_succ'] using c.pmono (show i+1 ≤ j from h)

def p : ℕ := c.U ^ 30
lemma cast_p : (c.p : ℝ) = c.N ^ 30 := Nat.cast_pow ..

def B : ℝ := c.N ^ 1000
lemma large : 10^6 ≤ c.B := c.num_pow (by norm_num) (by decide)

instance : NeZero c.r := ⟨c.r_pos.ne'⟩
instance : NeZero c.d := ⟨c.d_pos.ne'⟩

abbrev Word := Fin c.k → Fin 2
abbrev Row := Fin c.r × Fin c.d
abbrev Target := Out (Fin c.r) (Fin c.d)

/-- One scalar per readout coordinate (row, column). -/
abbrev Slot := (Bool × c.Row × c.E) ⊕ (Fin c.r × c.Word)


def src (o : c.Target) (i : c.In) : c.Slot := .inl (false, o.1, i.1)
def dstSlot (o : c.Target) (i : c.In) : c.Slot := .inl (true, o.2.1, i.2.1)
def via (o : c.Target) (w : c.Word) : c.Slot := .inr (o.2.2, w)

def observe (A : c.In → ℂ) (X : c.Slot → ℂ) : c.Target → ℂ :=
  read A (fun i j => X (.inl (false,i,j))) (fun i j => X (.inl (true,i,j)))
    (fun i j => X (.inr (i,j)))

def Y : c.Target → ℂ := delta _ _

theorem Pair.observe_exists (t : c.Pair) :
    ∃ X : c.Slot → ℂ, (∀ i, ‖X i‖ ≤ (2 : ℝ)^t.L) ∧
      frob (c.observe t.ref X - c.Y) ≤ 1 / c.N ^ 200 * frob c.Y := by
  have ⟨x, y, z, hx, hy, hz, h⟩ := t.readout
  refine ⟨Sum.elim (fun i => cond i.1 y x i.2.1 i.2.2) (fun i => z i.1 i.2), ?_, h⟩
  rintro (⟨(_|_),i,j⟩|⟨i,j⟩)
  · exact hx i j
  · exact hy i j
  · exact hz i j

abbrev Tape := Fin c.p → c.Target
abbrev Hide := (Fin c.p → c.In) × (Fin c.p → c.Word)
abbrev Strip := c.Tape × c.Hide
abbrev Raw := Bool × c.Strip


def path (l : Fin c.p) (h : c.Raw) : Bool × c.In := (h.1, h.2.2.1 l)

/-- Three powered readout matrices, with the middle matrix waiting for
station bits to be forwarded. -/
def ink {K : Type} [CommMonoid K] (X : c.Slot → K) (h : c.Strip) : K :=
  (∏ l, X (c.src (h.1 l) (h.2.1 l))) *
  (∏ l, X (c.dstSlot (h.1 l) (h.2.1 l))) *
  (∏ l, X (c.via (h.1 l) (h.2.2 l)))

def encode {K : Type} [CommMonoid K] (A : Bool × c.In → K)
    (X : c.Slot → K) (h : c.Raw) : K :=
  (∏ l, A (c.path l h)) * c.ink X h.2

/-- Directly forwarding the station bits recovers the readout power. -/
lemma direct (A : Bool × c.In → ℂ) (X : c.Slot → ℂ)
    (s : Bool) (o : c.Tape) :
    (∑ i : Fin c.p → c.In,
      c.encode A X (s, o, i, fun l => (i l).2.2)) =
      tpow (c.observe (fun i => A (s,i)) X) c.p o := by
  unfold observe read
  rw [tpow_apply, Fintype.prod_sum]
  simp only [encode, ink, src, dstSlot, via, path, Finset.prod_mul_distrib,
    mul_assoc]

/-! ## Sizes -/

lemma bits_word : bits c.Word ≤ c.N := by
  rw [bits_fun]
  simpa [bits] using c.k_le

lemma bits_in : bits c.In ≤ 3 * c.N := by
  rw [bits_prod, bits_prod]
  change _ + (_ + bits c.Word) ≤ _
  linarith [c.bits_le, c.bits_word]

lemma bits_target : bits c.Target ≤ 5 * c.N := by
  rw [bits_prod, bits_prod c.Row (Fin c.r), bits_prod (Fin c.r)]
  simp only [bits, Nat.card_fin]
  linarith [c.r_le, c.d_le]

lemma bits_strip : bits c.Strip ≤ c.N ^ 32 := by
  rw [bits_prod, bits_prod, bits_fun, bits_fun, bits_fun, Nat.card_fin,
    c.cast_p, ← mul_add, ← mul_add]
  calc
    _ ≤ c.N ^ 30 * (9 * c.N) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg c.pos.le _)
      linarith [c.bits_word, c.bits_in, c.bits_target]
    _ = 9 * c.N ^ 31 := by ring
    _ ≤ _ := c.absorb (by norm_num) (by decide)

lemma bits_raw : bits c.Raw ≤ c.N ^ 33 := by
  rw [bits_prod, show bits Bool = 1 by norm_num [bits, Nat.card_eq_fintype_card]]
  linarith [c.bits_strip, one_le_pow₀ (n := 32) c.one,
    c.absorb (x := 2) (by norm_num) (show 32 < 33 by decide)]

lemma card_raw : (Fintype.card c.Raw : ℝ) ≤ (2 : ℝ)^c.B :=
  (bits_le_iff ..).mp (c.bits_raw.trans (c.pmono (by decide)))

/-! ## Price on either sign -/

def tape : Layout Plane c.Tape :=
  ((Layout.atom c.a _).prod ((Layout.atom c.b _).prod
    (Layout.atom c.y _))).pow c.p

def hidden (s : Bool) : Layout Plane c.Hide :=
  ((c.layout s).pow c.p).prod (Layout.atom c.y _)

def strip (s : Bool) : Layout Plane c.Strip :=
  c.tape.prod (c.hidden s)

lemma covered {X : Type} {y : Plane} (h : y ∈ c.sites) :
    (Layout.atom y X).supp ⊆ c.sites :=
  (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr h)

lemma cover_prod {X Y : Type} {L : Layout Plane X} {M : Layout Plane Y}
    (h : L.supp ⊆ c.sites) (k : M.supp ⊆ c.sites) :
    (L.prod M).supp ⊆ c.sites :=
  (Layout.supp_prod ..).trans (Set.union_subset h k)

lemma tape_supp : c.tape.supp ⊆ c.sites :=
  (Layout.supp_pow ..).trans
    (c.cover_prod (c.covered c.ha) (c.cover_prod (c.covered c.hb) (c.covered c.hy)))

lemma strip_supp (s : Bool) : (c.strip s).supp ⊆ c.sites :=
  c.cover_prod c.tape_supp (c.cover_prod ((Layout.supp_pow ..).trans
    (c.cover_prod (c.covered c.ha) (c.cover_prod (c.covered c.hb)
      ((Layout.supp_pi ..).trans
        (Set.iUnion_subset fun _ => c.covered (c.hu ..)))))) (c.covered c.hy))

def Priced (Z : c.Raw → ℂ) (w : ℝ) : Prop :=
  ∀ s : Bool, TP (c.strip s) (fun h => Z (s,h)) w

lemma priced_all (Z : c.Raw → ℂ) : c.Priced Z (c.N ^ 33) := by
  intro s
  exact (tp_format (c.width.subset (c.strip_supp s)) _).mono <|
    (mul_le_mul_of_nonneg_left c.bits_strip (by norm_num)).trans
      (c.absorb (by norm_num) (by decide))

lemma ink_tp (s : Bool) (X : c.Slot → ℂ) :
    TP (c.strip s) (c.ink X) 0 := by
  have ha : (c.strip s).At c.a
      (fun h => ∏ l, X (c.src (h.1 l) (h.2.1 l))) := by
    intro i j e
    refine Finset.prod_congr rfl (fun l _ => ?_)
    rw [src, (e.1 l).1 rfl, (e.2.1 l).1 rfl]; rfl
  have hb : (c.strip s).At c.b
      (fun h => ∏ l, X (c.dstSlot (h.1 l) (h.2.1 l))) := by
    intro i j e
    refine Finset.prod_congr rfl (fun l _ => ?_)
    rw [dstSlot, (e.1 l).2.1 rfl, (e.2.1 l).2.1 rfl]; rfl
  have hy : (c.strip s).At c.y
      (fun h => ∏ l, X (c.via (h.1 l) (h.2.2 l))) := by
    intro i j e
    refine Finset.prod_congr rfl (fun l _ => ?_)
    rw [via, (e.1 l).2.2 rfl, e.2.2 rfl]; rfl
  exact (((ha.tp.mul hb.tp).mul hy.tp).mono (by simp))

lemma priced_encode {w : ℝ} {A : Bool × c.In → ℂ}
    (ha : ∀ s, TP (c.layout s) (fun i => A (s,i)) w) (X : c.Slot → ℂ) :
    c.Priced (c.encode A X) (c.p * w) := by
  intro s
  have h : (c.strip s).Local ((c.layout s).pow c.p) (fun i => i.2.1) :=
    fun _ _ _ e => e.2.1
  exact ((((ha s).tpow c.p).pull h).mul (c.ink_tp s X)).mono (by simp)

/-! ## Stability of encoding -/

lemma prod_err {I : Type} {A B : I → ℂ} {M ε : ℝ} (hM : 1 ≤ M)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (ha : ∀ i, ‖A i‖ ≤ M) (hb : ∀ i, ‖A i - B i‖ ≤ ε)
    (s : Finset I) :
    ‖∏ i ∈ s, A i - ∏ i ∈ s, B i‖ ≤ ε * (2*M)^s.card := by
  have hm : 0 ≤ M := zero_le_one.trans hM
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    have h : ‖∏ i ∈ s, B i‖ ≤ (2*M)^s.card := by
      rw [norm_prod, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (by intros; positivity) (fun j _ => ?_)
      calc
        _ = ‖A j - (A j - B j)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := (norm_sub_le ..).trans (by linarith [ha j, hb j])
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    calc
      _ = ‖A i * (∏ j ∈ s, A j - ∏ j ∈ s, B j) + (A i - B i) * ∏ j ∈ s, B j‖ := by
        congr 1; ring
      _ ≤ M * (ε * (2*M)^s.card) + ε * (2*M)^s.card := by
        refine (norm_add_le ..).trans ?_
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul (ha i) ih (norm_nonneg _) hm)
          (mul_le_mul (hb i) h (norm_nonneg _) hε)
      _ ≤ _ := by
        rw [pow_succ]
        linarith only [mul_le_mul_of_nonneg_right hM
          (by positivity : 0 ≤ ε * (2*M)^s.card)]

lemma ink_bound {M : ℝ} (hM : 0 ≤ M) {X : c.Slot → ℂ}
    (hx : ∀ i, ‖X i‖ ≤ M) (i : c.Strip) :
    ‖c.ink X i‖ ≤ (M ^ c.p)^3 := by
  have bound (f : Fin c.p → c.Slot) :
      ‖∏ l, X (f l)‖ ≤ M ^ c.p := by
    rw [norm_prod]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (by intros; positivity) (fun l _ => hx (f l))
  rw [ink, norm_mul, norm_mul, pow_succ, pow_two]
  exact mul_le_mul (mul_le_mul (bound _) (bound _) (norm_nonneg _)
    (pow_nonneg hM _)) (bound _) (norm_nonneg _) (by positivity)

lemma encode_err {A A' : Bool × c.In → ℂ} {X : c.Slot → ℂ}
    {L P : ℝ} (hL : 1 ≤ L) (hP : c.N ^ 10000 * L ≤ P)
    (ha : ∀ i, ‖A i‖ ≤ (2 : ℝ)^L)
    (hx : ∀ i, ‖X i‖ ≤ (2 : ℝ)^L)
    (he : ∀ i, ‖A i - A' i‖ ≤ (2 : ℝ)^(-P))
    (i : c.Raw) :
    ‖c.encode A X i - c.encode A' X i‖ ≤ (2 : ℝ)^(-(P/2)) := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hp : 0 ≤ P := (mul_nonneg (pow_nonneg c.pos.le _) hL0).trans hP
  have h := prod_err (one_le_rpow (by norm_num) hL0)
    (by positivity) (rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hp))
    (fun l => ha (c.path l i)) (fun l => he (c.path l i)) Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [encode, encode, ← sub_mul, norm_mul]
  apply (mul_le_mul h (c.ink_bound (by positivity) hx _)
    (norm_nonneg _) (by positivity)).trans
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [show 2 * (2 : ℝ)^L = (2 : ℝ)^(1+L) by rw [rpow_add h2, rpow_one],
    ← rpow_mul_natCast h2.le (1+L), ← rpow_mul_natCast h2.le L,
    ← rpow_mul_natCast h2.le, ← rpow_add h2, ← rpow_add h2]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  rw [c.cast_p]
  push_cast
  have hbudget : (10 * c.N ^ 30) * L ≤ P :=
    (mul_le_mul_of_nonneg_right (c.absorb (by norm_num) (by decide)) hL0).trans hP
  linarith only [hbudget, mul_le_mul_of_nonneg_right hL (pow_nonneg c.pos.le 30)]

lemma map_ink {K F : Type} [CommSemiring K] [CommSemiring F]
    (σ : K →+* F) (X : c.Slot → K) (i : c.Strip) :
    σ (c.ink X i) = c.ink (σ ∘ X) i := by
  simp [ink]

lemma map_encode {K F : Type} [CommSemiring K] [CommSemiring F]
    (σ : K →+* F) (A : Bool × c.In → K) (X : c.Slot → K) (i : c.Raw) :
    σ (c.encode A X i) = c.encode (σ ∘ A) (σ ∘ X) i := by
  simp [encode, c.map_ink]

end OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Engine.Scene
