module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Fold
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cutoff
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Charges
import OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules.ClockUniform

/-!
# Packing charges

A countable list of raw charges at catalog prices on a tube chart becomes
a genuine bill after a sufficiently deep fold. Catalog prices are arbitrary
positive upper bounds on relative height at matched tuples.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Forms Filter

variable {k : Type} [Field k] {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
variable {B : CommAlgCat.{0} k}

namespace Panel

variable (F : Panel K b B)

/-- Catalog on the panel, without word restriction. -/
def catalog : Set (B × ℝ) := {x | 0 < x.2 ∧ F.Bound x.1 x.2}

/-- Charged at catalog prices. -/
abbrev Charge (d : Deco B) := Charges F.catalog d.mer

/-- Packing hypotheses for local billing. -/
structure Packed (d : Deco B) : Prop extends K.Valid where
  frequent : (F.folds d).NeBot
  packs {x : ℕ → K.A b} {c : ℕ → ℝ} (I : K.Rows) (hx : ∀ j, x j ∈ K.word b I)
    (hc : ∀ j, 1 ≤ c j) (hu : K.g.Uniform K.s b.c x c) :
    ∃ m, d.Trusted m ∧ m.Packs (fun j => F.cut (x j)) c
  cutoff : ∃ k, K.Cutoff b k ∧ ∀ j, IsUnit (d.mer (F.cut (k j)))
  noUnit : ¬ d.unitBills

variable {F} {d : Deco B}

lemma charge_nonneg {D t} (h : F.Charge d D t) : 0 ≤ t := by
  induction h with
  | pair ha => exact div_nonneg ha.1.le (Nat.cast_nonneg _)
  | nonpos _ ht => exact ht
  | add _ _ ha hb => exact add_nonneg ha hb
  | smul _ hq h => exact mul_nonneg (by exact_mod_cast hq) h

theorem Packed.pb (P : F.Packed d) (x : B) : x ∈ d.pb := by
  obtain ⟨x,rfl⟩ := F.surjective x
  obtain ⟨I,h⟩ := Kit.exists_word x
  let := P.play
  obtain ⟨m,hm,hx⟩ := P.packs I (fun j => pow_mem h j) (fun j => by simp)
    (P.op.uniform_powers x)
  exact d.pb_pack hm ⟨_, ((show (fun j : ℕ => F.cut (x ^ j)) =
    (fun j => F.cut x ^ j) from funext fun _ => map_pow F.cut.hom ..) ▸ hx)⟩

/-- A cost after folding. -/
def Fold.paid (r : F.Fold d) (c : Cost B) (D : Trop k d.Mer) (t : ℝ) : Prop :=
  c.Covers d.mer (Trop.map r.hom.merMap.hom D) t

namespace Packed

variable (F) in
/-- A pencil head to pay for. -/
structure Head where
  a : B
  b : B
  p : ℝ
  ha : (a,p) ∈ F.catalog
  hb : (b,p) ∈ F.catalog

/-- Pencil head payment rule. -/
def Head.Pays (x : Head F) (r : F.Fold d) (c : Cost B) : Prop :=
  ∀ (_ : IsUnit (d.mer x.b)) (e : ℕ) (_ : 0 < e) (v : d.Mer), IsUnit v →
    d.mer x.a = d.mer x.b * v ^ e → r.paid c (Trop.pair k v) (x.p / e)

lemma finite_heads {D t} (h : F.Charge d D t) :
    ∃ s : Set (Head F), s.Finite ∧
      ∀ (r : F.Fold d) c, (∀ x ∈ s, x.Pays r c) → r.paid c D t := by
  unfold Fold.paid
  induction h with
  | pair ha hb hu he hv eqn =>
    refine ⟨_, Set.finite_singleton (Head.mk _ _ _ ha hb), fun r c h =>
      h _ (Set.mem_singleton _) hu _ he _ hv eqn⟩
  | nonpos hD ht =>
    refine ⟨∅, Set.finite_empty, fun r c _ => .nonpos ?_ ht⟩
    exact (Trop.map_mono _ hD).trans (map_zero _).le
  | add _ _ h h' =>
    obtain ⟨s,hs,h⟩ := h
    obtain ⟨t,ht,h'⟩ := h'
    refine ⟨_,hs.union ht,fun r c hst => ?_⟩
    rw [map_add]
    exact .add (h r c fun _ hx => hst _ (.inl hx)) (h' r c fun _ hx => hst _ (.inr hx))
  | smul _ hq h =>
    obtain ⟨s,hs,h⟩ := h
    refine ⟨s,hs,fun r c hs => ?_⟩
    rw [map_smul]
    exact .smul (h r c hs) hq

lemma Head.pays_pow (x : Head F) (r : F.Fold d) (c : Cost B) (hc : c.bound = 1)
    (u : B) (hu : IsUnit (d.mer u)) (m : ℕ) (hm : 0 < m)
    (ha : (r.pull (u * x.a ^ m), m * x.p) ∈ c.entries)
    (hb : (r.pull (u * x.b ^ m), m * x.p) ∈ c.entries) :
    x.Pays r c := by
  intro hb' e he v hv h
  have heq (a) : d.mer (r.pull (u * a ^ m)) =
      r.hom.merMap.hom (d.mer u * d.mer a ^ m) := by
    change _ = r.hom.merMap.hom (d.mer.hom _ * d.mer.hom _ ^ _)
    rw [← map_pow, ← map_mul]
    exact congrArg (fun f : B ⟶ d.Mer => f (u * a ^ m)) r.hom.mer_merMap.symm
  unfold Fold.paid
  rw [Trop.map_pair]
  refine ⟨div_nonneg x.ha.1.le (by positivity),?_⟩
  have heq' : c.bound * (x.p / e) = m * x.p / ((e*m : ℕ) : ℝ) := by
    rw [hc, Nat.cast_mul]
    field_simp
  rw [heq']
  refine .pair ha hb ?_ (by positivity) (hv.map _) ?_
  · rw [heq]
    exact (hu.mul (hb'.pow _)).map _
  · rw [heq, heq, ← map_pow r.hom.merMap.hom v, ← map_mul r.hom.merMap.hom, h, mul_pow, pow_mul, mul_assoc]

variable (P : F.Packed d)
include P

theorem approved {x : ℕ → K.A b} {c : ℕ → ℝ} (hc : ∀ j, 1 ≤ c j)
    (hu : K.g.Uniform K.s b.c x c) :
    ∀ᶠ r in F.folds d, Cost.Approved d (Set.range fun j => (r.pull (F.cut (x j)), c j)) := by
  filter_upwards [F.stores d (Set.countable_range x)] with r hr
  obtain ⟨I,hI⟩ := hr
  obtain ⟨m,hm,hx⟩ := P.packs I (fun _ => hI _ (Set.mem_range_self _)) hc (r.uniform hu)
  rw [show (fun _ => _) = _ from funext fun j => congrArg (·,c j) (r.map_cut (x j))]
  exact .pack hm hx

theorem pay_list (x : ℕ → Head F) :
    ∀ᶠ r in F.folds d, ∃ c : Cost B, c.Valid d ∧ ∀ j, (x j).Pays r c := by
  obtain ⟨k,hk,hu⟩ := P.cutoff
  obtain ⟨m,hm,hc,h⟩ := P.toValid.cutoff k hk (fun j => (x j).p) (fun j => (x j).ha.1)
  have approve (y : ℕ → B) (hy : ∀ j, F.Bound (y j) (x j).p) :
      ∀ᶠ r in F.folds d, Cost.Approved d (Set.range fun j =>
        (r.pull (F.cut (k j) * y j ^ m j), m j * (x j).p)) := by
    choose z hz using fun j => F.surjective (y j)
    filter_upwards [P.approved hc (h z fun j => (F.bound_cut ..).mp (by rw [hz]; exact hy j))]
      with r hr
    simpa only [map_mul, map_pow, hz] using hr
  filter_upwards [approve _ (fun j => (x j).ha.2), approve _ (fun j => (x j).hb.2)] with r ha hb
  exact ⟨⟨_,1,zero_le_one⟩,ha.union hb,fun j =>
    (x j).pays_pow r _ rfl _ (hu j) _ (hm j)
      (.inl (Set.mem_range_self _)) (.inr (Set.mem_range_self _))⟩

theorem pay_countable {s : Set (Head F)} (hs : s.Countable) :
    ∀ᶠ r in F.folds d, ∃ c : Cost B, c.Valid d ∧ ∀ x ∈ s, x.Pays r c := by
  rcases s.eq_empty_or_nonempty with rfl | h
  · exact Eventually.of_forall fun _ => ⟨⊥,Cost.valid_bot d,fun _ hx => hx.elim⟩
  obtain ⟨x,rfl⟩ := hs.exists_eq_range h
  filter_upwards [P.pay_list x] with r hr
  obtain ⟨c,hc,h⟩ := hr
  exact ⟨c,hc,Set.forall_mem_range.mpr h⟩

variable {ι : Type*} [Countable ι] {D : ι → Trop k d.Mer} {t : ι → ℝ}

theorem cover (h : ∀ i, F.Charge d (D i) (t i)) :
    ∀ᶠ r in F.folds d, ∃ c : Cost B, c.Valid d ∧ ∀ i,
      c.Covers d.mer (Trop.map r.hom.merMap.hom (D i)) (t i) := by
  choose s hs h using fun i => finite_heads (h i)
  filter_upwards [P.pay_countable (Set.countable_iUnion fun i => (hs i).countable)] with r hr
  obtain ⟨c,hc,hc'⟩ := hr
  exact ⟨c,hc,fun i => h i r c fun x hx => hc' x (Set.mem_iUnion.mpr ⟨i,hx⟩)⟩

theorem cover_now (h : ∀ i, F.Charge d (D i) (t i))
    (hfix : ∀ᶠ r in F.folds d, ∀ i, Trop.map r.hom.merMap.hom (D i) = D i) :
    ∃ c : Cost B, c.Valid d ∧ ∀ i, c.Covers d.mer (D i) (t i) := by
  have := P.frequent
  obtain ⟨_,hfix,c,hc,h⟩ := (hfix.and (P.cover h)).exists
  exact ⟨c,hc,fun i => hfix i ▸ h i⟩

theorem cover_single {D t} (h : F.Charge d D t) :
    ∃ c : Cost B, c.Valid d ∧ c.Covers d.mer D t := by
  obtain ⟨c,hc,h⟩ := P.cover_now (fun _ : Unit => h)
    ((F.eventually_merMap d D).mono fun _ h _ => h)
  exact ⟨c,hc,h ()⟩

end Packed

/-- Cheap terms. -/
def Cheap (F : Panel K b B) (d : Deco B) (D : Trop k d.Mer) (t : ℝ) : Prop :=
  F.Charge d |D| t

namespace Cheap

variable {D E : Trop k d.Mer} {t u : ℝ}

theorem charge (h : F.Cheap d D t) : F.Charge d D t :=
  Charges.le h (le_abs_self _) le_rfl

theorem mono (h : F.Cheap d D t) (hle : t ≤ u) : F.Cheap d D u :=
  Charges.le h le_rfl hle

theorem zero : F.Cheap d 0 0 := by rw [Cheap, abs_zero]; exact Charges.zero

theorem add (h : F.Cheap d D t) (h' : F.Cheap d E u) : F.Cheap d (D + E) (t + u) :=
  (Charges.add h h').le (abs_add_le ..) le_rfl

theorem neg (h : F.Cheap d D t) : F.Cheap d (-D) t := by rw [Cheap, abs_neg]; exact h

theorem sub (h : F.Cheap d D t) (h' : F.Cheap d E u) : F.Cheap d (D - E) (t + u) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem smul_nonneg (h : F.Cheap d D t) {q : ℚ} (hq : 0 ≤ q) :
    F.Cheap d (q • D) (q * t) :=
  (Charges.smul h hq).le (abs_le'.mpr ⟨smul_le_smul_of_nonneg_left (le_abs_self _) hq,
    by rw [← smul_neg]; exact smul_le_smul_of_nonneg_left (neg_le_abs _) hq⟩) le_rfl

theorem smul (h : F.Cheap d D t) (q : ℚ) :
    F.Cheap d (q • D) (|(q : ℝ)| * t) := by
  rw [← Rat.cast_abs]
  rcases le_total 0 q with hq | hq
  · rw [abs_of_nonneg hq]
    exact h.smul_nonneg hq
  rw [abs_of_nonpos hq, ← neg_neg (q • D), ← neg_smul]
  exact (h.smul_nonneg (neg_nonneg.mpr hq)).neg

end Cheap
end Panel
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
