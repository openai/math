module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Settlement
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate.Balance
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.StampCost
import OAI.NumberTheory.Langlands.DepthCuts
import Mathlib.Tactic.Linarith

/-! # Full earnings meet sparse-offers criterion -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open Filter

open Epic Epic.Crate Mirror

section
variable {I : Type} {U : UFrame I} {g : I → Gear} {B : ∀ i, (g i).N}
  {S : Type*} {p : Crate U g S B} {a : S → ℝ} {E : Epic.Plate g B}

private lemma approaches (v : p.Healthy) (ra : p.Room a) (f : p.Full a E)
    {ε : ℝ} (he : 0 < ε) :
    ∃ l, Sparse.Valid p l ∧
      ∀ᶠ i in U.f, gap (Sparse.meet p l a i) (E i) ≤ ε * p.cash i := by
  have e : 0 < ε / 3 := by linarith
  obtain ⟨l, hl, letop⟩ := v.reaches_value ra _ e
  refine ⟨l, hl, ?_⟩
  have lmt := f.limit v ra
  filter_upwards [below_iff.mp (Sparse.small hl f.pays) _ e,
    letop, lmt.eventually (ge_mem_nhds (lt_add_of_pos_right _ e))] with i g le ge
  have q : gap (Sparse.meet p l a i) (E i) / p.cash i =
      gap (E i) (Sparse.meet p l a i) / p.cash i + p.cost E i -
        p.cost (Sparse.meet p l a) i := by
    simp only [cost, gap, top_inf_eq, inf_comm (E i)]
    ring
  rw [← div_le_iff₀ (p.cash_pos i), q]
  linarith

end

open Supply
open scoped Ac
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {I : Type}
  {D : Vox R p C} {z : I → Badge → ℕ} {g : I → Gear} {b : ∀ i, Book (g i).N Badge}
  (U : UFrame I)
  (k : ∀ i, Spark S D (z i) (g i) (b i))
  (T : I → Terrain l y) (q : Fuel) (A : Badges)
variable {M : Type*} (site : ∀ i, (T i).poses A → M) (a : M → ℝ)

private abbrev lot := Spark.crate k U T q A site
private abbrev asks := field U k T q A (fun i v => a (site i v))

lemma stamped (i : I) (x : (T i).poses A) :
    ((Spark.crate k U T q A site).stall i).bill a x =
      ((k i).stamp A).sp (bid D (T i) (A.withZoom (z i)) (g i).c.W x (a (site i x))) := by
  rw [bid, Stamp.sp_inf, Stamp.sp_ker]
  change _ ⊔ Depths.D (1 * a (site i x)) _ = _
  rw [one_mul]
  rfl

private lemma dual_join (l : (asks U k T q A site a).Array) :
    dual k A ((asks U k T q A site a).join l) = Sparse.meet (lot U k T q A site) l a := by
  classical
  funext i
  change ((k i).stamp A).sp ((l i).sup _) = (l i).inf _
  induction l i using Finset.induction_on with
  | empty => erw [Finset.sup_empty, Finset.inf_empty, Stamp.sp_bot]
  | @insert x s _ ih =>
    erw [Finset.sup_insert, Stamp.sp_sup, ih, Finset.inf_insert, stamped]
    rfl

private lemma valid_iff (l : (asks U k T q A site a).Array) :
    Sparse.Valid (lot U k T q A site) l ↔ (asks U k T q A site a).Sparse l := by
  refine exists_congr fun n => exists_congr fun c => eventually_congr
    (.of_forall fun i => and_congr_right fun _ => ?_)
  let m := rate U T q.gears (fun i => A.withZoom (z i))
  let s := (k i).stamp A
  change _ * (s.factor * m.mass i) ≤ _ * (s.factor * m.unit i) ↔ _
  rw [mul_left_comm, mul_left_comm c, mul_le_mul_iff_right₀ s.pos]
  rfl

private lemma gap_le_dual_iff (B B' : ∀ i, Paper k A i) (i) (ε : ℝ) :
    gap (dual k A B i) (dual k A B' i) ≤ ε * (lot U k T q A site).cash i ↔
      gap (B' i) (B i) ≤ ε * (rate U T q.gears (fun j => A.withZoom (z j))).unit i := by
  rw [dual, dual, Stamp.gap_sp]
  change _ ≤ ε * (1 * (((k i).stamp A).factor * _)) ↔ _
  rw [one_mul, mul_left_comm ε, mul_le_mul_iff_right₀ ((k i).stamp A).pos]
  rfl

variable {U k T q A site a}

private lemma envelope (v : (lot U k T q A site).Healthy)
    (ra : (lot U k T q A site).Room a)
    {B : ∀ i, Paper k A i}
    (f : (lot U k T q A site).Full a (dual k A B)) :
    (asks U k T q A site a).Envelope B where
  covers s hs ε he := by
    have vs := (valid_iff ..).mpr hs
    have sm := Sparse.small vs f.pays
    rw [← dual_join] at sm
    filter_upwards [below_iff.mp sm ε he] with i hi
    exact (gap_le_dual_iff ..).mp ((div_le_iff₀ ((lot ..).cash_pos i)).mp hi)
  approaches ε he := by
    obtain ⟨s, hs, e⟩ := approaches v ra f he
    erw [← dual_join] at e
    exact ⟨s, (valid_iff ..).mp hs, e.mono fun _ hi => (gap_le_dual_iff ..).mp hi⟩

/-- Payment at actual pose prices. -/
theorem exists_full_dual (good : ∀ᶠ i in U.f, (k i).Good q A)
    (v : (Spark.reg k U T q A site).crate.Healthy)
    (ra : (Spark.reg k U T q A site).crate.Room a)
    {E} (full : (Spark.reg k U T q A site).Full a E) :
    ∃ B, (field U k T q A (fun i x => a (site i x))).Envelope B ∧
      B ≤ native k A ∧ (Spark.reg k U T q A site).crate.Full a (dual k A B) ∧
      ∀ h, (∀ z, a z ≤ h) → ∀ i, B i ≤ Depths.K h _ := by
  let p := lot U k T q A site
  change p.Healthy at v
  change p.Room a at ra
  change p.Full a (pre k A E) at full
  have kn : p.Pays a (dual k A (native k A)) := full.pays.mono (by
    filter_upwards [good] with i hi
    have e : dual k A (native k A) i = ((g i).c.ev.map ((k i).send A)).ker :=
      (hi.ker A (Finset.Subset.refl _)).symm
    rw [e]; exact Mor.ker_le_pull ..)
  obtain ⟨l, e⟩ := v.exists_meet ra
  erw [← dual_join] at e
  let B := (asks U k T q A site a).join l ⊓ native k A
  have f : p.Full a (dual k A B) := by
    rw [show dual k A B = dual k A ((asks U k T q A site a).join l) ⊔
        dual k A (native k A) from funext fun i => ((k i).stamp A).sp_inf ..]
    exact ⟨e.pays.sup kn, fun L z => (e.spans L z).trans <|
      Below.of_eventually (.of_forall fun _ => le_sup_left)⟩
  refine ⟨B, envelope v ra f, inf_le_right, f, ?_⟩
  intro h bound i
  refine inf_le_of_left_le (Finset.sup_le fun x _ => ?_)
  exact inf_le_of_right_le (Depths.K_mono (bound _) _)

/-- Payment at actual pose prices. -/
theorem settles_inside (good : ∀ᶠ i in U.f, (k i).Good q A)
    (v : (Spark.reg k U T q A site).crate.Healthy)
    (ra : (Spark.reg k U T q A site).crate.Room a)
    {E} (full : (Spark.reg k U T q A site).Full a E) :
    ∃ B, (field U k T q A (fun i x => a (site i x))).Envelope B ∧
      B ≤ native k A ∧ under U k T q A (dual k A B) (pre k A E) ∧
      under U k T q A (pre k A E) (dual k A B) ∧
      ∀ h, (∀ z, a z ≤ h) → ∀ i, B i ≤ Depths.K h _ := by
  obtain ⟨B, env, inside, f, ceil⟩ := exists_full_dual good v ra full
  change (Spark.reg k U T q A site).crate.Full _ _ at full
  exact ⟨B, env, inside, full.spans _ f.pays, f.spans _ full.pays, ceil⟩

/-- Payment at actual pose prices. -/
theorem settles (good : ∀ᶠ i in U.f, (k i).Good q A)
    (v : (Spark.reg k U T q A site).crate.Healthy)
    (ra : (Spark.reg k U T q A site).crate.Room a)
    {E} (full : (Spark.reg k U T q A site).Full a E) :
    Settles U k T q A (fun i x => a (site i x)) E := by
  obtain ⟨B, e, l, k₁, k₂, _⟩ := settles_inside good v ra full
  exact ⟨B, e, l, k₁, k₂⟩

/-- The constant-price envelope is exhibited by the native
reduction itself, sliced at the specified height. -/
theorem native_envelope
    (good : ∀ᶠ i in U.f, (k i).Good q A)
    {gross} (v : (Spark.reg k U T q A site).Fiscal gross)
    {h : ℝ} (h0 : 0 ≤ h)
    (wide : ∀ᶠ i in U.f, h ≤ (g i).c.W) :
    (field U k T q A (fun _ _ => h)).Envelope
      (fun i => native k A i ⊓ Depths.K h _) := by
  let r := Spark.reg k U T q A site
  have deep : r.crate.Deep h :=
    ⟨h0, wide.mono fun i e => show 1 * h ≤ _ by rwa [one_mul]⟩
  apply envelope (a := fun _ => h) (site := site) v.special.healthy
    ⟨fun _ => h0, h, deep, fun _ => le_rfl⟩
  change r.crate.Full _ _
  have f := v.special.slice_full deep
  have e : ∀ᶠ i in U.f, dual k A (fun i => native k A i ⊓ Depths.K h _) i =
      (r.ker ⊔ r.crate.slice h) i := by
    filter_upwards [good] with i hi
    rw [dual, Stamp.sp_inf, Stamp.sp_ker]
    change _ = ((g i).c.ev.map ((k i).send A)).ker ⊔ Depths.D (1 * h) _
    rw [hi.ker A (Finset.Subset.refl _), one_mul]
    rfl
  exact ⟨f.pays.mono (e.mono fun _ hi => hi.le),
    fun F a => (f.spans F a).trans (Below.of_eventually (e.mono fun _ hi => hi.ge))⟩

/-- Independent of the choice of paper envelope. -/
theorem Settles.at_page {price E} (s : Settles U k T q A price E)
    {B} (e : (field U k T q A price).Envelope B) :
    under U k T q A (dual k A B) (pre k A E) ∧
    under U k T q A (pre k A E) (dual k A B) := by
  let p := lot U k T q A (fun _ _ => ())
  obtain ⟨B', e', _, h, g⟩ := s
  have usebelow {x y : ∀ i, Paper k A i}
      (b : (rate U T q.gears (fun j => A.withZoom (z j))).Below y x) :
      p.Below (dual k A x) (dual k A y) := by
    rw [below_iff]
    intro ε ep
    filter_upwards [b ε ep] with i hi
    exact (div_le_iff₀ (p.cash_pos i)).mpr ((gap_le_dual_iff ..).mpr hi)
  exact ⟨(usebelow (e'.least e.covers)).trans h,
    Below.trans (p := p) g (usebelow (e.least e'.covers))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
