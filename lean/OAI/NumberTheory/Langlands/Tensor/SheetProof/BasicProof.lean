module

public import OAI.NumberTheory.Langlands.Tensor.Price.Eval
public import OAI.NumberTheory.Langlands.Tensor.Subbox
public import OAI.NumberTheory.Langlands.Tensor.Ops
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge

/-!
# Finite cuts

For proofs of `SheetAPI`: finite boxes form a cofinal system of cuts.
Thus the total score is a directed supremum. We don't need countability here;
just finite site support (built into `Format`).
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Langlands

namespace OAI.NumberTheory.Langlands.Tensor.SheetProof

variable {X Y K α β γ : Type} [Field K]

structure Cut (α : Type) where
  ι : Type
  [finite : Finite ι]
  e : ι ↪ α

attribute [instance] Cut.finite

namespace Cut

abbrev set (C : Cut α) := Set.range C.e

theorem fin (C : Cut α) : C.set.Finite := Set.finite_range _

theorem mem (C : Cut α) (i : C.ι) : C.e i ∈ C.set := ⟨_, rfl⟩

def ofSet (s : Set α) (hs : s.Finite) : Cut α :=
  letI := hs.fintype
  ⟨s, Function.Embedding.subtype _⟩

theorem set_ofSet (s : Set α) hs : (ofSet s hs).set = s := Subtype.range_coe

def univ (α : Type) [Finite α] : Cut α := ⟨α, .refl _⟩

theorem set_univ [Finite α] : (univ α).set = Set.univ :=
  Set.range_id

def Good (C : Cut α) (A : Format X α) : Prop := A.IsBox C.set

variable {A : Format X α} {B : Format X β}

theorem good_univ [Finite α] : (univ α).Good A := by
  rw [Good, set_univ]
  exact .univ _

theorem Good.subbox {C : Cut α} (h : C.Good A) : (A.pull C.e).Subbox A C.e :=
  ⟨fun _ _ _ => Iff.rfl, h⟩

theorem Good.map {C : Cut α} (h : C.Good A) (f : X → Y) : C.Good (A.map f) :=
  Format.IsBox.map h _

def prod (C : Cut α) (D : Cut β) : Cut (α × β) :=
  ⟨C.ι × D.ι, C.e.prodMap D.e⟩

theorem mem_prod {C : Cut α} {D : Cut β} {i : α × β}
    (hc : i.1 ∈ C.set) (hd : i.2 ∈ D.set) : i ∈ (C.prod D).set := by
  obtain ⟨j, hj⟩ := hc
  obtain ⟨k, hk⟩ := hd
  exact ⟨(j, k), Prod.ext hj hk⟩

theorem Good.prod {C : Cut α} {D : Cut β} (h : C.Good A) (k : D.Good B) :
    (C.prod D).Good (A.prod B) :=
  (h.subbox.prod k.subbox).box

theorem pull_diag (C : Cut α) (s : Finset X) hs :
    (Format.diag s hs).pull C.e = Format.diag s hs := by ext; simp

theorem pull_single (C : Cut α) (x : X) :
    (Format.single x).pull C.e = Format.single x := pull_diag ..

theorem good_diag (C : Cut α) (s : Finset X) hs : C.Good (Format.diag s hs) := by
  obtain ⟨x, hx⟩ := hs
  intro i hi
  obtain ⟨j, hj, e⟩ := hi x
  exact (e hx).symm ▸ hj

theorem good_single (C : Cut α) (x : X) : C.Good (Format.single x) :=
  good_diag _ _ _

/-- Finite boxes are cofinal among all finite sets. -/
theorem cofinal (A : Format X α) {s : Set α} (hs : s.Finite) :
    ∃ C : Cut α, C.Good A ∧ s ⊆ C.set := by
  let H : Set α := {i | ∀ x, ∃ j ∈ s, A.eqAt x i j}
  have fin : H.Finite := by
    have (i : H) (x : X) : ∃ j : s, A.eqAt x i j := by
      obtain ⟨j, hj, e⟩ := i.2 x
      exact ⟨⟨j, hj⟩, e⟩
    choose f hf using this
    let := hs.fintype
    have : Finite H := by
      refine Finite.of_injective (fun i (x : A.support) => f i x) ?_
      intro i j e
      refine Subtype.ext (A.sep fun x => ?_)
      by_cases hx : x ∈ A.support
      · refine Format.eqAt_trans (hf i x) ?_
        rw [show f i x = f j x from congrFun e ⟨x, hx⟩]
        exact Format.eqAt_symm (hf _ _)
      · exact A.on_support hx _ _
    exact Set.toFinite H
  refine ⟨.ofSet H fin, ?_⟩
  rw [Good, set_ofSet]
  refine ⟨?_, fun i hi x => ⟨i, hi, A.eqAt_refl ..⟩⟩
  intro i hi x
  obtain ⟨j, hj, e⟩ := hi x
  obtain ⟨k, hk, d⟩ := hj x
  exact ⟨k, hk, Format.eqAt_trans e d⟩

end Cut

theorem preimage_box {A : Format X α} (e : β ↪ α) {P} (h : A.IsBox P) :
    (A.pull e).IsBox (e ⁻¹' P) := by
  intro i hi
  refine h (e i) fun x => ?_
  obtain ⟨j, hj, k⟩ := hi x
  exact ⟨e j, hj, k⟩

abbrev amount (p : Price X K) (s : SFormat X α) (v : α → K) (C : Cut α) :=
  wExtend (p.score (s.fmt.pull C.e) (fun i => v (C.e i)) (fun i => s.score (C.e i)))

theorem total_le {p : Price X K} {s : SFormat X α} {v : α → K} {d : EReal}
    (h : ∀ C : Cut α, C.Good s.fmt → amount p s v C ≤ d) :
    p.total s v ≤ d := by
  refine iSup_le fun b => iSup_le fun hb => ?_
  exact h (.ofSet _ b.finite_toSet) (by rw [Cut.Good, Cut.set_ofSet]; exact hb)

variable [ScoreAPI] {p : Price X K} {τ} (hp : p.Law τ)

include hp

/-- Restrict a cut; one only needs agreement on the small box. -/
theorem amount_mono_aux {s : SFormat X α} {v : α → K} {C D : Cut α}
    (h : C.Good s.fmt) (hCD : C.set ⊆ D.set)
    (w : D.ι → K) (hw : ∀ j, D.e j ∈ C.set → w j = v (D.e j)) :
    amount p s v C ≤
      wExtend (p.score (s.fmt.pull D.e) w (fun i => s.score (D.e i))) := by
  choose f hf using show ∀ i, ∃ j, D.e j = C.e i from fun i => hCD (C.mem i)
  refine wExtend_mono (hp.score.subbox_le (f := f) ?_ ?_ (s.valid.pull _) ?_)
  · refine ⟨by simp only [Format.pull_eqAt, hf, implies_true], ?_⟩
    have he : Set.range f = D.e ⁻¹' C.set := by
      ext j
      simp only [Set.mem_range, Set.mem_preimage, Cut.set, ← hf, D.e.injective.eq_iff]
    rw [he]
    exact preimage_box _ h
  · intro i
    rw [hw, hf]; rw [hf]; exact C.mem i
  · exact fun i => by rw [hf]

theorem amount_mono {s : SFormat X α} {v : α → K} {C D : Cut α}
    (h : C.Good s.fmt) (hCD : C.set ⊆ D.set) :
    amount p s v C ≤ amount p s v D :=
  amount_mono_aux hp h hCD _ fun _ _ => rfl

theorem amount_le (s : SFormat X α) (v : α → K) {C : Cut α} (h : C.Good s.fmt) :
    amount p s v C ≤ p.total s v := by
  let b := C.fin.toFinset
  have he : (b : Set α) = C.set := C.fin.coe_toFinset
  refine le_iSup₂_of_le b (by rw [he]; exact h) ?_
  exact amount_mono hp (D := .ofSet _ b.finite_toSet) h
    (by rw [Cut.set_ofSet, he])

omit [ScoreAPI] hp in
theorem total_add_le {s : SFormat X α} {v : α → K} {b c : EReal}
    (h : ∀ C : Cut α, C.Good s.fmt → amount p s v C + b ≤ c) :
    p.total s v + b ≤ c := by
  rcases eq_or_ne b ⊥ with rfl|hb
  · rw [EReal.add_bot]; exact bot_le
  rcases eq_or_ne c ⊤ with rfl|hc
  · exact le_top
  rw [← EReal.le_sub_iff_add_le (.inl hb) (.inr hc)]
  exact total_le fun C hC => (EReal.le_sub_iff_add_le (.inl hb) (.inr hc)).mpr (h C hC)

/-- Supremum over good cuts. -/
theorem total_eq (s : SFormat X α) (v : α → K) :
    p.total s v = ⨆ C : {C : Cut α // C.Good s.fmt}, amount p s v C.1 :=
  le_antisymm (total_le fun C hC => le_iSup_of_le ⟨C, hC⟩ le_rfl)
    (iSup_le fun C => amount_le hp s v C.2)

/-- To show a bound on a product format, it suffices to try rectangular boxes. -/
theorem prod_le (A : Format X α) (B : Format X β) {s : SFormat X (α × β)}
    {v : α × β → K} {d : EReal}
    (h : ∀ (C : Cut α) (D : Cut β), C.Good A → D.Good B →
      amount p s v (C.prod D) ≤ d) :
    p.total s v ≤ d := by
  refine total_le fun E hE => ?_
  obtain ⟨C, hC, hEC⟩ := Cut.cofinal A (E.fin.image Prod.fst)
  obtain ⟨D, hD, hED⟩ := Cut.cofinal B (E.fin.image Prod.snd)
  refine (amount_mono hp hE ?_).trans (h C D hC hD)
  exact fun i hi => Cut.mem_prod (hEC ⟨i, hi, rfl⟩) (hED ⟨i, hi, rfl⟩)

end OAI.NumberTheory.Langlands.Tensor.SheetProof

/-! # Basic sheet price proofs by finite cuts -/

namespace OAI.NumberTheory.Langlands.Tensor.SheetProof

variable {X Y K α β γ : Type} [Field K]
variable [ScoreAPI] {p : Price X K} {τ} (hp : p.Law τ)

include hp

theorem pad : ∀ {α β} {s : SFormat X α} {v : α → K} {t : SFormat X β} {w}
    (f : α → β), Pads s.fmt v t.fmt w f →
    (∀ i, v i ≠ 0 → s.score i = t.score (f i)) →
    p.total s v = p.total t w := by
  intro α β s v t w f hf hs
  have aux (D : Cut β) (hd : D.Good t.fmt) :
      ∃ C : Cut α, C.Good s.fmt ∧ C.set = f ⁻¹' D.set ∧
        amount p s v C = amount p t w D := by
    let C := Cut.ofSet _ (D.fin.preimage hf.injective.injOn)
    have he : C.set = f ⁻¹' D.set := Cut.set_ofSet ..
    refine ⟨C, ?_, he, ?_⟩
    · rw [Cut.Good, he]
      intro i hi
      refine hd (f i) fun x => ?_
      obtain ⟨j, hj, e⟩ := hi x
      exact ⟨_, hj, (hf.fmt ..).mpr e⟩
    choose g hg using show ∀ i, ∃ j, D.e j = f (C.e i) from fun i => i.2
    refine congrArg wExtend (hp.score.pad g ?_ (s.valid.pull _) (t.valid.pull _) ?_)
    · refine ⟨by simp only [Format.pull_eqAt, hg, hf.fmt, implies_true],
        fun i => by rw [hg, hf.coeff], fun j hj => ?_⟩
      apply hf.zero
      rintro ⟨i, hi⟩
      obtain ⟨k, rfl⟩ : i ∈ C.set := he.symm ▸ show f i ∈ D.set from hi.symm ▸ D.mem j
      exact hj ⟨k, D.e.injective ((hg k).trans hi)⟩
    · intro i hi
      rw [hg, hs _ hi]
  apply le_antisymm
  · refine total_le fun C hc => ?_
    obtain ⟨D, hd, hCD⟩ := Cut.cofinal t.fmt (C.fin.image f)
    obtain ⟨E, _, he, eq⟩ := aux D hd
    refine (amount_mono hp hc ?_).trans (eq.le.trans (amount_le hp _ _ hd))
    rw [he]
    exact Set.image_subset_iff.mp hCD
  · refine total_le fun D hd => ?_
    obtain ⟨C, hc, _, eq⟩ := aux D hd
    exact eq.ge.trans (amount_le hp _ _ hc)

theorem reindex {s : SFormat X α} {v : α → K} {t : SFormat X β} {w : β → K}
    (e : α ≃ β) (h : SheetRel s v t w e) :
    p.total s v = p.total t w :=
  pad hp e ⟨h.fmt, h.val, fun j hj => (hj (e.surjective j)).elim⟩ fun i _ => (h.score i).symm

theorem cost_mk : ∀ {α} [Countable α] (s : SFormat X α) (v : α → K),
    p.cost (.mk s v) = p.total s v := by
  intro α _ s v
  obtain ⟨e, h⟩ := Sheet.rel (s := s) (v := v) rfl
  exact reindex hp e h

theorem finite : ∀ {α} [Finite α] (s : SFormat X α) (v : α → K),
    p.total s v = wExtend (p.score s.fmt v s.score) := by
  intro α _ s v
  change p.total s v = amount p s v (.univ α)
  refine le_antisymm (total_le fun C hc => amount_mono hp hc ?_)
    (amount_le hp _ _ Cut.good_univ)
  rw [Cut.set_univ]; exact Set.subset_univ _

theorem raw : ∀ {α} [Finite α] (a : Format X α) (v : α → K),
    p.total (.zero a) v = wExtend (p.eval a v) := by
  intro α _ a v
  rw [finite hp]
  change wExtend (p.score a v (fun _ => 0)) = _
  rw [hp.score.const, WithBot.coe_zero, add_zero]

theorem singleton : ∀ c, p.cost (.singleton c) = wExtend (τ.charge c) := by
  intro c
  rw [Sheet.singleton, cost_mk hp]
  exact (raw hp .triv _).trans (congrArg wExtend (hp.scalar c))

theorem one : p.cost 1 = 0 := by
  rw [Sheet.one_def, singleton hp, τ.charge_one, wExtend_zero]

theorem entry_le : ∀ {α} (s : SFormat X α) (v : α → K) (i : α),
    wExtend (τ.charge (v i)) + s.score i ≤ p.total s v := by
  intro α s v i
  obtain ⟨C, hc, h⟩ := Cut.cofinal s.fmt (Set.finite_singleton i)
  obtain ⟨j, rfl⟩ := h (Set.mem_singleton i)
  refine le_trans ?_ (amount_le hp _ _ hc)
  rw [← wExtend_coe, ← wExtend_add]
  exact wExtend_mono (hp.score.entry_le _ (fun i => v (C.e i)) (fun i => s.score (C.e i)) j)

theorem bot_iff : ∀ {α} (s : SFormat X α) (v : α → K),
    p.total s v = ⊥ ↔ v = 0 := by
  intro α s v
  constructor
  · intro he
    funext i
    have h := entry_le hp s v i
    rw [he, ← wExtend_coe, ← wExtend_add, le_bot_iff, wExtend_eq_bot] at h
    simpa using h
  · rintro rfl
    exact le_bot_iff.mp <| total_le fun C _ => (wExtend_eq_bot.mpr
      (hp.score.bot_iff.mpr rfl)).le

theorem mono : ∀ {α} {s t : SFormat X α}, s.fmt = t.fmt →
    ∀ (v : α → K) (c : ℝ), (∀ i, v i ≠ 0 → s.score i ≤ t.score i + c) →
    p.total s v ≤ p.total t v + c := by
  intro α s t he v c hs
  refine total_le fun C hc => le_trans ?_
    (add_le_add (amount_le hp t v (he ▸ hc)) le_rfl)
  unfold amount
  rw [he, ← wExtend_coe, ← wExtend_add]
  exact wExtend_mono (hp.score.mono (t.valid.pull _) c fun i => hs _)

theorem shift : ∀ (x : Sheet X K) (c : ℝ), p.cost (x.shift c) = p.cost x + c := by
  intro x c
  rw [Sheet.shift, cost_mk hp, Price.cost]
  refine le_antisymm (mono hp (x.shape.shift_fmt c) _ _ fun _ _ => le_rfl) ?_
  rw [← EReal.le_sub_iff_add_le (.inl (by simp)) (.inl (by simp)),
    sub_eq_add_neg, ← EReal.coe_neg]
  exact mono hp (x.shape.shift_fmt c).symm _ _ fun i _ => by simp

omit [ScoreAPI] hp in
private theorem pull_indicator (P : Set α) (v : α → K) (C : Cut α) :
    (fun i => P.indicator v (C.e i)) =
    (C.e ⁻¹' P).indicator (fun i => v (C.e i)) := by
  ext i
  by_cases h : C.e i ∈ P <;> simp [h]

theorem mask_le : ∀ {α} (s : SFormat X α) (v : α → K) {P}, s.fmt.IsBox P →
    p.total s (P.indicator v) ≤ p.total s v := by
  intro α s v P h
  refine total_le fun C hc => le_trans ?_ (amount_le hp _ _ hc)
  unfold amount
  rw [pull_indicator]
  exact wExtend_mono (hp.score.mask_le (preimage_box _ h) _ _)

theorem face_le : ∀ {α} (s : SFormat X α) (v : α → K) {ψ}, s.fmt.LocalSum ψ →
    ∀ (r : ℝ), (∀ i, v i ≠ 0 → r ≤ ψ i) →
    p.total s ({i | ψ i = r}.indicator v) ≤ p.total s v := by
  intro α s v ψ h r hr
  refine total_le fun C hc => le_trans ?_ (amount_le hp _ _ hc)
  unfold amount
  rw [pull_indicator]
  exact wExtend_mono (hp.score.face_le _ (s.valid.pull _) (h.pull _) r fun i => hr _)

theorem box_le : ∀ {α β} (s : SFormat X α) (v : α → K) (f : β ↪ α),
    s.fmt.IsBox (Set.range f) → p.total (s.pull f) (v ∘ f) ≤ p.total s v := by
  intro α β s v f h
  refine le_trans ?_ (mask_le hp s v h)
  exact (pad hp f ⟨fun _ _ _ => Iff.rfl,
    fun i => Set.indicator_of_mem (Set.mem_range_self i) _,
    fun j hj => Set.indicator_of_notMem hj _⟩ fun _ _ => rfl).le

theorem prod (s : SFormat X α) (t : SFormat X β) (v : α → K) (w : β → K) :
    p.total (s.prod t) (fun i => v i.1 * w i.2) = p.total s v + p.total t w := by
  have eq (C : Cut α) (D : Cut β) :
      amount p (s.prod t) (fun i => v i.1 * w i.2) (C.prod D) =
        amount p s v C + amount p t w D :=
    (congrArg wExtend (hp.score.prod (fun i => v (C.e i)) (fun i => w (D.e i))
      (s.valid.pull _) (t.valid.pull _))).trans (wExtend_add ..)
  apply le_antisymm
  · refine prod_le hp s.fmt t.fmt fun C D hc hd => ?_
    rw [eq]
    exact add_le_add (amount_le hp _ _ hc) (amount_le hp _ _ hd)
  · refine total_add_le fun C hc => ?_
    rw [add_comm]
    refine total_add_le fun D hd => ?_
    rw [add_comm, ← eq]
    exact amount_le hp _ _ (hc.prod hd)

theorem mul : ∀ x y, p.cost (x*y) = p.cost x + p.cost y := by
  intro x y
  rw [Sheet.mul_def, Sheet.zipWith, cost_mk hp]
  exact prod hp _ _ _ _

theorem finset_prod : ∀ {ι : Type} (s : Finset ι) (x : ι → Sheet X K),
    p.cost (∏ i ∈ s, x i) = ∑ i ∈ s, p.cost (x i) := by
  intro ι s x
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, one hp]
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, mul hp, ih]

theorem sep : τ.side = 0 → ∀ {α} {s : SFormat X α} {v : α → K},
    s.fmt.IsFull → s.fmt.Sep v →
    p.total s v = ⨆ i, (wExtend (τ.charge (v i)) + s.score i) := by
  intro hτ α s v hA hv
  refine le_antisymm (total_le fun C hc => ?_) (iSup_le (entry_le hp s v))
  have full : (s.fmt.pull C.e).IsFull := by
    intro x i j
    obtain ⟨k, e, d⟩ := hA x (C.e i) (C.e j)
    obtain ⟨k, rfl⟩ := hc k (fun y => by
      by_cases hy : y = x
      · exact ⟨_, C.mem i, hy.symm ▸ e⟩
      · exact ⟨_, C.mem j, d y hy⟩)
    exact ⟨k, e, d⟩
  have vsep : (s.fmt.pull C.e).Sep (fun i => v (C.e i)) :=
    fun x _ _ _ _ h k => hv x _ _ _ _ h k
  rw [amount, hp.score.sep hτ full vsep (s.valid.pull _), wExtend_iSup]
  simp only [wExtend_add, wExtend_coe]
  exact iSup_le fun i => le_iSup_of_le (C.e i) le_rfl

end OAI.NumberTheory.Langlands.Tensor.SheetProof
