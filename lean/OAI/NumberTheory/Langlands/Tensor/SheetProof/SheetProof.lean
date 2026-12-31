module

public import OAI.NumberTheory.Langlands.Tensor.SheetAPI
public import OAI.NumberTheory.Langlands.Tensor.PlacementAPI
public import OAI.NumberTheory.Langlands.Tensor.ScoresAPI
import OAI.NumberTheory.Langlands.Tensor.Price.Law.Placement
import OAI.NumberTheory.Langlands.Tensor.Dilate
import OAI.NumberTheory.Langlands.Tensor.SheetProof.BasicProof
import OAI.NumberTheory.Langlands.Tensor.ESoftOps
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge
import OAI.NumberTheory.Langlands.Tensor.Calc

/-! # Proof of the remaining sheet price rules

Our inputs are interfaces for finite-tensor prices with scores (`ScoreAPI`),
placement convexity (`PlacementAPI`), and translation invariance for those
prices under appropriate assumptions.

* Compute direct sums on finite cuts respecting the sum decomposition,
  then pass through extended-real soft sums by monotone convergence.
* Linear operations on infinite sheets (nonarchimedean). Slice by arbitrary
  finite boxes on the result side. On product formats, it's enough to take
  boxes themselves product-shaped. Capture the fibers needed for these cuts
  in a finite box on each of the inputs, then apply the finite rule.
* Convexity under placement/cost interpolation follows on each finite cut
  that is a box in the common format before placement; these again suffice.

## Direct sums on sheets
-/

noncomputable section

open OAI.Analysis.Langlands

namespace OAI.NumberTheory.Langlands.Tensor.SheetProof

variable {X Y K α β γ : Type} [Field K]

variable {ι : Type}

theorem pullOn (C : Cut α) {A : Format X α} {s} (h : A.On s) :
    (A.pull C.e).On s :=
  fun _ hx _ _ => h hx _ _

namespace Cut

variable {α : ι → Type}

def sigma (t : Finset ι) (C : ∀ i : t, Cut (α i)) : Cut (Σ i, α i) where
  ι := Σ i, (C i).ι
  e := ⟨fun j => ⟨_, (C j.1).e j.2⟩, by
    rintro ⟨⟨i, hi⟩, a⟩ ⟨⟨j, _⟩, b⟩ e
    cases congrArg Sigma.fst e
    cases (C ⟨i, hi⟩).e.injective (sigma_mk_injective e)
    rfl⟩

variable (t : Finset ι) (C : ∀ i : t, Cut (α i)) (s : Finset X) (hs : s.Nonempty)
  (A : ∀ i, Format X (α i)) (hA : ∀ i, (A i).On s)

theorem pull_sigma :
    (Format.direct s hs A hA).pull (sigma t C).e =
      Format.direct s hs (fun i : t => (A i).pull (C i).e)
        (fun _ => pullOn _ (hA _)) := by
  refine Format.ext fun x => ?_
  rintro ⟨⟨i, hi⟩, a⟩ ⟨⟨j, hj⟩, b⟩
  erw [Format.pull_eqAt]
  by_cases hij : i = j
  · subst j
    conv_rhs => rw [Format.direct_eqAt_same, Format.pull_eqAt]
    exact Format.direct_eqAt_same ..
  · constructor <;> intro h hx
    · exact (hij (Format.direct_eqAt_tag _ _ _ _ _ _ _ hx h)).elim
    · exact (hij (congrArg Subtype.val (Format.direct_eqAt_tag _ _ _ _ _ _ _ hx h))).elim

theorem good_sigma (hc : ∀ i : t, (C i).Good (A i)) :
    (sigma t C).Good (Format.direct s hs A hA) := by
  rintro ⟨i, a⟩ h
  obtain ⟨y, hy⟩ := hs
  obtain ⟨_, ⟨⟨⟨j, hj⟩, b⟩, rfl⟩, e⟩ := h y
  cases Format.direct_eqAt_tag _ _ _ _ _ _ _ hy e
  have ha : a ∈ (C ⟨i, hj⟩).set := by
    refine hc ⟨i, hj⟩ a fun x => ?_
    by_cases hx : x ∈ s
    · obtain ⟨_, ⟨⟨⟨k, hk⟩, c⟩, rfl⟩, e⟩ := h x
      cases Format.direct_eqAt_tag _ _ _ _ _ _ _ hx e
      exact ⟨_, (C _).mem c, (Format.direct_eqAt_same ..).mp e⟩
    · exact ⟨_, (C _).mem b, hA i hx _ _⟩
  obtain ⟨c, rfl⟩ := ha
  exact ⟨⟨_, c⟩, rfl⟩

theorem cofinal_sigma (E : Cut (Σ i, α i)) :
    ∃ (u : Finset ι) (D : ∀ i : u, Cut (α i)), (∀ i : u, (D i).Good (A i)) ∧
      E.set ⊆ (sigma u D).set := by
  let u := (E.fin.image Sigma.fst).toFinset
  choose D hd hD using fun i : u =>
    cofinal (A i) (E.fin.preimage (sigma_mk_injective (i := i.val)).injOn)
  refine ⟨u, D, hd, ?_⟩
  rintro ⟨i, a⟩ h
  have hi : i ∈ u := (Set.Finite.mem_toFinset _).mpr ⟨_, h, rfl⟩
  obtain ⟨b, rfl⟩ := hD ⟨i, hi⟩ (show (⟨i, a⟩ : Σ i, α i) ∈ E.set from h)
  exact ⟨⟨_, b⟩, rfl⟩

end Cut

variable [ScoreAPI] {p : Price X K} {τ} (hp : p.Law τ)

include hp

theorem total_direct {α : ι → Type}
    (s : Finset X) (hs : s.Nonempty)
    (a : ∀ i, SFormat X (α i)) (ha : ∀ i, (a i).fmt.On s)
    (v : ∀ i, α i → K) :
    p.total (.direct s hs a ha) (fun j => v j.1 j.2) =
      esoft (p.width τ s + τ.side) (fun i => p.total (a i) (v i)) := by
  have eq (t : Finset ι) (C : ∀ i : t, Cut (α i)) :
      amount p (.direct s hs a ha) (fun j => v j.1 j.2) (.sigma t C) =
        esoft (p.width τ s + τ.side) (fun i : t => amount p (a i) (v i) (C i)) := by
    unfold amount
    rw [SFormat.direct_fmt, Cut.pull_sigma]
    exact (congrArg wExtend (hp.score.direct s hs _ _
      (fun (i : t) j => v i ((C i).e j)) _ (fun i => (a i).valid.pull (C i).e))).trans
      (wExtend_soft _ _)
  apply le_antisymm
  · refine total_le fun E he => ?_
    obtain ⟨t, C, hc, hE⟩ := Cut.cofinal_sigma (fun i => (a i).fmt) E
    refine (amount_mono hp he hE).trans ?_
    rw [eq]
    exact esoft_mono_of_injective _ _ Subtype.val_injective (fun i => amount_le hp _ _ (hc i))
  · refine esoft_le_of_finite fun t => ?_
    have (i : t) : Nonempty {C : Cut (α i) // C.Good (a i).fmt} := by
      obtain ⟨C, hc, _⟩ := Cut.cofinal (a i).fmt Set.finite_empty
      exact ⟨⟨C, hc⟩⟩
    conv_lhs =>
      arg 2; ext i
      rw [total_eq hp]
    rw [esoft_iSup_choices]
    refine iSup_le fun C => ?_
    rw [← eq t (fun i => (C i).1)]
    exact amount_le hp _ _ (Cut.good_sigma _ _ _ hs _ ha fun i => (C i).2)

theorem direct : ∀ {ι} [Countable ι] (s : Finset X) (hs : s.Nonempty) (x : ι → Sheet X K) hx,
    p.cost (.direct s hs x hx) =
      esoft (p.width τ s + τ.side) (fun i => p.cost (x i)) := by
  intro ι _ s hs x hx
  rw [Sheet.direct, cost_mk hp]
  exact total_direct hp s hs _ _ (fun i => (x i).val)

theorem diag : ∀ {α} (s : Finset X) (hs : s.Nonempty) (v : α → K) (σ : α → ℝ),
    p.total (.diag s hs σ) v =
      esoft (p.width τ s + τ.side) (fun i => wExtend (τ.charge (v i)) + σ i) := by
  intro α s hs v σ
  let f (i) := wExtend (τ.charge (v i)) + σ i
  have eq (C : Cut α) :
      amount p (.diag s hs σ) v C =
        esoft (p.width τ s + τ.side) (fun i => f (C.e i)) := by
    rw [amount, SFormat.diag_fmt, C.pull_diag, hp.score.diag, wExtend_soft]
    simp only [f, wExtend_add, wExtend_coe, SFormat.diag_score]
  apply le_antisymm
  · exact total_le (fun C _ => (eq C).le.trans
      (esoft_mono_of_injective _ C.e C.e.injective fun _ => le_rfl))
  · refine esoft_le_of_finite fun t => ?_
    let C := Cut.ofSet _ t.finite_toSet
    exact (eq C).ge.trans (amount_le hp _ _ (C.good_diag s hs))

theorem sum_le : ∀ {ι α : Type} [Finite ι] (s : Finset X), s.Nonempty →
    ∀ (a : SFormat X α), a.fmt.On s → ∀ (v : ι → α → K),
    p.total a (fun j => ∑ᶠ i, v i j) ≤
      esoft (p.width τ s + (s.card + 1) * τ.side) (fun i => p.total a (v i)) := by
  intro ι α _ s hs a ha v
  refine total_le fun C hc => ?_
  refine (wExtend_mono (hp.score.sum_le s hs (pullOn C ha)
    (fun i j => v i (C.e j)) (a.valid.pull _))).trans ?_
  rw [wExtend_soft]
  exact esoft_mono (fun _ => amount_le hp _ _ hc)

end OAI.NumberTheory.Langlands.Tensor.SheetProof

/-! ## Linear operations on sheets in the nonarchimedean case -/

namespace OAI.NumberTheory.Langlands.Tensor.SheetProof

variable {X Y K α β γ : Type} [Field K]

theorem finsum_cut (v : α → K) {f : β → α} (hf : Function.Injective f)
    (h : ∀ i, v i ≠ 0 → i ∈ Set.range f) :
    ∑ᶠ j, v (f j) = ∑ᶠ i, v i := by
  rw [← finsum_mem_range hf, finsum_mem_def]
  exact finsum_congr fun i => by
    by_cases hi : i ∈ Set.range f
    · exact Set.indicator_of_mem hi _
    · rw [Set.indicator_of_notMem hi]; exact (not_ne_iff.mp (mt (h i) hi)).symm

private theorem capture (A : Format X α) [Finite β] {v : β → α → K}
    (h : ∀ j, {i | v j i ≠ 0}.Finite) :
    ∃ C : Cut α, C.Good A ∧ ∀ j, ∑ᶠ i, v j (C.e i) = ∑ᶠ i, v j i := by
  obtain ⟨C, hc, hC⟩ := Cut.cofinal A (Set.finite_iUnion h)
  exact ⟨C, hc, fun j => finsum_cut _ C.e.injective fun i hi =>
    hC (Set.mem_iUnion.mpr ⟨j, hi⟩)⟩

variable [ScoreAPI] {p : Price X K} {τ} (hp : p.Law τ)

include hp

theorem push_le : τ.side = 0 → ∀ {α β} (s : SFormat X α) (t : SFormat X β)
    (v : α → K) (f : α → β),
    (∀ x i j, v i ≠ 0 → v j ≠ 0 → s.fmt.eqAt x i j → t.fmt.eqAt x (f i) (f j)) →
    (∀ i, v i ≠ 0 → t.score (f i) ≤ s.score i) →
    (∀ j, {i | f i = j ∧ v i ≠ 0}.Finite) →
    p.total t (fun j => ∑ᶠ i : {i // f i = j}, v i) ≤ p.total s v := by
  intro hτ α β s t v f hf hs hfin
  refine total_le fun B hb => ?_
  -- Choose enough source entries to cover all fibers above B.
  obtain ⟨C, hc, hC⟩ := Cut.cofinal s.fmt (B.fin.biUnion fun j _ => hfin j)
  obtain ⟨D, _, hD⟩ := Cut.cofinal t.fmt (B.fin.union (C.fin.image f))
  choose g hg using show ∀ i, ∃ j, D.e j = f (C.e i) from
    fun i => hD (.inr ⟨_, C.mem i, rfl⟩)
  let w (j) := ∑ᶠ i : {i // g i = j}, v (C.e i)
  have hw (j) (hj : D.e j ∈ B.set) :
      w j = ∑ᶠ i : {i // f i = D.e j}, v i := by
    let l : {i // g i = j} → {i // f i = D.e j} := fun i =>
      ⟨C.e i, by rw [← hg, i.2]⟩
    refine finsum_cut (f := l) (fun i : {i // f i = D.e j} => v i) ?_ ?_
    · exact fun i k e => Subtype.ext (C.e.injective (congrArg Subtype.val e))
    · rintro ⟨i, hi⟩ h
      obtain ⟨k, rfl⟩ := hC (Set.mem_iUnion₂.mpr ⟨_, hj, hi, h⟩)
      exact ⟨⟨k, D.e.injective ((hg k).trans hi)⟩, rfl⟩
  refine (amount_mono_aux hp hb (fun _ h => hD (.inl h)) w hw).trans ?_
  refine le_trans ?_ (amount_le hp s v hc)
  refine wExtend_mono (hp.score.push_le hτ _ (fun i => v (C.e i)) g _
    (s.valid.pull _) ?_ ?_)
  · simp only [Format.pull_eqAt, hg]
    exact fun x i k => hf _ _ _
  · intro i hi
    rw [hg]
    exact hs _ hi

theorem contract : τ.side = 0 → ∀ {α β γ}
    (A : Format X α) (B : Format X β) (C : Format X γ)
    {s : SFormat X (α × γ)} {t : SFormat X (γ × β)} {u : SFormat X (α × β)},
    s.fmt = A.prod C → t.fmt = C.prod B → u.fmt = A.prod B →
    ∀ (v : α × γ → K) (w : γ × β → K),
    (∀ i j, {k | v (i, k) * w (k, j) ≠ 0}.Finite) →
    (∀ i j k, v (i, k) * w (k, j) ≠ 0 → u.score (i, j) ≤ s.score (i, k) + t.score (k, j)) →
    p.total u (fun ij => ∑ᶠ k, v (ij.1, k) * w (k, ij.2)) ≤ p.total s v + p.total t w := by
  intro hτ α β γ A B C s t u hs ht hu v w hfin h
  refine prod_le hp A B fun I J hi hj => ?_
  obtain ⟨L, hl, he⟩ := capture C
    (v := fun ij : I.ι × J.ι => fun k => v (I.e ij.1, k) * w (k, J.e ij.2)) (fun _ => hfin _ _)
  refine le_trans ?_ (add_le_add (amount_le hp s v (hs.symm ▸ hi.prod hl))
    (amount_le hp t w (ht.symm ▸ hl.prod hj)))
  unfold amount
  rw [hs, ht, hu, ← wExtend_add]
  have hv := s.valid.pull (I.prod L).e
  have hw := t.valid.pull (L.prod J).e
  rw [hs] at hv
  rw [ht] at hw
  have H := hp.score.contract hτ (A := A.pull I.e) (B := B.pull J.e) (C := C.pull L.e)
    (fun ik => v (I.e ik.1, L.e ik.2)) (fun kj => w (L.e kj.1, J.e kj.2))
    (fun ij => u.score (I.e ij.1, J.e ij.2)) hv hw (fun i j k => h _ _ _)
  rw [funext he] at H
  exact wExtend_mono H

omit hp [ScoreAPI] in
private theorem pull_single_prod (x : X) (C : Format X γ) (I : Cut α) (L : Cut γ) :
    ((Format.single x).prod C).pull (I.prod L).e = (Format.single x).prod (C.pull L.e) :=
  congrArg (fun A => A.prod (C.pull L.e)) (I.pull_single x)

theorem matrix_le : τ.side = 0 → ∀ {α β γ}
    (x : X) (C : Format X γ) {s : SFormat X (α × γ)} {t : SFormat X (β × γ)},
    s.fmt = (Format.single x).prod C → t.fmt = (Format.single x).prod C →
    ∀ (v : α × γ → K) (M : Matrix β α K) (c : WithBot ℝ),
    (∀ j k, {i | M j i * v (i, k) ≠ 0}.Finite) →
    (∀ i j k, v (i, k) ≠ 0 → τ.charge (M j i) + t.score (j, k) ≤ ↑(s.score (i, k)) + c) →
    p.total t (act M v) ≤ p.total s v + wExtend c := by
  intro hτ α β γ x C s t hs ht v M c hfin h
  refine prod_le hp (.single x) C fun J L _ hl => ?_
  obtain ⟨I, hi, he⟩ := capture (.single x)
    (v := fun jk : J.ι × L.ι => fun i => M (J.e jk.1) i * v (i, L.e jk.2)) (fun _ => hfin _ _)
  refine le_trans ?_ (add_le_add (amount_le hp s v (hs.symm ▸ hi.prod hl)) le_rfl)
  unfold amount
  rw [hs, ht, pull_single_prod, pull_single_prod, ← wExtend_add]
  have hv := s.valid.pull (I.prod L).e
  rw [hs, pull_single_prod] at hv
  have H := hp.score.matrix_le hτ x (fun ik => v (I.e ik.1, L.e ik.2))
    (M.submatrix J.e I.e) (fun jk => t.score (J.e jk.1, L.e jk.2)) c hv (fun i j k => h _ _ _)
  have eq : act (M.submatrix J.e I.e) (fun ik => v (I.e ik.1, L.e ik.2)) =
      fun jk => act M v (J.e jk.1, L.e jk.2) := funext he
  rw [eq] at H
  exact wExtend_mono H

theorem swap (s : SFormat X α) (t : SFormat X β) (v : α × β → K) :
    p.total (s.prod t) v = p.total (t.prod s) (fun i => v (i.2, i.1)) :=
  reindex hp (.prodComm _ _) ⟨fun _ _ _ => and_comm, fun _ => add_comm .., fun _ => rfl⟩

theorem pack_contract : τ.side = 0 → ∀ {ι} [Countable ι]
    (x y : Sheet X (ι → K)) (I : Format X ι),
    (∀ v ∈ x.values, ∀ w ∈ y.values, {i | v i * w i ≠ 0}.Finite) →
    p.cost (x.zipWith y (fun v w => ∑ᶠ i, v i * w i)) ≤
      p.cost (x.pack I) + p.cost (y.pack I) := by
  intro hτ ι _ x y I hfin
  induction x using Sheet.inductionOn with | _ s v =>
  induction y using Sheet.inductionOn with | _ t w =>
  rw [Sheet.values_mk, Sheet.values_mk] at hfin
  rw [Sheet.zipWith_mk, Sheet.pack_mk, Sheet.pack_mk, cost_mk hp, cost_mk hp, cost_mk hp,
    swap hp t]
  refine contract hp hτ s.fmt t.fmt I (s.prod_fmt _) (SFormat.prod_fmt _ _) (s.prod_fmt _)
    (fun i => v i.1 i.2) (fun i => w i.2 i.1)
    (fun i j => hfin _ (Set.mem_range_self _) _ (Set.mem_range_self _)) ?_
  simp

theorem pack_matrix : τ.side = 0 → ∀ {ι κ} [Finite ι] [Countable κ]
    (x : Sheet X (ι → K)) (z : X) (M : Matrix κ ι K), (∀ j i, τ.abs (M j i) ≤ 1) →
    p.cost ((x.map fun v j => ∑ᶠ i, M j i * v i).pack (.single z)) ≤
      p.cost (x.pack (.single z)) := by
  intro hτ ι κ _ _ x z M hM
  induction x using Sheet.inductionOn with | _ s v =>
  rw [Sheet.map_mk, Sheet.pack_mk, Sheet.pack_mk, cost_mk hp, cost_mk hp, swap hp s, swap hp s]
  refine le_trans (matrix_le hp hτ z s.fmt (SFormat.prod_fmt (.zero (.single z)) s)
    (SFormat.prod_fmt (.zero (.single z)) s) (fun i => v i.2 i.1) M 0 (fun _ _ => Set.toFinite _) ?_)
    (by rw [wExtend_zero, add_zero])
  intro i j k _
  have h : τ.charge (M j i) ≤ 0 := by rw [τ.charge_le_iff, τ.size_zero]; exact hM j i
  exact le_trans (add_le_add h le_rfl) (add_comm ..).le

theorem forget (hτ : τ.side = 0) (s t : SFormat X α) (v : α → K)
    (hf : ∀ x i j, s.fmt.eqAt x i j → t.fmt.eqAt x i j)
    (hs : ∀ i, t.score i ≤ s.score i) :
    p.total t v ≤ p.total s v := by
  have h := push_le hp hτ s t v id (fun x i j _ _ => hf x i j) (fun i _ => hs i)
    (fun j => (Set.finite_singleton j).subset fun _ h => h.1)
  refine le_trans (le_of_eq (congrArg (p.total t) (funext fun j => ?_))) h
  rw [finsum_eq_single _ ⟨j, rfl⟩]
  exact fun i hi => (hi (Subtype.ext i.2)).elim

private theorem diag_le [Finite α] (hτ : τ.side = 0) (s : Finset X) hs :
    p.total (.zero (.diag s hs)) (fun _ : α => 1) ≤
      ↑(p.width τ s * Real.log (Nat.card α)) := by
  rw [finite hp, SFormat.zero_fmt, hp.score.diag, hτ, add_zero]
  simp only [τ.charge_one, zero_add, SFormat.zero_score, WithBot.coe_zero]
  rw [← wExtend_coe, wExtend_le]
  simpa only [zero_add] using soft_le (f := fun _ : α => 0) (hp.width_nonneg s) (fun _ => le_rfl)

theorem pack_diag : τ.side = 0 → ∀ {ι} [Finite ι] (x : Sheet X (ι → K))
    (s : Finset X) (hs : s.Nonempty) (z : X), z ∈ s →
    p.cost (x.pack (.single z)) ≤ p.cost (x.pack (.diag s hs)) ∧
    p.cost (x.pack (.diag s hs)) ≤
      p.cost (x.pack (.single z)) + ↑(p.width τ s * Real.log (Nat.card ι)) := by
  intro hτ ι _ x s hs z hz
  induction x using Sheet.inductionOn with | @mk α _ a v =>
  rw [Sheet.pack_mk, Sheet.pack_mk, cost_mk hp, cost_mk hp]
  let B : Format X ι := .diag s hs
  let C : Format X ι := .single z
  have hBC x i j : B.eqAt x i j → C.eqAt x i j := by
    rw [show C = .single z from rfl, Format.single_eqAt]
    rintro h rfl
    exact h hz
  refine ⟨forget hp hτ _ _ _ (fun x _ _ h => ⟨h.1, hBC x _ _ h.2⟩) (fun _ => le_rfl), ?_⟩
  classical
  let δ (i : ι × ι) : K := if i.1 = i.2 then 1 else 0
  have hc := contract hp hτ a.fmt B C (a.prod_fmt (.zero C))
    (SFormat.zero_fmt (C.prod B)) (a.prod_fmt (.zero B)) (fun i => v i.1 i.2) δ
    (fun _ _ => Set.toFinite _) (by simp)
  let := Fintype.ofFinite ι
  simp [δ, finsum_eq_sum_of_fintype] at hc
  refine hc.trans (add_le_add le_rfl ?_)
  refine le_trans ?_ (diag_le hp hτ s hs)
  refine (pad hp (fun i => (i, i)) ?_ (fun _ _ => rfl)).ge
  refine ⟨fun x i j => and_iff_right_of_imp (hBC x i j), by simp, ?_⟩
  rintro ⟨i, j⟩ hij
  exact ite_eq_right (fun h : i = j => hij ⟨_, Prod.ext rfl h⟩)

end OAI.NumberTheory.Langlands.Tensor.SheetProof

/-! ## Placement results and proof of all sheet price rules -/

namespace OAI.NumberTheory.Langlands.Tensor.SheetProof

variable {X Y K α : Type} [Field K]

private theorem extend_nonneg_mul {r : ℝ} (hr : 0 ≤ r) (x : WithBot ℝ) :
    wExtend ((r : WithBot ℝ) * x) = (r : EReal) * wExtend x := by
  rcases hr.eq_or_lt with rfl | h
  · simp
  · exact wExtend_pos_mul h x

private theorem extend_blend {q x y : WithBot ℝ} {cx cy : EReal}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : wExtend x ≤ cx) (hy : wExtend y ≤ cy)
    (h : q ≤ ↑a * x + ↑b * y) :
    wExtend q ≤ ↑a * cx + ↑b * cy := by
  apply (wExtend_mono h).trans
  rw [wExtend_add, extend_nonneg_mul ha, extend_nonneg_mul hb]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (EReal.coe_nonneg.mpr ha))
    (mul_le_mul_of_nonneg_left hy (EReal.coe_nonneg.mpr hb))

variable [ScoreAPI] {p : Price X K} {τ} (hp : p.Law τ)

include hp

theorem convex : ∀ {α} {s t : SFormat X α} (h : s.fmt = t.fmt)
    (v : α → K) {a b : ℝ}, 0 ≤ a → 0 ≤ b → a+b = 1 →
    p.total (s.mix t h a b) v ≤ (a : EReal) * p.total s v + (b : EReal) * p.total t v := by
  intro α s t he v a b ha hb hab
  -- unify formats
  rcases s with ⟨A, f, hf⟩
  rcases t with ⟨B, g, hg⟩
  cases he
  exact total_le fun C hc => extend_blend ha hb (amount_le hp _ _ hc) (amount_le hp _ _ hc)
    (hp.score.convex _ (hf.pull _) (hg.pull _) ha hb hab)

private theorem cofinal_le (A : Format Y α) {s : SFormat X α} {v : α → K} {d : EReal}
    (h : ∀ C : Cut α, C.Good A → amount p s v C ≤ d) :
    p.total s v ≤ d := by
  refine total_le fun C hc => ?_
  obtain ⟨D, hd, hD⟩ := Cut.cofinal A C.fin
  exact (amount_mono hp hc hD).trans (h D hd)

variable [PlacementAPI]

theorem blend : τ.side = 0 → ∀ [AddCommGroup X] [Module ℝ X], p.FlatGap τ →
    ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a+b = 1 →
    ∀ {x y z}, Sheet.Blend a b x y z →
    p.cost z ≤ (a : EReal) * p.cost x + (b : EReal) * p.cost y := by
  intro hτ _ _ hg a b ha hb hab _ _ _ h
  cases h with
  | mk s t he x y v =>
    rcases s with ⟨A, f, hf⟩
    rcases t with ⟨B, g, hg'⟩
    cases he
    rw [cost_mk hp, cost_mk hp, cost_mk hp]
    refine cofinal_le hp A fun C hc => extend_blend ha hb (amount_le hp _ _ (hc.map x))
      (amount_le hp _ _ (hc.map y))
      (hp.score_convex hτ _ (hf.pull _) (hg'.pull _) x y (fun i => a • x i + b • y i)
        ha hb hab ?_ ?_)
    · intro i
      simpa only [← add_smul, hab, one_smul, hg.smul, abs_of_nonneg hb]
        using hg.add (a • x i) (b • x i) (b • y i)
    · intro i
      rw [add_comm]
      simpa only [← add_smul, show b + a = 1 from (add_comm ..).trans hab, one_smul,
        hg.smul, abs_of_nonneg ha] using hg.add (b • y i) (a • x i) (a • y i)

public theorem sheetLaw (translation : τ.side = 0 →
    ∀ [AddCommGroup X] [Module ℝ X], p.FlatGap τ →
    ∀ {α} [Finite α] (z : X) (A : Format X α) (v : α → K),
      p.eval (A.map (z + ·)) v = p.eval A v) :
    p.SheetLaw τ where
  cost_mk := cost_mk hp
  finite := finite hp
  raw := raw hp
  bot_iff := bot_iff hp
  pad := pad hp
  entry_le := entry_le hp
  mono := mono hp
  face_le := face_le hp
  mask_le := mask_le hp
  box_le := box_le hp
  shift := shift hp
  singleton := singleton hp
  one := one hp
  mul := mul hp
  finset_prod := finset_prod hp
  diag := diag hp
  direct := direct hp
  sum_le := sum_le hp
  convex := convex hp
  blend := blend hp
  sep := sep hp
  push_le := push_le hp
  contract := contract hp
  pack_contract := pack_contract hp
  matrix_le := matrix_le hp
  pack_matrix := pack_matrix hp
  pack_diag := pack_diag hp
  translate := by
    intro hτ _ _ hg x z
    have he : p.along (z + ·) = p :=
      Price.ext (fun A v => by rw [Price.along_eval, translation hτ hg])
    rw [Sheet.place, cost_mk hp, ← p.along_total_injective (add_right_injective z), he]
    rfl

end OAI.NumberTheory.Langlands.Tensor.SheetProof
