module

public import OAI.NumberTheory.RankCircuits.XL.Silk.Defs
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Samples
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Silk

variable {F : Type*} [Field F] {G : Type*} [Group G] [MulSemiringAction G F]

/-- Invariance under every element of the subgroup. -/
def Quiet (H : Subgroup G) (x : F) : Prop := ∀ ⦃g⦄, g ∈ H → g • x = x

/-- Stability. -/
def Stays (H : Subgroup G) (R : Span F) : Prop :=
  ∀ ⦃g⦄, g ∈ H → ∀ ⦃x⦄, x ∈ R → g • x ∈ R

/-- Invariants in R (R need not be stable). -/
def hush (H : Subgroup G) (R : Span F) : Span F :=
  Span.ofPred (fun x => x ∈ R ∧ Quiet H x)
    ⟨zero_mem R, fun _ _ => smul_zero _⟩
    fun _ _ hx hy => ⟨sub_mem hx.1 hy.1, fun _ hg => by rw [smul_sub, hx.2 hg, hy.2 hg]⟩

variable {H : Subgroup G} {R S : Span F} {x y : F}

lemma mem_hush : x ∈ hush H R ↔ x ∈ R ∧ Quiet H x := Span.mem_ofPred

lemma box_hush (H : Subgroup G) (h : Box R) : Box (hush H R) where
  one := Span.one_le.mpr (mem_hush.mpr ⟨h.one_mem, fun _ _ => smul_one _⟩)
  over := Span.mul_le.mpr fun _ _ hx hy => by
    rw [mem_hush] at *
    exact ⟨h.mul_mem hx.1 hy.1, fun _ hg => by rw [smul_mul', hx.2 hg, hy.2 hg]⟩

/-- Only finitely many actions on R. -/
def Rolls (H : Subgroup G) (R : Span F) : Prop :=
  ((fun g : G => fun x : (R : Set F) => g • x.val) '' H).Finite

/-- Representatives for actions on R. -/
structure Tab (H : Subgroup G) (R : Span F) (t : Finset G) : Prop where
  one : 1 ∈ t
  mem : ∀ ⦃g⦄, g ∈ t → g ∈ H
  get : ∀ ⦃g⦄, g ∈ H → ∃ h ∈ t, ∀ ⦃x⦄, x ∈ R → g • x = h • x
  sep : ∀ ⦃g⦄, g ∈ t → ∀ ⦃h⦄, h ∈ t → (∀ ⦃x⦄, x ∈ R → g • x = h • x) → g = h

lemma Rolls.tab (h : Rolls H R) : ∃ t, Tab H R t := by
  obtain ⟨t, one, mem, get, sep⟩ := samples_with h H.one_mem
  refine ⟨t, one, mem, fun _ hg => ?_, fun _ hg _ hk eq => sep hg hk ?_⟩
  · obtain ⟨k, hk, eq⟩ := get hg
    exact ⟨k, hk, fun x hx => congrFun eq ⟨x,hx⟩⟩
  · exact funext fun x => eq x.property

lemma Rolls.of_code {β : Type*} {c : G → β} (h : (c '' H).Finite)
    (sep : ∀ ⦃g⦄, g ∈ H → ∀ ⦃k⦄, k ∈ H → c g = c k → ∀ ⦃x⦄, x ∈ R → g • x = k • x) :
    Rolls H R :=
  finite_via h fun _ hg _ hk e => funext fun x => sep hg hk e x.property

lemma Rolls.mono (h : Rolls H R) {J : Subgroup G} (hj : J ≤ H) (hs : S ≤ R) :
    Rolls J S :=
  of_code (h.subset (Set.image_mono hj))
    fun _ _ _ _ e x hx => congrFun e ⟨x,hs hx⟩

lemma Rolls.finite (h : Rolls H R) {β : Type*} {f : G → β}
    (hf : ∀ ⦃g⦄, g ∈ H → ∀ ⦃k⦄, k ∈ H →
      (∀ ⦃x⦄, x ∈ R → g • x = k • x) → f g = f k) :
    (f '' H).Finite :=
  finite_via h fun _ hg _ hk e => hf hg hk fun x hx => congrFun e ⟨x,hx⟩

lemma Rolls.orbit (h : Rolls H R) (hx : x ∈ R) : ((fun g : G => g • x) '' H).Finite :=
  h.finite fun _ _ _ _ e => e hx

variable {t : Finset G}

/-- Bound by any finite encoding. -/
lemma Tab.bound (ht : Tab H R t) {ι : Type*} [Fintype ι] (P : G → ι → Prop)
    (total : ∀ ⦃g⦄, g ∈ H → ∃ i, P g i)
    (sep : ∀ ⦃g⦄, g ∈ H → ∀ ⦃k⦄, k ∈ H → ∀ ⦃i⦄, P g i → P k i →
      ∀ ⦃x⦄, x ∈ R → g • x = k • x) :
    t.card ≤ Fintype.card ι := by
  choose i hi using fun g : t => total (ht.mem g.property)
  rw [← Fintype.card_coe]
  exact Fintype.card_le_of_injective i fun g k e =>
    Subtype.ext (ht.sep g.property k.property (sep (ht.mem g.property) (ht.mem k.property)
      (hi g) (e.symm ▸ hi k)))

lemma Tab.trace (ht : Tab H R t) (hx : x ∈ R) :
    Quiet H (∑ g ∈ t, g • x) := by
  intro k hk
  choose j hj e using fun g (hg : g ∈ t) => ht.get (H.mul_mem hk (ht.mem hg))
  change MulSemiringAction.toRingHom G F k (∑ g ∈ t, g • x) = _
  rw [map_sum]
  refine Finset.sum_bij j hj ?_ ?_ ?_
  · intro g hg g' hg' he
    refine ht.sep hg hg' fun y hy => ?_
    apply MulAction.injective k
    beta_reduce
    rw [← mul_smul, ← mul_smul, e g hg hy, e g' hg' hy, he]
  · intro i hi
    obtain ⟨g,hg,eq⟩ := ht.get (H.mul_mem (H.inv_mem hk) (ht.mem hi))
    refine ⟨g,hg, ht.sep (hj g hg) hi fun y hy => ?_⟩
    rw [← e g hg hy, mul_smul, ← eq hy, mul_smul, smul_inv_smul]
  · intro g hg
    change k • (g • x) = _
    rw [← mul_smul, e g hg hx]

/-- Product over a whole orbit (without repetition). In particular if
there is only one non-unit in the orbit this is a unit times that element. -/
lemma quiet_product (h : ((fun g : G => g • x) '' H).Finite) :
    ∃ rest : Finset F, (∀ ⦃y⦄, y ∈ rest → y ≠ x ∧ ∃ g ∈ H, g • x = y) ∧
      Quiet H (x * (∏ y ∈ rest, y)) := by
  classical
  refine ⟨h.toFinset.erase x, fun y hy => ?_, ?_⟩
  · rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hy
    exact hy
  have hx : x ∈ h.toFinset := h.mem_toFinset.mpr ⟨1,H.one_mem, one_smul _ _⟩
  rw [Finset.mul_prod_erase _ (fun x => x) hx]
  have step {k : G} (hk : k ∈ H) {y} (hy : y ∈ h.toFinset) : k • y ∈ h.toFinset := by
    obtain ⟨g,hg,rfl⟩ := h.mem_toFinset.mp hy
    exact h.mem_toFinset.mpr ⟨k*g, H.mul_mem hk hg, mul_smul ..⟩
  intro k hk
  change MulSemiringAction.toRingHom G F k (∏ y ∈ _, y) = _
  rw [map_prod]
  exact Finset.prod_bij (fun y _ => k • y) (fun _ => step hk)
    (fun _ _ _ _ e => MulAction.injective k e)
    (fun y hy => ⟨k⁻¹ • y, step (H.inv_mem hk) hy, smul_inv_smul k y⟩)
    (fun _ _ => rfl)

/-- Avoidance (at most one forbidden index per condition). -/
lemma avoid {α ι : Type*} [Infinite α] (t : Finset ι) (p : ι → α → Prop)
    (h : ∀ i ∈ t, ∀ a b, a ≠ b → ¬p i a → ¬p i b → False) :
    ∃ a, ∀ i ∈ t, p i a := by
  have hf : (⋃ i ∈ t, {a | ¬p i a}).Finite :=
    t.finite_toSet.biUnion fun i hi => Set.Subsingleton.finite fun a ha b hb =>
      not_ne_iff.mp fun hn => h i hi a b hn ha hb
  obtain ⟨a,ha⟩ := hf.exists_notMem
  exact ⟨a,fun i hi => of_not_not fun e => ha (Set.mem_biUnion hi e)⟩

variable [CharZero F]

private lemma primitive (h : ∀ g ∈ t, ∃ x ∈ R, g • x ≠ x) :
    ∃ x ∈ R, ∀ g ∈ t, g • x ≠ x := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | @insert g t _ ih =>
    obtain ⟨x,hx,s⟩ := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    obtain ⟨y,hy,r⟩ := h g (Finset.mem_insert_self ..)
    obtain ⟨a,ha⟩ := avoid (insert g t) (fun k (a : ℕ) =>
      k • (x + a • y) ≠ x + a • y) (by
        intro k hk a b hn ha hb
        rw [not_ne_iff, smul_add, smul_comm k] at ha hb
        simp only [nsmul_eq_mul] at ha hb
        have hh := congrArg₂ (· - ·) ha hb
        rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub,
          ← sub_mul, ← sub_mul] at hh
        have hky := mul_left_cancel₀ (sub_ne_zero.mpr (Nat.cast_injective.ne hn)) hh
        rcases Finset.mem_insert.mp hk with rfl|hk
        · exact r hky
        rw [hky] at ha
        exact s k hk (add_right_cancel ha))
    exact ⟨x + a • y, add_mem hx (nsmul_mem hy a), ha⟩

omit [CharZero F] in
private lemma expand (h : Box S) {α : Type*} (s : Finset α) (x : α → F)
    (hx : ∀ i ∈ s, x i ∈ S) :
    ∃ c : Fin (s.card + 1) → F, (∀ j, c j ∈ S) ∧
      ∀ a : F, ∑ j, a ^ j.val * c j = ∏ i ∈ s, (a - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => h.one_mem, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    obtain ⟨c,hc,e⟩ := ih (fun _ h' => hx _ (Finset.mem_insert_of_mem h'))
    let l : Fin (s.card + 1 + 1) → F := Fin.cons 0 c
    let r : Fin (s.card + 1 + 1) → F := Fin.snoc c 0
    refine ⟨fun j => l j - r j * x i, ?_, fun a => ?_⟩
    · intro j
      refine sub_mem ?_ (h.mul_mem ?_ (hx i (by simp)))
      · cases j using Fin.cases <;> simp [l,hc]
      · cases j using Fin.lastCases <;> simp [r,hc]
    rw [Finset.prod_insert hi]
    simp only [mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun j => a^j.val * r j)]
    simp [l,r,pow_succ',mul_assoc,← Finset.mul_sum,e]
    rw [sub_mul, mul_comm _ (x i)]

private lemma inlay (ht : Tab H R t) (hr : Stays H R) (hs : Box S)
    (hm : Over S R) (hg : Stays H S)
    (sep : ∀ ⦃g⦄, g ∈ H → (∀ ⦃x⦄, x ∈ S → g • x = x) →
      ∀ ⦃x⦄, x ∈ R → g • x = x)
    {K : Span F} (hk : Safe K) (le : S ≤ K) :
    ∃ v : Fin t.card → F, (∀ i, v i ∈ K) ∧ ∀ x ∈ R,
      ∃ c : Fin t.card → F, (∀ i, c i ∈ hush H R) ∧ ∑ i, c i * v i = x := by
  classical
  let u := t.erase 1
  have sub : u ⊆ t := Finset.erase_subset ..
  obtain ⟨b,hb,dist⟩ := primitive (R := S) (t := u) fun g h => by
    by_contra! e
    exact (Finset.mem_erase.mp h).1 (ht.sep (sub h) ht.one fun x hx =>
      (sep (ht.mem (sub h)) e hx).trans (one_smul _ _).symm)
  obtain ⟨a,ha,r⟩ := expand hs u (fun g => g • b)
    (fun _ h => hg (ht.mem (sub h)) hb)
  let d := ∑ i, b ^ i.val * a i
  have dn : d ≠ 0 := (r b).trans_ne <| Finset.prod_ne_zero_iff.mpr fun _ h =>
    sub_ne_zero.mpr (dist _ h).symm
  have hd : d ∈ S := sum_mem fun i _ => hs.mul_mem (hs.pow_mem hb _) (ha i)
  have card : t.card = u.card + 1 := (Finset.card_erase_add_one ht.one).symm
  rw [card]
  refine ⟨fun i => a i * d⁻¹, fun i => hk.box.mul_mem (le (ha i)) (hk.inv (le hd)), ?_⟩
  intro x hx
  refine ⟨fun i => ∑ g ∈ t, g • (x * b ^ i.val), fun i => ?_, ?_⟩
  · have hxb : x * b ^ i.val ∈ R := by
      rw [mul_comm]; exact hm.mul_mem (hs.pow_mem hb _) hx
    exact mem_hush.mpr ⟨sum_mem fun _ h => hr (ht.mem h) hxb, ht.trace hxb⟩
  · simp only [Finset.sum_mul, smul_mul', smul_pow']
    rw [Finset.sum_comm]
    have eq (g : G) :
        ∑ i, g • x * (g • b) ^ i.val * (a i * d⁻¹) =
          g • x * (∑ i, (g • b) ^ i.val * a i) * d⁻¹ := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    simp_rw [eq]
    rw [Finset.sum_eq_single_of_mem 1 ht.one]
    · rw [one_smul, one_smul]
      exact mul_inv_cancel_right₀ dn x
    · intro g h hn
      rw [r, Finset.prod_eq_zero (show g ∈ u from Finset.mem_erase.mpr ⟨hn,h⟩) (sub_self _),
        mul_zero, zero_mul]

/-- Integral spanning family indexed by a table of automorphisms.
R needs to be stable, but not integrally closed or Noetherian. The
vectors need not themselves belong to R. -/
lemma Tab.spanning (ht : Tab H R t) (hr : Stays H R) (hb : Box R) :
    ∃ v : Fin t.card → F, ∀ x ∈ R,
      ∃ c : Fin t.card → F, (∀ i, c i ∈ hush H R) ∧ ∑ i, c i * v i = x := by
  have safe : Safe (⊤ : Span F) := ⟨⟨le_top,le_top⟩,fun _ _ => Span.mem_top _⟩
  obtain ⟨v,_,hv⟩ := inlay ht hr hb hb.over hr (fun _ _ h => h) safe le_top
  exact ⟨v,hv⟩

/-- Galois descent into the same field. -/
lemma Rolls.descent (h : Rolls H R) (hr : Stays H R) (hs : Box S) (hm : Over S R)
    (hg : Stays H S)
    (sep : ∀ ⦃g⦄, g ∈ H → (∀ ⦃x⦄, x ∈ S → g • x = x) →
      ∀ ⦃x⦄, x ∈ R → g • x = x)
    {K : Span F} (hk : Safe K) (le : S ≤ K) :
    R ≤ K * hush H R := by
  obtain ⟨_,ht⟩ := h.tab
  obtain ⟨v,hv,span⟩ := inlay ht hr hs hm hg sep hk le
  rw [mul_comm]
  intro x hx
  obtain ⟨_,hc,rfl⟩ := span x hx
  exact sum_mem fun i _ => Span.mul_mem (hc i) (hv i)

lemma Rolls.small (h : Rolls H R) (hr : Stays H R) (hb : Box R) :
    ∃ s : Finset F, R ≤ hush H R * hull s := by
  classical
  obtain ⟨_,ht⟩ := h.tab
  obtain ⟨v,hv⟩ := ht.spanning hr hb
  refine ⟨Finset.univ.image v, fun x hx => ?_⟩
  obtain ⟨_,hc,rfl⟩ := hv x hx
  exact sum_mem fun i _ => Span.mul_mem (hc i) (mem_hull (Finset.mem_image_of_mem v (Finset.mem_univ i)))

private lemma short {n d : ℕ} (hd : d < n) {A : Type*} [CommRing A] [Nontrivial A]
    (a : Fin n → Fin d → A) :
    ∃ c : Fin n → A, (∃ i, c i ≠ 0) ∧ ∀ j, ∑ i, c i * a i j = 0 := by
  let p : (Fin n → A) →ₗ[A] Fin d → A :=
    { toFun := fun x j => ∑ i, x i * a i j
      map_add' := fun x y => by ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by ext; simp [mul_assoc, Finset.mul_sum] }
  have : ¬ Function.Injective p :=
    fun h => hd.not_ge (StrongRankCondition.le_of_fin_injective p h)
  obtain ⟨x,y,e,hn⟩ := Function.not_injective_iff.mp this
  refine ⟨x - y, ?_, fun j => congrFun (show p (x-y) = 0 by rw [map_sub,e,sub_self]) j⟩
  by_contra! h
  exact hn (sub_eq_zero.mp (funext h))

lemma Tab.dependent (ht : Tab H R t) (hr : Stays H R) (hb : Box R)
    {n : ℕ} (hn : t.card < n) (f : Fin n → F) (hf : ∀ i, f i ∈ R) :
    ∃ c : Fin n → F, (∀ i, c i ∈ hush H R) ∧ (∃ i, c i ≠ 0) ∧ ∑ i, c i * f i = 0 := by
  obtain ⟨v,hv⟩ := ht.spanning hr hb
  choose a ha e using fun i => hv _ (hf i)
  let A : Subring F :=
    { carrier := hush H R
      zero_mem' := zero_mem _
      one_mem' := (box_hush H hb).one_mem
      add_mem' := add_mem
      neg_mem' := neg_mem
      mul_mem' := (box_hush H hb).mul_mem }
  obtain ⟨c, ⟨i,hn'⟩, hc⟩ := short hn fun i j => (⟨a i j, ha i j⟩ : A)
  refine ⟨fun i => (c i : F), fun i => (c i).property,
    ⟨i, fun E => hn' (Subtype.ext E)⟩, ?_⟩
  have z (j) : ∑ i, (c i : F) * a i j = 0 := by
    have u := congrArg A.subtype (hc j)
    rw [map_sum,map_zero] at u
    exact u
  simp_rw [← e, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul,z]

end OAI.NumberTheory.RankCircuits.XL.Fiber
