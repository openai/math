module

public import Mathlib.Algebra.Order.Monoid.Prod
public import OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.Basic

/-!
# Combining monomial orders; compatibility with renaming and elimination
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Groebner

open MvPolynomial
open scoped MonomialOrder

universe u
variable {σ τ : Type u} {K : Type*} [Field K]

/-- Any additive map between exponent monoids is monotone into any monomial
order on the target; we use a few variants with injective, nonnegative image. -/
def keyOrder {B : Type u} [AddCommMonoid B] [LinearOrder B]
    [IsOrderedAddMonoid B] [WellFoundedLT B]
    (f : (σ →₀ ℕ) →+ B) (hf : Function.Injective f) (h0 : ∀ d, 0 ≤ f d) :
    MonOrd σ where
  syn := AddMonoidHom.mrange f
  addCommMonoidSyn := inferInstance
  linearOrderSyn := inferInstance
  isOrderedAddMonoid_syn :=
    ⟨fun a b h c => add_le_add_left (show a.val ≤ b.val from h) c.val,
      fun a b h c => add_le_add_right (show a.val ≤ b.val from h) c.val⟩
  toSyn := AddEquiv.ofBijective f.mrangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h), by rintro ⟨_, c, rfl⟩; exact ⟨c, rfl⟩⟩
  toSyn_monotone := by
    intro a b h
    obtain ⟨c, rfl⟩ := exists_add_of_le h
    change f a ≤ f (a + c)
    rw [map_add]; exact le_add_of_nonneg_right (h0 c)

/-- Restriction of an order along an embedding of variable indices. -/
def restrict (m : MonOrd σ) (e : τ ↪ σ) : MonOrd τ :=
  keyOrder (m.toSyn.toAddMonoidHom.comp (Finsupp.mapDomain.addMonoidHom e))
    (m.toSyn.injective.comp (Finsupp.mapDomain_injective e.injective))
    (fun _ => m.zero_le _)

def Compatible (m : MonOrd τ) (n : MonOrd σ) (i : τ ↪ σ) : Prop :=
  ∀ d e, d ≼[m] e ↔ d.mapDomain i ≼[n] e.mapDomain i

theorem compatible_restrict (n : MonOrd σ) (i : τ ↪ σ) :
    Compatible (restrict n i) n i := fun _ _ => Iff.rfl

section Block

/-- First block of an exponent vector. -/
def firstBlock : (σ ⊕ τ →₀ ℕ) →+ (σ →₀ ℕ) :=
  (AddMonoidHom.fst ..).comp Finsupp.sumFinsuppAddEquivProdFinsupp.toAddMonoidHom

/-- Second block of an exponent vector. -/
def secondBlock : (σ ⊕ τ →₀ ℕ) →+ (τ →₀ ℕ) :=
  (AddMonoidHom.snd ..).comp Finsupp.sumFinsuppAddEquivProdFinsupp.toAddMonoidHom

theorem block_ext {d e : σ ⊕ τ →₀ ℕ} (h : firstBlock d = firstBlock e)
    (h' : secondBlock d = secondBlock e) : d = e :=
  Finsupp.sumFinsuppAddEquivProdFinsupp.injective (Prod.ext h h')

@[simp]
theorem firstBlock_apply (d : σ ⊕ τ →₀ ℕ) (i) :
    firstBlock d i = d (.inl i) := rfl
@[simp]
theorem secondBlock_apply (d : σ ⊕ τ →₀ ℕ) (i) :
    secondBlock d i = d (.inr i) := rfl

@[simp]
theorem firstBlock_sumElim (d : σ →₀ ℕ) (e : τ →₀ ℕ) :
    firstBlock (d.sumElim e) = d := by ext; rfl
@[simp]
theorem secondBlock_sumElim (d : σ →₀ ℕ) (e : τ →₀ ℕ) :
    secondBlock (d.sumElim e) = e := by ext; rfl

theorem mapDomain_inl (d : σ →₀ ℕ) :
    d.mapDomain (Sum.inl : σ → σ ⊕ τ) = d.sumElim 0 := by
  rw [← Finsupp.embDomain_inl, Finsupp.embDomain_eq_mapDomain]
  rfl

theorem mapDomain_inr (d : τ →₀ ℕ) :
    d.mapDomain (Sum.inr : τ → σ ⊕ τ) = Finsupp.sumElim 0 d := by
  rw [← Finsupp.embDomain_inr, Finsupp.embDomain_eq_mapDomain]
  rfl

/-- Compare first block, then second block. -/
def block (m : MonOrd σ) (n : MonOrd τ) : MonOrd (σ ⊕ τ) :=
  keyOrder (B := Lex (m.syn × n.syn))
    { toFun := fun d => toLex (m.toSyn (firstBlock d), n.toSyn (secondBlock d))
      map_zero' := by simp
      map_add' := by intros; simp; rfl }
    (by
      intro d e h
      have he := toLex.injective h
      exact block_ext (m.toSyn.injective (congrArg Prod.fst he))
        (n.toSyn.injective (congrArg Prod.snd he)))
    (fun d => Prod.Lex.toLex_mono (a := (0, 0)) ⟨m.zero_le _, n.zero_le _⟩)

variable {m : MonOrd σ} {n : MonOrd τ} {a b : σ ⊕ τ →₀ ℕ}

theorem block_le_iff :
    a ≼[block m n] b ↔ firstBlock a ≺[m] firstBlock b ∨
      firstBlock a = firstBlock b ∧ secondBlock a ≼[n] secondBlock b := by
  rw [← m.toSyn.injective.eq_iff]
  exact Prod.Lex.toLex_le_toLex

theorem firstBlock_le (h : a ≼[block m n] b) :
    firstBlock a ≼[m] firstBlock b := by
  rcases block_le_iff.mp h with h | h
  · exact le_of_lt h
  · rw [h.1]

theorem block_le_of_eq_iff (he : firstBlock a = firstBlock b) :
    a ≼[block m n] b ↔ secondBlock a ≼[n] secondBlock b := by
  simp [block_le_iff, he]

theorem coe_inl : ⇑(Function.Embedding.inl : σ ↪ σ ⊕ τ) = Sum.inl := rfl
theorem coe_inr : ⇑(Function.Embedding.inr : τ ↪ σ ⊕ τ) = Sum.inr := rfl

theorem compatible_inl (m : MonOrd σ) (n : MonOrd τ) :
    Compatible m (block m n) .inl := by
  intro d e
  rw [block_le_iff, le_iff_lt_or_eq]
  simp [mapDomain_inl]

theorem compatible_inr (m : MonOrd σ) (n : MonOrd τ) :
    Compatible n (block m n) .inr := by
  intro d e
  simp [block_le_iff, mapDomain_inr]
end Block

def elim (i : τ ↪ σ) (n : MonOrd σ) : Prop :=
  ∀ ⦃d : τ →₀ ℕ⦄ ⦃e : σ →₀ ℕ⦄, e ≼[n] d.mapDomain i →
    e ∈ Set.range (Finsupp.mapDomain i)

theorem elim_inr (m : MonOrd σ) (n : MonOrd τ) :
    elim .inr (block m n) := by
  intro d e h
  replace h := firstBlock_le h
  simp [mapDomain_inr] at h
  refine ⟨secondBlock e, ?_⟩
  simp only [coe_inr, mapDomain_inr]
  apply block_ext
  · rw [firstBlock_sumElim]
    apply m.toSyn.injective
    rw [map_zero]
    exact le_antisymm (m.zero_le _) h
  · simp

section Compat
variable {i : τ ↪ σ} {m : MonOrd τ} {n : MonOrd σ}

theorem Compatible.lt (c : Compatible m n i) (d e) :
    d ≺[m] e ↔ d.mapDomain i ≺[n] e.mapDomain i := by
  rw [← not_le, c, not_le]

theorem mem_support_rename (p : MvPolynomial τ K) (e : σ →₀ ℕ) :
    e ∈ (rename i p).support ↔ ∃ d ∈ p.support, d.mapDomain i = e := by
  classical
  rw [support_rename_of_injective i.injective, Finset.mem_image]

theorem mapDomain_le {d e : τ →₀ ℕ} :
    d.mapDomain i ≤ e.mapDomain i ↔ d ≤ e := by
  constructor
  · intro h a
    simpa only [Finsupp.mapDomain_apply_of_injective i.injective] using h (i a)
  · intro h
    obtain ⟨_, rfl⟩ := exists_add_of_le h
    rw [Finsupp.mapDomain_add]
    exact le_self_add

theorem Compatible.degree (c : Compatible m n i) (p : MvPolynomial τ K) :
    n.degree (rename i p) = (m.degree p).mapDomain i := by
  by_cases hp : p = 0
  · simp [hp]
  apply n.toSyn.injective
  apply le_antisymm
  · apply deg_le_of_valid
    intro e he
    obtain ⟨d, hd, rfl⟩ := (mem_support_rename ..).mp he
    exact (c ..).mp (m.le_degree hd)
  · exact n.le_degree ((mem_support_rename ..).mpr ⟨_, m.degree_mem_support hp, rfl⟩)

theorem Compatible.leadingCoeff (c : Compatible m n i) (p : MvPolynomial τ K) :
    n.leadingCoeff (rename i p) = m.leadingCoeff p := by
  rw [MonomialOrder.leadingCoeff, c.degree, coeff_rename_mapDomain _ i.injective]
  rfl

theorem rename_kill_of_support {p : MvPolynomial σ K}
    (hp : ∀ e ∈ p.support, e ∈ Set.range (Finsupp.mapDomain i)) :
    rename i (killCompl i.injective p) = p := by
  ext e
  by_cases he : e ∈ Set.range (Finsupp.mapDomain i)
  · obtain ⟨d, rfl⟩ := he
    rw [coeff_rename_mapDomain _ i.injective, coeff_killCompl]
  · have h1 : e ∉ p.support := fun h => he (hp e h)
    have h2 : e ∉ (rename i (killCompl i.injective p)).support := by
      rw [mem_support_rename]
      rintro ⟨d, -, hd⟩
      exact he ⟨d, hd⟩
    rw [mem_support_iff, not_ne_iff] at h1 h2
    rw [h1, h2]

theorem mem_range_mapDomain {e : σ →₀ ℕ} :
    e ∈ Set.range (Finsupp.mapDomain i) ↔ ∀ s ∉ Set.range i, e s = 0 := by
  constructor
  · rintro ⟨d, rfl⟩ s hs
    exact Finsupp.mapDomain_of_notMem_range d s hs
  intro h
  refine ⟨e.comapDomain i (i.injective.injOn), ?_⟩
  ext s
  by_cases hs : s ∈ Set.range i

  · obtain ⟨t, rfl⟩ := hs
    rw [Finsupp.mapDomain_apply_of_injective i.injective]
    rfl
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hs, h s hs]

theorem range_mapDomain_lower :
    IsLowerSet (Set.range (Finsupp.mapDomain i) : Set (σ →₀ ℕ)) := by
  intro x y le h
  rw [mem_range_mapDomain] at h ⊢
  exact fun s hs => Nat.eq_zero_of_le_zero (le_trans (le s) (h s hs).le)

variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ K)}

theorem Compatible.map_initial (c : Compatible m n i)
    (h : J ≤ I.comap (rename i)) {d} (hd : d ∈ initial m J) :
    d.mapDomain i ∈ initial n I := by
  obtain ⟨p, hp, hp0, rfl⟩ := hd
  rw [← c.degree]
  exact degree_mem_initial (h hp)
    ((map_ne_zero_iff _ (rename_injective _ i.injective)).mpr hp0)

theorem Compatible.std_of_big_std (c : Compatible m n i)
    (h : J ≤ I.comap (rename i)) {d} (hd : d.mapDomain i ∈ standard n I) :
    d ∈ standard m J :=
  fun hn => hd (c.map_initial h hn)

/-- Subproblem whose initial ideal pulls back exactly. For example
an elimination block; or if omitted variables are all nonstandard. -/
structure Contract (n : MonOrd σ) (I : Ideal (MvPolynomial σ K))
    (m : MonOrd τ) (J : Ideal (MvPolynomial τ K))
    (i : τ ↪ σ) : Prop where
  compatible : Compatible m n i
  eq : J = I.comap (rename i)
  initial_iff : ∀ {d}, d.mapDomain i ∈ initial n I ↔ d ∈ initial m J

theorem Contract.std_iff (c : Contract n I m J i) {d} :
    d.mapDomain i ∈ standard n I ↔ d ∈ standard m J :=
  not_congr c.initial_iff

theorem Contract.mem_iff (c : Contract n I m J i) {p} :
    rename i p ∈ I ↔ p ∈ J := by rw [c.eq]; rfl

theorem Contract.corners_iff (c : Contract n I m J i) {d} :
    d.mapDomain i ∈ corners n I ↔ d ∈ corners m J := by
  constructor
  · intro hc
    refine ⟨c.initial_iff.mp hc.1, fun e he hle => ?_⟩
    exact mapDomain_le.mp (hc.2 (c.initial_iff.mpr he) (mapDomain_le.mpr hle))
  · intro hc
    refine ⟨c.initial_iff.mpr hc.1, fun e he hle => ?_⟩
    obtain ⟨e, rfl⟩ := range_mapDomain_lower hle ⟨d, rfl⟩
    exact mapDomain_le.mpr (hc.2 (c.initial_iff.mp he) (mapDomain_le.mp hle))

theorem Contract.nf_rename (c : Contract n I m J i) (p : MvPolynomial τ K) :
    nf n I (rename i p) = rename i (nf m J p) := by
  rw [nf_eq, ← map_sub, c.mem_iff]
  refine ⟨sub_nf_mem .., fun e he => ?_⟩
  obtain ⟨d, hd, rfl⟩ := (mem_support_rename ..).mp he
  exact c.std_iff.mpr (support_nf _ _ _ hd)

theorem Contract.row_map (c : Contract n I m J i) (d) :
    row n I (d.mapDomain i) = rename i (row m J d) := by
  rw [row, row, map_sub, ← c.nf_rename, rename_monomial]

section
variable [Finite σ] [Finite τ]

theorem Contract.mem_rgb_iff (c : Contract n I m J i) {p} :
    rename i p ∈ rgb n I ↔ p ∈ rgb m J := by
  constructor
  · intro hp
    have h := isRGB_rgb n I
    rw [mem_rgb]
    refine ⟨m.degree p, c.corners_iff.mp ?_, rename_injective _ i.injective ?_⟩
    · rw [← c.compatible.degree]
      exact h.corner hp
    · rw [← c.row_map, ← c.compatible.degree]
      exact h.row_degree hp
  · rw [mem_rgb, mem_rgb]
    rintro ⟨d, hd, rfl⟩
    exact ⟨_, c.corners_iff.mpr hd, c.row_map d⟩

theorem Contract.of_degree (c : Contract n I m J i)
    {p} (hp : p ∈ rgb n I) (hd : n.degree p ∈ Set.range (Finsupp.mapDomain i)) :
    ∃ q ∈ rgb m J, rename i q = p := by

  obtain ⟨d, hd⟩ := hd
  have h : rename i (row m J d) = p := by
    rw [← c.row_map, hd]
    exact (isRGB_rgb ..).row_degree hp
  exact ⟨_, c.mem_rgb_iff.mp (h.symm ▸ hp), h⟩
end

theorem Compatible.contract_of_rows (c : Compatible m n i)
    (h : J = I.comap (rename i))
    (hs : ∀ d : τ →₀ ℕ, d.mapDomain i ∈ initial n I →
      ∀ e ∈ (row n I (d.mapDomain i)).support, e ∈ Set.range (Finsupp.mapDomain i)) :
    Contract n I m J i where
  compatible := c
  eq := h
  initial_iff := by
    intro d
    refine ⟨fun hd => ?_, c.map_initial h.le⟩
    let r := row n I (d.mapDomain i)
    let q := killCompl i.injective r
    have heq : rename i q = r := rename_kill_of_support (hs d hd)
    refine ⟨q, ?_, ?_, ?_⟩
    · rw [h, Ideal.mem_comap, heq]
      exact row_mem ..
    · exact fun hz => (row_monic hd).ne_zero (show r = 0 by rw [← heq, hz, map_zero])
    · apply Finsupp.mapDomain_injective i.injective
      rw [← c.degree, heq]
      exact degree_row hd

theorem Compatible.contract_of_elim (c : Compatible m n i)
    (h : J = I.comap (rename i)) (hel : elim i n) :
    Contract n I m J i :=
  c.contract_of_rows h (fun _ hd _ he => hel (by
    simpa only [degree_row hd] using n.le_degree he))

theorem contract_inr (n : MonOrd σ) (m : MonOrd τ) (I : Ideal (MvPolynomial (σ ⊕ τ) K)) :
    Contract (block n m) I m (I.comap (rename Sum.inr)) .inr :=
  (compatible_inr _ _).contract_of_elim rfl (elim_inr _ _)

theorem Compatible.contract_of_single (c : Compatible m n i)
    (h : J = I.comap (rename i))
    (hs : ∀ s ∉ Set.range i, Finsupp.single s 1 ∈ initial n I) :
    Contract n I m J i := by
  apply c.contract_of_rows h
  intro d _ e he
  by_cases heq : e = d.mapDomain i
  · exact ⟨_, heq.symm⟩
  rw [mem_range_mapDomain]
  intro s hns
  by_contra hn
  exact row_tail he heq (initial_upper _ _ (Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr hn)) (hs s hns))

theorem zero_initial_iff : 0 ∈ initial n I ↔ I = ⊤ := by
  constructor
  · rintro ⟨p, hp, hp0, he⟩
    have hc : n.leadingCoeff p ≠ 0 := mt MonomialOrder.leadingCoeff_eq_zero_iff.mp hp0
    rw [n.eq_C_of_degree_eq_zero he] at hp
    exact I.eq_top_of_isUnit_mem hp ((isUnit_iff_ne_zero.mpr hc).map _)
  · rintro rfl
    exact ⟨1, trivial, one_ne_zero, n.degree_one⟩

theorem single_corner_iff (h : I ≠ ⊤) (s : σ) :
    Finsupp.single s 1 ∈ corners n I ↔ Finsupp.single s 1 ∈ initial n I := by
  refine ⟨fun hd => hd.1, fun hd => ⟨hd, fun d he hle => ?_⟩⟩
  rw [Finsupp.single_le_iff, Nat.one_le_iff_ne_zero]
  intro hz
  have heq : d = 0 := by
    ext t
    by_cases hst : s = t
    · exact hst ▸ hz
    exact Nat.eq_zero_of_le_zero (by simpa [hst] using hle t)
  exact h (zero_initial_iff.mp (heq ▸ he))

theorem Contract.mem_rgb_of_single [Finite σ] [Finite τ] (c : Contract n I m J i)
    (h : I ≠ ⊤)
    (hs : ∀ s ∉ Set.range i, Finsupp.single s 1 ∈ initial n I)
    {p : MvPolynomial σ K} :
    p ∈ rgb n I ↔
      (∃ q ∈ rgb m J, rename i q = p) ∨
      ∃ s ∉ Set.range i, row n I (Finsupp.single s 1) = p := by
  constructor
  · intro hp
    by_cases hr : n.degree p ∈ Set.range (Finsupp.mapDomain i)
    · exact .inl (c.of_degree hp hr)
    right
    rw [mem_range_mapDomain] at hr
    push Not at hr
    obtain ⟨s, hns, hd⟩ := hr
    have g := isRGB_rgb n I
    have he := Minimal.eq_of_ge (g.corner hp) (hs s hns)
      (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hd))
    exact ⟨s, hns, by rw [← he]; exact g.row_degree hp⟩
  · rintro (⟨q, hq, rfl⟩ | ⟨s, hns, rfl⟩)
    · exact c.mem_rgb_iff.mpr hq
    · exact mem_rgb.mpr ⟨_, (single_corner_iff h _).mpr (hs s hns), rfl⟩

theorem comap_rel {A : Type*} [CommRing A] [Algebra K A] (x : σ → A) (f : τ → σ) :
    (rel K x).comap (rename f) = rel K (x ∘ f) := by
  ext p
  rw [Ideal.mem_comap, mem_rel, mem_rel, aeval_rename]

end Compat

section

variable (w : (σ →₀ ℕ) →+ ℕ) (m : MonOrd σ)

/-- Order first by an additive nonnegative integer weight, breaking ties by `m`. -/
def weighted : MonOrd σ :=
  keyOrder (B := Lex (ℕ × m.syn))
    { toFun := fun d => toLex (w d, m.toSyn d)
      map_zero' := by simp
      map_add' := by intros; simp; rfl }
    (fun _ _ h => m.toSyn.injective (congrArg (Prod.snd ∘ ofLex) h))
    (fun _ => Prod.Lex.toLex_mono (a := (0, 0)) ⟨Nat.zero_le _, m.zero_le _⟩)

theorem weighted_le_iff (d e) :
    d ≼[weighted w m] e ↔ w d < w e ∨ w d = w e ∧ d ≼[m] e :=
  Prod.Lex.toLex_le_toLex

theorem weight_le {d e} (h : d ≼[weighted w m] e) : w d ≤ w e := by
  rcases (weighted_le_iff ..).mp h with h | h
  · exact le_of_lt h
  · exact le_of_eq h.1
end

theorem weighted_degree_graded (m : MonOrd σ) :
    graded (weighted Finsupp.degree m) :=
  fun _ _ h => weight_le _ _ h

open scoped Classical in
def outside (i : τ ↪ σ) : (σ →₀ ℕ) →+ ℕ :=
  Finsupp.weight (fun s => if s ∈ Set.range i then 0 else 1)

theorem outside_eq_zero_iff {i : τ ↪ σ} {d} :
    outside i d = 0 ↔ d ∈ Set.range (Finsupp.mapDomain i) := by
  classical
  rw [mem_range_mapDomain, outside, Finsupp.weight_apply, Finsupp.sum,
    Finset.sum_eq_zero_iff_of_nonneg (by intros; exact Nat.zero_le _)]
  constructor
  · intro h s hs
    by_contra hn
    have := h s (Finsupp.mem_support_iff.mpr hn)
    simp [hs, hn] at this
  · intro h s hs
    replace hs := Finsupp.mem_support_iff.mp hs
    split
    · simp
    · rename_i hn
      exact (hs (h s hn)).elim

theorem elim_outside (i : τ ↪ σ) (m : MonOrd σ) :
    elim i (weighted (outside i) m) := by
  intro d e h
  rw [← outside_eq_zero_iff, ← Nat.le_zero]
  exact (weight_le _ _ h).trans (outside_eq_zero_iff.mpr ⟨_, rfl⟩).le

end OAI.NumberTheory.Transcendence.PeriodRelations.Groebner
