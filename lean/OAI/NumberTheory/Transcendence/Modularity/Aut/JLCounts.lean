module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLTower
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.Index

/-!
# Counting fixed points at level

Change-of-level rules for fixed point counts of Hecke
correspondences on a tower.
-/

@[expose] public section
noncomputable section

open Function
open scoped Pointwise

namespace OAI.NumberTheory.Transcendence.Modularity.JL

variable {G : Type} [Group G] {X : Type} [MulAction G X]
  {J J' K L : Subgroup G} {g : G}

/-- Preimage bound for a map of levels, xJ ↦ xgK. -/
def MapsLevel (J : Subgroup G) (g : G) (K : Subgroup G) : Prop :=
  ∀ j ∈ J, g⁻¹ * j * g ∈ K

/-- Both legs defined. -/
def Corr (J : Subgroup G) (g : G) (K : Subgroup G) : Prop :=
  J ≤ K ∧ MapsLevel J g K

lemma Corr.shrink (h : Corr J g K) (e : J' ≤ J) : Corr J' g K :=
  ⟨e.trans h.1, fun _ hj => h.2 _ (e hj)⟩

lemma Neat.shrink (h : Neat X K) (e : J ≤ K) : Neat X J :=
  fun x j hj => h x j (e hj)

lemma Neat.inj (h : Neat X K) (x : X) {a b : G}
    (ha : a ∈ K) (hb : b ∈ K) (e : a • x = b • x) : a = b :=
  inv_mul_eq_one.mp (h x _ (K.mul_mem (K.inv_mem ha) hb)
    (by rw [mul_smul, ← e, inv_smul_smul]))

lemma Neat.slot (h : Neat X K) (e : J ≤ K) (x : X) {a b : G}
    (ha : a ∈ K) (hb : b ∈ K) :
    Orb.mk J (a⁻¹ • x) = Orb.mk J (b⁻¹ • x) ↔ a⁻¹ * b ∈ J := by
  rw [eq_comm, Orb.mk_eq_mk]
  simp only [← mul_smul]
  constructor
  · rintro ⟨z, hz, eq⟩
    have := h.inj x (K.mul_mem (e hz) (K.inv_mem hb)) (K.inv_mem ha) eq
    rwa [← this, inv_mul_cancel_right]
  · intro hm
    exact ⟨_, hm, by rw [mul_inv_cancel_right]⟩

namespace Orb

def shift (h : MapsLevel J g K) : Orb X J → Orb X K :=
  Quotient.lift (fun x => mk K (g⁻¹ • x)) fun _ _ e => by
    obtain ⟨j, hj, rfl⟩ := mk_eq_mk.mp (Quotient.sound e)
    exact mk_eq_mk.mpr ⟨_, h j hj, by simp [mul_smul]⟩

@[simp] lemma shift_mk (h : MapsLevel J g K) (x : X) :
    shift h (mk J x) = mk K (g⁻¹ • x) := rfl

/-- Slot enumeration (fibers of change of level). -/
def slots (h : Neat X K) (e : J ≤ K) (x : X) :
    (K ⧸ J.subgroupOf K) ≃ {a : Orb X J // drop e a = mk K x} :=
  Equiv.ofBijective (Quotient.lift
    (fun k : K => ⟨mk J ((k:G)⁻¹ • x), mk_smul (K.inv_mem k.property) x⟩)
    (fun a b eq => Subtype.ext <| (h.slot e x a.property b.property).mpr
      (show a⁻¹ * b ∈ J.subgroupOf K from QuotientGroup.eq.mp (Quotient.sound eq)))) (by
        constructor
        · intro a b
          induction a using Quotient.inductionOn; induction b using Quotient.inductionOn
          rename_i k l
          intro he
          exact QuotientGroup.eq.mpr ((h.slot e x k.property l.property).mp
            (congrArg Subtype.val he))
        · rintro ⟨a, ha⟩
          obtain ⟨y, rfl⟩ := mk_surjective a
          rw [drop_mk, mk_eq_mk] at ha
          obtain ⟨k, hk, hky⟩ := ha
          refine ⟨↑(⟨k, hk⟩:K), Subtype.ext ?_⟩
          change mk J (k⁻¹ • x) = mk J y
          rw [← hky, inv_smul_smul])

lemma slots_mk (h : Neat X K) (e : J ≤ K) (x : X) (k : K) :
    (slots h e x ↑k).1 = mk J ((k:G)⁻¹ • x) := rfl

end Orb

private lemma byFiber {A C F : Type} (f : A → C) (p : A → Prop) (r : C → Prop)
    (h : ∀ x, p x ↔ r (f x))
    (e : ∀ c, Nonempty ({x : A // f x = c} ≃ F)) :
    Nonempty ({x // p x} ≃ {c // r c} × F) := by
  let g (x : {x // p x}) : {c // r c} := ⟨_, (h _).mp x.2⟩
  refine ⟨(Equiv.sigmaFiberEquiv g).symm.trans (Equiv.trans ?_ (Equiv.sigmaEquivProd _ _))⟩
  refine Equiv.sigmaCongrRight fun c => ?_
  refine Equiv.trans ?_ (e c.val).some
  exact {
    toFun x := ⟨x.1.1, congrArg Subtype.val x.2⟩
    invFun x := ⟨⟨x.1, (h _).mpr (x.2.symm ▸ c.2)⟩, Subtype.ext x.2⟩
    left_inv _ := rfl
    right_inv _ := rfl }

def Fixed (a : Orb X J) (g : G) (K : Subgroup G) : Prop :=
  ∃ x, Orb.mk J x = a ∧ Orb.mk K (g⁻¹ • x) = Orb.mk K x

lemma fixed_iff (h : Corr J g K) (a : Orb X J) :
    Fixed a g K ↔ Orb.shift h.2 a = Orb.drop h.1 a := by
  constructor
  · rintro ⟨x, rfl, hx⟩; exact hx
  · obtain ⟨x, rfl⟩ := Orb.mk_surjective a
    exact fun he => ⟨x, rfl, he⟩

lemma fixed_mk (h : Corr J g K) (x : X) :
    Fixed (Orb.mk J x) g K ↔ Orb.mk K (g⁻¹ • x) = Orb.mk K x :=
  fixed_iff h _

/-- Shrinking the source multiplies fixed set by relative index. -/
lemma fix_drop (h : Corr J g K) (e : J' ≤ J) (hn : Neat X J) :
    Nonempty (Fix X J' g K ≃ Fix X J g K × (J ⧸ J'.subgroupOf J)) := by
  apply byFiber (Orb.drop e) (fun a => Fixed a g K) (fun a => Fixed a g K)
  · rintro a
    obtain ⟨x, rfl⟩ := Orb.mk_surjective a
    rw [fixed_mk (h.shrink e), Orb.drop_mk, fixed_mk h]
  · rintro a
    obtain ⟨x, rfl⟩ := Orb.mk_surjective a
    exact ⟨(Orb.slots hn e x).symm⟩

private lemma disjoint_union {A I : Type} (p : A → Prop) (r : I → A → Prop)
    (h : ∀ x, (p x ↔ ∃ i, r i x) ∧ ∀ i j, r i x → r j x → i = j) :
    Nonempty ({x // p x} ≃ Σ i, {x // r i x}) := by
  refine ⟨(Equiv.ofBijective (fun z => ⟨z.2.1, (h _).1.mpr ⟨_, z.2.2⟩⟩) ?_).symm⟩
  constructor
  · rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ e
    obtain rfl : x = y := congrArg Subtype.val e
    obtain rfl := (h _).2 _ _ hx hy; rfl
  · rintro ⟨x, hx⟩
    obtain ⟨i, hi⟩ := (h _).1.mp hx
    exact ⟨⟨i, x, hi⟩, rfl⟩

/-- Decomposing the coset partitions fixed points. -/
lemma fix_partition (hn : Neat X K) (e : L ≤ K)
    (s : (K ⧸ L.subgroupOf K) → K) (reps : ∀ i, ↑(s i) = i)
    (h : Corr J g K) (hs : ∀ i, Corr J (g * s i) L) :
    Nonempty (Fix X J g K ≃ Σ i, Fix X J (g * s i) L) := by
  apply disjoint_union (fun a => Fixed a g K) (fun i a => Fixed a (g * s i) L)
  intro a
  obtain ⟨x, rfl⟩ := Orb.mk_surjective a
  have larger (i) (hi : Fixed (Orb.mk J x) (g * s i) L) : Fixed (Orb.mk J x) g K := by
    rw [fixed_mk (hs i), mul_inv_rev, mul_smul] at hi
    rw [fixed_mk h, ← Orb.mk_smul (K.inv_mem (s i).property) (g⁻¹ • x)]
    exact congrArg (Orb.drop e) hi
  by_cases hf : Fixed (Orb.mk J x) g K
  · obtain ⟨k, hk, hx⟩ := Orb.mk_eq_mk.mp ((fixed_mk h x).mp hf).symm
    let k' : K := ⟨k, hk⟩
    have test (i) : Fixed (Orb.mk J x) (g * s i) L ↔ i = ↑k' := by
      rw [fixed_mk (hs i), mul_inv_rev, mul_smul, ← hx, ← mul_smul]

      have hm := K.mul_mem (K.inv_mem (s i).property) hk
      conv_rhs => rw [← reps i, QuotientGroup.eq]
      change _ ↔ (s i:G)⁻¹ * k ∈ L
      refine ⟨fun he => ?_, fun he => Orb.mk_smul he x⟩
      obtain ⟨l, hl, hx⟩ := Orb.mk_eq_mk.mp he.symm
      rwa [← hn.inj x (e hl) hm hx]
    simp [hf, test]
  · simp [hf, fun i => mt (larger i) hf]

section

variable [TopologicalSpace G] [IsTopologicalGroup G]

lemma finite_rcosets (K : Subgroup G) (hK : K.IsCO) (hJ : J.IsCO) :
    Finite (K ⧸ J.subgroupOf K) := by
  have := hK.compactSpace
  have := QuotientGroup.discreteTopology (N := J.subgroupOf K)
    (hJ.isOpen.preimage continuous_subtype_val)
  exact finite_of_compact_of_discrete

lemma ridx_ne (hJ : J.IsCO) (hK : K.IsCO) : (J.relIndex K : ℂ) ≠ 0 := by
  have := finite_rcosets K hK hJ
  change (Nat.card (K ⧸ J.subgroupOf K) : ℂ) ≠ 0
  exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'

def srcLevel (K : Subgroup G) (g : G) :=
  K ⊓ K.comap (MulAut.conj g⁻¹).toMonoidHom

omit [TopologicalSpace G] [IsTopologicalGroup G] in
lemma le_srcLevel : J ≤ srcLevel K g ↔ Corr J g K := by
  simp only [srcLevel, le_inf_iff, Corr]
  simp [MapsLevel, SetLike.le_def]

lemma src_co (h : K.IsCO) (g : G) : (srcLevel K g).IsCO :=
  h.of_le (h.isOpen.inter <| h.isOpen.preimage
    (by change Continuous (fun k => g⁻¹ * k * _); fun_prop)) inf_le_left

variable (X) in
/-- Fixed point count normalized by degree.
Formulas using additivity will include a finiteness hypothesis. -/
def count (g : G) (K : Subgroup G) : ℂ :=
  (Nat.card (Fix X (srcLevel K g) g K) : ℂ) /
    (srcLevel K g).relIndex K

lemma count_eq (hK : K.IsCO) (hJ : J.IsCO) (hn : Neat X K) (hc : Corr J g K) :
    count X g K = (Nat.card (Fix X J g K) : ℂ) / J.relIndex K := by
  have hj := le_srcLevel.mpr hc
  have hs := le_srcLevel.mp (le_refl (srcLevel K g))
  obtain ⟨eq⟩ := fix_drop hs hj (hn.shrink hs.1)
  unfold count
  rw [Nat.card_congr eq, Nat.card_prod]
  rw [← Subgroup.relIndex_mul_relIndex _ _ _ hj hs.1, mul_comm (J.relIndex _), Nat.cast_mul, Nat.cast_mul]
  exact (mul_div_mul_right _ _ (ridx_ne hJ (src_co hK g))).symm

lemma count_fin {J' : Subgroup G} (hK : K.IsCO) (hJ' : J'.IsCO) (hn : Neat X K)
    (hc : Corr J g K) (hc' : Corr J' g K) (fin : Finite (Fix X J g K)) :
    Finite (Fix X J' g K) := by
  have hs := le_srcLevel.mp (le_refl (srcLevel K g))
  obtain ⟨e⟩ := fix_drop hs (le_srcLevel.mpr hc) (hn.shrink hs.1)
  have := Finite.of_equiv _ e
  have := Finite.of_surjective _ (Prod.fst_surjective (β := (srcLevel K g) ⧸ J.subgroupOf _)
    (α := Fix X (srcLevel K g) g K))
  obtain ⟨e'⟩ := fix_drop hs (le_srcLevel.mpr hc') (hn.shrink hs.1)
  have := finite_rcosets _ (src_co hK g) hJ'
  exact Finite.of_equiv _ e'.symm

lemma count_partition {T : Subgroup G} [Fintype (K ⧸ L.subgroupOf K)]
    (hK : K.IsCO) (hL : L.IsCO) (hn : Neat X K)
    (h : Corr T g K) (fin : Finite (Fix X T g K))
    (e : L ≤ K) (s : (K ⧸ L.subgroupOf K) → K) (reps : ∀ i, ↑(s i) = i) :
    count X g K = (∑ i, count X (g * s i) L) / L.relIndex K := by
  let J := srcLevel K g ⊓ ⨅ i, srcLevel L (g * s i)
  have hc : Corr J g K := le_srcLevel.mp inf_le_left
  have hc' (i) : Corr J (g * s i) L :=
    le_srcLevel.mp (inf_le_right.trans (iInf_le _ i))
  have hJ : J.IsCO := (src_co hK g).of_le
    (by rw [show J = _ from rfl, Subgroup.coe_inf, Subgroup.coe_iInf]
        exact (src_co hK g).isOpen.inter (isOpen_iInter_of_finite fun _ => (src_co hL _).isOpen)) inf_le_left
  obtain ⟨u⟩ := fix_partition hn e s reps hc hc'
  have := count_fin hK hJ hn h hc fin
  have := Finite.of_equiv _ u
  have fi (i) : Finite (Fix X J (g * s i) L) :=
    Finite.of_injective (Sigma.mk (β := fun i => Fix X J (g * s i) L) i) fun _ _ eq => eq_of_heq (Sigma.mk.inj eq).2
  rw [count_eq hK hJ hn hc, Nat.card_congr u, Nat.card_sigma]
  simp_rw [fun i => count_eq hL hJ (hn.shrink e) (hc' i)]

  rw [Nat.cast_sum, ← Subgroup.relIndex_mul_relIndex _ _ _ (hc' ↑(1 : K)).1 e, Nat.cast_mul, ←div_div]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]

end

/-! ### Conjugation indices

Needed for projection degrees in Lefschetz counts.
-/

def levelAt (K : Subgroup G) (g : G) :=
  K.comap (MulAut.conj g⁻¹).toMonoidHom

lemma mem_levelAt {x : G} : x ∈ levelAt K g ↔ g⁻¹ * x * g ∈ K := by
  simp [levelAt]

lemma le_levelAt : J ≤ levelAt K g ↔ MapsLevel J g K := by
  simp [SetLike.le_def, mem_levelAt, MapsLevel]

lemma levelAt_one : levelAt K 1 = K := by ext; simp [mem_levelAt]

lemma levelAt_mul (a b : G) :
    levelAt K (a * b) = levelAt (levelAt K b) a := by
  ext; simp [mem_levelAt, mul_assoc]

lemma Neat.levelAt (hn : Neat X K) (a : G) : Neat X (levelAt K a) := by
  intro x b hb h
  have e := hn (a⁻¹ • x) _ (mem_levelAt.mp hb) (by simp [mul_smul, h])
  simpa [mul_assoc, inv_mul_eq_one, eq_comm] using e

/-- Fibers for shifted level map coincide with those dropping to conjugate. -/
def Orb.shiftFiber (h : MapsLevel J g K) (x : X) :
    {a : Orb X J // shift h a = mk K x} ≃
    {a : Orb X J // drop (le_levelAt.mpr h) a = mk (levelAt K g) (g • x)} :=
  Equiv.subtypeEquivRight (fun a => by
    obtain ⟨y, rfl⟩ := mk_surjective a
    rw [shift_mk, drop_mk, mk_eq_mk, mk_eq_mk]
    constructor
    · rintro ⟨k, hk, hx⟩
      exact ⟨g * k * g⁻¹, mem_levelAt.mpr (by simpa [mul_assoc]), by rw [mul_smul, mul_smul, hx]⟩
    · rintro ⟨k, hk, hx⟩
      exact ⟨_, mem_levelAt.mp hk, by simp [mul_smul, hx]⟩)

lemma Orb.card_shift (h : MapsLevel J g K) (hn : Neat X K) (x : Orb X K) :
    Nat.card {a : Orb X J // shift h a = x} = J.relIndex (levelAt K g) := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  exact Nat.card_congr ((shiftFiber h x).trans
    (slots (hn.levelAt _) (le_levelAt.mpr h) _).symm)

lemma levelAt_ref (a : G) :
    (levelAt J a).relIndex (levelAt K a) = J.relIndex K := by
  rw [levelAt, Subgroup.relIndex_comap, levelAt,
    Subgroup.map_comap_eq_self_of_surjective (MulAut.conj _).surjective]

variable [TopologicalSpace G] [IsTopologicalGroup G]

lemma levelAt_co (hK : K.IsCO) (a : G) : (levelAt K a).IsCO := by
  let e : G ≃ₜ G := (Homeomorph.mulLeft a⁻¹).trans (Homeomorph.mulRight a)
  have eq : (levelAt K a : Set G) = e ⁻¹' (K : Set G) :=
    Set.ext fun _ => mem_levelAt
  constructor
  · rw [eq]; exact e.isCompact_preimage.mpr hK.isCompact
  · rw [eq]; exact hK.isOpen.preimage e.continuous

/-- Ratio of conjugation indices. -/
def indexRatio (A B : Subgroup G) : ℂ :=
  ((A ⊓ B).relIndex A : ℂ) / (A ⊓ B).relIndex B

lemma indexRatio_eq {A B : Subgroup G} (ha : A.IsCO) (hb : B.IsCO)
    (hJ : J.IsCO) (ja : J ≤ A) (jb : J ≤ B) :
    indexRatio A B = (J.relIndex A : ℂ) / J.relIndex B := by
  unfold indexRatio
  rw [← Subgroup.relIndex_mul_relIndex _ _ _ (le_inf ja jb) inf_le_left,
    ← Subgroup.relIndex_mul_relIndex _ _ _ (le_inf ja jb) inf_le_right,
    Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (ridx_ne hJ (ha.inf hb))]

lemma indexRatio_trans {A B C : Subgroup G}
    (ha : A.IsCO) (hb : B.IsCO) (hc : C.IsCO) :
    indexRatio A B * indexRatio B C = indexRatio A C := by
  let J := A ⊓ B ⊓ C
  have ja : J ≤ A := inf_le_left.trans inf_le_left
  have jb : J ≤ B := inf_le_left.trans inf_le_right
  have jc : J ≤ C := inf_le_right
  have hJ : J.IsCO := (ha.inf hb).inf hc
  rw [indexRatio_eq ha hb hJ ja jb, indexRatio_eq hb hc hJ jb jc,
    indexRatio_eq ha hc hJ ja jc,
    div_mul_div_cancel₀ (ridx_ne hJ hb)]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
lemma indexRatio_level (A B : Subgroup G) (a : G) :
    indexRatio (levelAt A a) (levelAt B a) = indexRatio A B := by
  unfold indexRatio
  rw [show levelAt A a ⊓ levelAt B a = levelAt (A ⊓ B) a from rfl,
    levelAt_ref, levelAt_ref]

lemma indexRatio_self (hK : K.IsCO) : indexRatio K K = 1 :=
  div_self (ridx_ne (hK.inf hK) hK)

def levelModulus (hK : K.IsCO) : G →* ℂ where
  toFun g := indexRatio (levelAt K g) K
  map_one' := by rw [levelAt_one]; exact indexRatio_self hK
  map_mul' a b := by
    rw [← indexRatio_trans (levelAt_co hK _) (levelAt_co hK a) hK,
      levelAt_mul, indexRatio_level, mul_comm]

lemma shift_index_eq (hJ : J.IsCO) (hK : K.IsCO) {g g' : G}
    (h : Corr J g K) (h' : Corr J g' K) (e : ∀ χ : G →* ℂ, χ g = χ g') :
    J.relIndex (levelAt K g) = J.relIndex (levelAt K g') := by
  have r : indexRatio (levelAt K g) K = indexRatio (levelAt K g') K := e (levelModulus hK)
  rw [indexRatio_eq (levelAt_co hK _) hK hJ (le_levelAt.mpr h.2) h.1,
      indexRatio_eq (levelAt_co hK _) hK hJ (le_levelAt.mpr h'.2) h'.1] at r
  exact Nat.cast_injective (div_left_inj' (ridx_ne hJ hK) |>.mp r)

end OAI.NumberTheory.Transcendence.Modularity.JL
