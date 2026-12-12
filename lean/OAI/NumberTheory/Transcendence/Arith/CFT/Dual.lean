module

public import OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Character duality helpers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter Topology NumberField

section Algebraic

variable {A B : Type*} [CommGroup A] [Finite A] [Group B]

lemma exists_hom_of_surjective {G G' M : Type*} [Group G] [Group G'] [Group M]
    (f : G →* G') (hs : Function.Surjective f) (g : G →* M) (h : f.ker ≤ g.ker) :
    ∃ g' : G' →* M, ∀ x, g' (f x) = g x := by
  let g' := f.liftOfSurjective hs ⟨g,h⟩
  have he : g'.comp f = g := congrArg Subtype.val
    ((f.liftOfSurjective hs).symm_apply_apply ⟨g,h⟩)
  exact ⟨g', DFunLike.congr_fun he⟩

lemma extends_char (f : B →* A) (g : B →* qbar) (h : f.ker ≤ g.ker) :
    ∃ g' : A →* qbar, ∀ x, g' (f x) = g x := by
  obtain ⟨e,he⟩ := exists_hom_of_surjective f.rangeRestrict f.rangeRestrict_surjective
    g.toHomUnits (by
      rw [MonoidHom.ker_rangeRestrict]
      exact fun _ hx => MonoidHom.mem_ker.mpr (Units.ext (h hx)))
  obtain ⟨e',he'⟩ := MonoidHom.domRestrict_surjective qbar f.range e
  refine ⟨(Units.coeHom _).comp e', fun x => ?_⟩
  have : e' (f x) = g.toHomUnits x :=
    (DFunLike.congr_fun he' (f.rangeRestrict x)).trans (he x)
  exact congrArg Units.val this

lemma exists_char_eq (a : A) {z : qbar} (hz : z ^ orderOf a = 1) :
    ∃ χ : A →* qbar, χ a = z := by
  have hz0 : z ≠ 0 := by intro he; rw [he, zero_pow (orderOf_pos a).ne'] at hz; simp at hz
  let u := Units.mk0 z hz0
  have hu : u ^ orderOf a = 1 := Units.ext (by simpa [u] using hz)
  obtain ⟨χ,hχ⟩ := extends_char (zpowersHom _ a) ((Units.coeHom _).comp (zpowersHom _ u)) (by
    intro i hi
    obtain ⟨j,hj⟩ := orderOf_dvd_iff_zpow_eq_one.mpr (show a ^ i.toAdd = 1 from hi)
    have : u ^ i.toAdd = 1 := by rw [hj, zpow_mul, zpow_natCast, hu, one_zpow]
    exact congrArg Units.val this)
  exact ⟨χ, by simpa [u] using hχ (.ofAdd 1)⟩

end Algebraic

namespace Char

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Characters trivial on a subgroup. -/
def ann (U : Subgroup G) : Subgroup (Char G) where
  carrier := {χ | U ≤ χ.ker}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    rintro χ ψ (h : U ≤ χ.ker) (k : U ≤ ψ.ker) g hg
    rw [mem_ker, mul_apply, mem_ker _ |>.mp (h hg), mem_ker _ |>.mp (k hg), mul_one]
  inv_mem' := by
    rintro χ (h : U ≤ χ.ker) g hg
    rw [mem_ker, inv_apply, mem_ker _ |>.mp (h hg), inv_one]

lemma mem_ann {U : Subgroup G} {χ : Char G} : χ ∈ ann U ↔ U ≤ χ.ker := Iff.rfl

variable {U : Subgroup G} [U.Normal]

/-- Characters lifted from a discrete quotient. -/
def dualIncl (h : IsOpen (U : Set G)) (ψ : G ⧸ U →* (↥qbar)ˣ) : ann U :=
  let φ := (Units.coeHom _).comp (ψ.comp (QuotientGroup.mk' U))
  have hle : U ≤ φ.ker := fun g hg => by
    change ((ψ g : (↥qbar)ˣ) : qbar) = 1
    rw [(QuotientGroup.eq_one_iff _).mpr hg, map_one, Units.val_one]
  ⟨⟨φ, Subgroup.isOpen_mono hle h⟩, hle⟩

/-- Character correspondence for a discrete quotient. -/
def dualEquiv (h : IsOpen (U : Set G)) : (G ⧸ U →* (↥qbar)ˣ) ≃* ann U where
  toFun := dualIncl h
  map_mul' _ _ := Subtype.ext (Char.ext fun _ => rfl)
  invFun χ := QuotientGroup.lift U χ.val.toUnits
    (by rw [ker_toUnits]; exact χ.prop)
  left_inv ψ := MonoidHom.ext fun g => by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ g
    exact Units.ext rfl
  right_inv _ := Subtype.ext (Char.ext fun _ => rfl)

variable [IsMulCommutative (G ⧸ U)] [U.FiniteIndex]

open scoped IsMulCommutative
lemma card_ann (h : IsOpen (U : Set G)) : Nat.card (ann U) = U.index := by
  rw [← Nat.card_congr (dualEquiv h).toEquiv]
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (G ⧸ U) qbar

lemma separates (h : IsOpen (U : Set G)) {g : G} (hg : g ∉ U) :
    ∃ χ : Char G, U ≤ χ.ker ∧ χ g ≠ 1 := by
  have hg' : (g : G ⧸ U) ≠ 1 := mt (QuotientGroup.eq_one_iff _).mp hg
  obtain ⟨ψ,hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ qbar hg'
  exact ⟨(dualIncl h ψ).val, (dualIncl h ψ).prop, fun he => hψ (Units.ext he)⟩

end Char

namespace Char

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Characters factoring through a cyclic quotient are powers of
any faithful one. -/
lemma pow_of_ker_le {χ ψ : Char G} (h : χ.ker.FiniteIndex) (hle : χ.ker ≤ ψ.ker) :
    ∃ n : ℕ, χ ^ n = ψ := by
  have hc : IsCyclic (G ⧸ χ.ker) := χ.isCyclic_quotient h
  let A := ann χ.ker
  let a : A := ⟨χ,mem_ann.mpr le_rfl⟩
  have ha : orderOf a = Nat.card A := by
    rw [← orderOf_injective A.subtype A.subtype_injective]
    exact (χ.orderOf_eq h).trans (card_ann χ.isOpen_ker).symm
  have hpos : 0 < Nat.card A := by rw [card_ann χ.isOpen_ker]; exact Nat.pos_of_ne_zero h.index_ne_zero
  have : Finite A := (Nat.card_pos_iff.mp hpos).2
  have hall : Subgroup.zpowers a = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, ha])
  have hb : (⟨ψ,hle⟩ : A) ∈ Subgroup.zpowers a := hall.ge (Subgroup.mem_top _)
  obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr hb
  exact ⟨n, congrArg Subtype.val hn⟩

end Char

namespace Char

variable {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
variable {U : Subgroup A} [U.FiniteIndex]

lemma card_ann' (h : IsOpen (U : Set A)) : Nat.card (ann U) = U.index := by
  have : IsMulCommutative (A ⧸ U) := IsMulCommutative.of_comm mul_comm
  exact card_ann h

lemma separates' (h : IsOpen (U : Set A)) {x : A} (hx : x ∉ U) :
    ∃ χ : Char A, U ≤ χ.ker ∧ χ x ≠ 1 := by
  have : IsMulCommutative (A ⧸ U) := IsMulCommutative.of_comm mul_comm
  exact separates h hx

end Char

namespace Hecke

variable {K : Type*} [Field K] [NumberField K]

/-- Hecke characters trivial on a subgroup. -/
def ann (U : Subgroup (Idele K)) : Subgroup (Hecke K) :=
  (Char.ann U).comap toCharHom

lemma mem_ann {U : Subgroup (Idele K)} {ψ : Hecke K} :
    ψ ∈ ann U ↔ U ≤ ψ.ker := Iff.rfl

variable {U : Subgroup (Idele K)}

def annEquiv (hd : Idele.diag.range ≤ U) : ann U ≃* Char.ann U where
  toFun ψ := ⟨ψ.val.toChar, ψ.prop⟩
  invFun χ := ⟨⟨χ.val, fun x => (Char.mem_ann.mp χ.prop) (hd ⟨x,rfl⟩)⟩, χ.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable [U.FiniteIndex]

lemma card_ann (h : IsOpen (U : Set (Idele K))) (hd : Idele.diag.range ≤ U) :
    Nat.card (ann U) = U.index :=
  (Nat.card_congr (annEquiv hd).toEquiv).trans (Char.card_ann' h)

lemma separates (h : IsOpen (U : Set (Idele K))) (hd : Idele.diag.range ≤ U)
    {x : Idele K} (hne : x ∉ U) :
    ∃ ψ : Hecke K, U ≤ ψ.ker ∧ ψ x ≠ 1 := by
  obtain ⟨χ,hχ,hx⟩ := Char.separates' h hne
  exact ⟨((annEquiv hd).symm ⟨χ,hχ⟩).val, hχ, hx⟩

end Hecke

namespace Char

variable {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
variable [CompactSpace A] [TotallyDisconnectedSpace A]

lemma mem_of_chars {S : Subgroup A} (hS : IsClosed (S : Set A))
    {x : A} (hx : ∀ χ : Char A, S ≤ χ.ker → χ x = 1) :
    x ∈ S := by
  have he : S = sInf {N : Subgroup A | IsOpen (N : Set A) ∧ S ≤ N} :=
    ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨S,hS⟩
  rw [he, Subgroup.mem_sInf]
  rintro U ⟨hU,hle⟩
  by_contra hn
  have := QuotientGroup.discreteTopology_iff.mpr hU
  have : Finite (A ⧸ U) := finite_of_compact_of_discrete
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨χ,hχ,hx'⟩ := separates' hU hn
  exact hx' (hx χ (hle.trans hχ))

lemma eq_of_chars {x y : A} (h : ∀ χ : Char A, χ x = χ y) : x = y := by
  rw [← div_eq_one, ← Subgroup.mem_bot]
  apply mem_of_chars
  · exact isClosed_singleton
  · intro χ _
    rw [map_div, h, div_self (χ.ne_zero _)]

end Char

section Simultaneous

variable {A G : Type*} [CommGroup A] [Group G]

lemma simultaneous_finite [Finite A] (e : G →* A →* (↥qbar)ˣ)
    (y : A →* (↥qbar)ˣ) (hy : ∀ a, (∀ x, e x a = 1) → y a = 1) : y ∈ e.range := by
  have : Finite (A →* (↥qbar)ˣ) := by
    apply (Nat.card_pos_iff.mp _).2
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
    exact Nat.card_pos
  have : HasEnoughRootsOfUnity (↥qbar) (Monoid.exponent (A →* (↥qbar)ˣ)) := by
    rw [Monoid.exponent_eq_of_mulEquiv (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A qbar).some]
    infer_instance
  rw [← CommGroup.forall_monoidHom_apply_eq_one_iff qbar]
  intro φ hφ
  rw [← CommGroup.apply_monoidHomMonoidHomEquiv]
  exact hy _ fun x => by rw [CommGroup.apply_monoidHomMonoidHomEquiv]; exact hφ _ ⟨x,rfl⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]

/--
If `e` is a family of characters of `G` parametrized multiplicatively
by a torsion group `A`, any compatible functional is evaluation at a
point (assuming a compact set of representatives suffices).
-/
lemma simultaneous (hA : ∀ a : A, 0 < orderOf a) (e : A →* Char G)
    (hk : ∃ s : Set G, IsCompact s ∧ ∀ x, ∃ x' ∈ s, ∀ a, e a x' = e a x)
    (y : A →* qbar) (hy : ∀ a, (∀ x, e a x = 1) → y a = 1) :
    ∃ x, ∀ a, e a x = y a := by
  obtain ⟨s,hs,hk⟩ := hk
  suffices (s ∩ ⋂ a, {x | e a x = y a}).Nonempty by
    obtain ⟨x,-,hx⟩ := this
    exact ⟨x, Set.mem_iInter.mp hx⟩
  apply hs.inter_iInter_nonempty _ fun a => isClosed_eq (e a).continuous continuous_const
  intro i
  let T := Subgroup.closure (i : Set A)
  have : Finite T := CommGroup.finite_of_fg_isMulTorsion _ (fun t => orderOf_pos_iff.mp (by
    rw [← orderOf_injective T.subtype T.subtype_injective]
    exact hA _))
  let φ : G →* T →* (↥qbar)ˣ :=
    MonoidHom.flip
      { toFun := fun a => (e a).toUnits
        map_one' := MonoidHom.ext fun _ => Units.ext (by simp)
        map_mul' := fun a b => MonoidHom.ext fun _ => Units.ext (by simp) }
  obtain ⟨x,hx⟩ := simultaneous_finite φ (y.toHomUnits.domRestrict T)
    (fun a ha => Units.ext (hy a (fun x => congrArg Units.val (ha x))))
  obtain ⟨z,hz,hzx⟩ := hk x
  refine ⟨z, hz, Set.mem_iInter₂.mpr (fun a ha => ?_)⟩
  let t : T := ⟨a, Subgroup.subset_closure ha⟩
  have ht := congrArg Units.val (DFunLike.congr_fun hx t)
  exact (hzx a).trans ht

end Simultaneous

end OAI.NumberTheory.Transcendence.Arith.CFT
