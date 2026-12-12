module

public import OAI.NumberTheory.Transcendence.Deep.RZ.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Places

Partially defined homomorphisms, characterized by a valuation ring and an embedding
of its residue field. Unlike the latter presentation, they transparently compose.
Functoriality of Riemann–Zariski spaces is not limited to field embeddings but available
for places.

Also prove the place extension theorem into algebraically closed target fields.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.RZ

/-- A place from `K` to `L`, represented by its graph. -/
structure Place (K L : Type*) [Field K] [Field L] where
  graph : Subring (K × L)
  functional : ∀ {x y z}, (x, y) ∈ graph → (x, z) ∈ graph → y = z
  complete : ∀ x, (∃ y, (x, y) ∈ graph) ∨ (x⁻¹, 0) ∈ graph

namespace Place

variable {K L M N : Type*} [Field K] [Field L] [Field M] [Field N]
variable {x x' : K} {y y' : L} {z : M}

def Maps (p : Place K L) (x : K) (y : L) : Prop := (x, y) ∈ p.graph

section
variable {p : Place K L}

lemma Maps.unique (h : p.Maps x y) (h' : p.Maps x y') : y = y' :=
  p.functional h h'

lemma zero (p : Place K L) : p.Maps 0 0 := p.graph.zero_mem

lemma one (p : Place K L) : p.Maps 1 1 := p.graph.one_mem

lemma Maps.add (h : p.Maps x y) (h' : p.Maps x' y') : p.Maps (x + x') (y + y') :=
  p.graph.add_mem h h'

lemma Maps.neg (h : p.Maps x y) : p.Maps (-x) (-y) :=
  p.graph.neg_mem h

lemma Maps.sub (h : p.Maps x y) (h' : p.Maps x' y') : p.Maps (x - x') (y - y') :=
  p.graph.sub_mem h h'

lemma Maps.mul (h : p.Maps x y) (h' : p.Maps x' y') : p.Maps (x * x') (y * y') :=
  p.graph.mul_mem h h'

lemma Maps.pow (h : p.Maps x y) (n : ℕ) : p.Maps (x ^ n) (y ^ n) :=
  p.graph.pow_mem h n

lemma Maps.ne_zero (h : p.Maps x y) (hy : y ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact hy (h.unique p.zero)

lemma Maps.not_inv_zero (h : p.Maps x y) (hx : x ≠ 0) : ¬ p.Maps x⁻¹ 0 := by
  intro h'
  have k := h.mul h'
  rw [mul_zero, mul_inv_cancel₀ hx] at k
  exact one_ne_zero (p.one.unique k)

lemma Maps.inv (h : p.Maps x y) (hy : y ≠ 0) : p.Maps x⁻¹ y⁻¹ := by
  obtain (⟨w, hw⟩ | hx) := p.complete x⁻¹
  · have k := h.mul hw
    rw [mul_inv_cancel₀ (h.ne_zero hy)] at k
    rw [inv_eq_of_mul_eq_one_right (k.unique p.one)]
    exact hw
  · rw [inv_inv] at hx
    exact (hy (h.unique hx)).elim

end

lemma ext {p q : Place K L} (h : ∀ ⦃x y⦄, p.Maps x y → q.Maps x y) : p = q := by
  suffices e : p.graph = q.graph by cases p; cases q; cases e; rfl
  refine le_antisymm (fun _ hx => h hx) ?_
  rintro ⟨x, y⟩ hy
  change q.Maps x y at hy
  obtain ⟨z, hz⟩ : ∃ z, p.Maps x z := by
    obtain rfl | hx := eq_or_ne x 0
    · exact ⟨0, p.zero⟩
    · exact (p.complete x).resolve_right (fun hb => hy.not_inv_zero hx (h hb))
  exact hy.unique (h hz) ▸ hz

/-- A field embedding as a place. -/
def ofHom (f : K →+* L) : Place K L where
  graph := {
    carrier := {xy | f xy.1 = xy.2}
    zero_mem' := map_zero f
    one_mem' := map_one f
    add_mem' := by simp +contextual
    mul_mem' := by simp +contextual
    neg_mem' := by simp +contextual }
  functional h h' := Eq.trans (Eq.symm h) h'
  complete x := .inl ⟨f x, rfl⟩

@[simp] lemma ofHom_maps (f : K →+* L) : (ofHom f).Maps x y ↔ f x = y := Iff.rfl

def id (K : Type*) [Field K] : Place K K := ofHom (.id K)

@[simp] lemma id_maps : (id K).Maps x x' ↔ x = x' := Iff.rfl

def comp (q : Place L M) (p : Place K L) : Place K M where
  graph := {
    carrier := {xz | ∃ y, p.Maps xz.1 y ∧ q.Maps y xz.2}
    zero_mem' := ⟨0, p.zero, q.zero⟩
    one_mem' := ⟨1, p.one, q.one⟩
    add_mem' := by
      rintro _ _ ⟨_, h, g⟩ ⟨_, h', g'⟩
      exact ⟨_, h.add h', g.add g'⟩
    mul_mem' := by
      rintro _ _ ⟨_, h, g⟩ ⟨_, h', g'⟩
      exact ⟨_, h.mul h', g.mul g'⟩
    neg_mem' := by
      rintro _ ⟨_, h, g⟩
      exact ⟨_, h.neg, g.neg⟩ }
  functional := by
    rintro x z z' ⟨y, h, g⟩ ⟨y', h', g'⟩
    obtain rfl := h.unique h'
    exact g.unique g'
  complete x := by
    obtain (⟨y, h⟩ | hx) := p.complete x
    · obtain rfl | hy := eq_or_ne y 0
      · exact .inl ⟨_, _, h, q.zero⟩
      obtain (⟨z, g⟩ | g) := q.complete y
      · exact .inl ⟨_, _, h, g⟩
      · exact .inr ⟨_, Maps.inv h hy, g⟩
    · exact .inr ⟨_, hx, q.zero⟩

@[simp] lemma comp_maps (q : Place L M) (p : Place K L) :
    (q.comp p).Maps x z ↔ ∃ y, p.Maps x y ∧ q.Maps y z := Iff.rfl

lemma Maps.trans {p : Place K L} {q : Place L M} (h : p.Maps x y) (g : q.Maps y z) :
    (q.comp p).Maps x z := ⟨_, h, g⟩

lemma comp_assoc (r : Place M N) (q : Place L M) (p : Place K L) :
    (r.comp q).comp p = r.comp (q.comp p) := by
  apply ext
  rintro _ _ ⟨_, h, _, g, k⟩
  exact ⟨_, ⟨_, h, g⟩, k⟩

@[simp] lemma id_comp (p : Place K L) : (id L).comp p = p := ext (by simp)

@[simp] lemma comp_id (p : Place K L) : p.comp (id K) = p := ext (by simp)

@[simp] lemma ofHom_comp (f : K →+* L) (g : L →+* M) :
    ofHom (g.comp f) = (ofHom g).comp (ofHom f) := ext (by simp)

lemma ofHom_injective : Function.Injective (ofHom (K := K) (L := L)) := by
  intro f g e
  ext x
  exact (ofHom_maps f).mp (e ▸ ((ofHom_maps g).mpr rfl))

/-- Raw evaluation; only valid when defined. -/
def eval (p : Place K L) (x : K) : L := Classical.epsilon (p.Maps x)

lemma Maps.eval_eq {p : Place K L} (h : p.Maps x y) : p.eval x = y :=
  Maps.unique (Classical.epsilon_spec (show ∃ y, p.Maps x y from ⟨_, h⟩)) h

/-! ## Domain and valuation ring description -/

variable (p : Place K L)

def dom : ValuationSubring K where
  carrier := {x | ∃ y, p.Maps x y}
  zero_mem' := ⟨_, p.zero⟩
  one_mem' := ⟨_, p.one⟩
  add_mem' := by rintro _ _ ⟨_, h⟩ ⟨_, g⟩; exact ⟨_, h.add g⟩
  mul_mem' := by rintro _ _ ⟨_, h⟩ ⟨_, g⟩; exact ⟨_, h.mul g⟩
  neg_mem' := by rintro _ ⟨_, h⟩; exact ⟨_, h.neg⟩
  mem_or_inv_mem' x := (p.complete x).imp_right (fun h => ⟨_, h⟩)

lemma mem_dom : x ∈ p.dom ↔ ∃ y, p.Maps x y := Iff.rfl

lemma maps_eval (hx : x ∈ p.dom) : p.Maps x (p.eval x) := Classical.epsilon_spec hx

lemma Maps.mem {p : Place K L} (h : p.Maps x y) : x ∈ p.dom := ⟨_, h⟩

def toHom : p.dom →+* L where
  toFun x := p.eval x
  map_zero' := p.zero.eval_eq
  map_one' := p.one.eval_eq
  map_add' x y := ((p.maps_eval x.2).add (p.maps_eval y.2)).eval_eq
  map_mul' x y := ((p.maps_eval x.2).mul (p.maps_eval y.2)).eval_eq

lemma maps_toHom (x : p.dom) : p.Maps x (p.toHom x) := p.maps_eval x.2

lemma maps_zero_of_nonunits (hx : x ∈ p.dom.nonunits) : p.Maps x 0 := by
  obtain (rfl | h) := (p.dom.mem_nonunits_iff_or).mp hx
  · exact p.zero
  simpa only [Maps, inv_inv] using (p.complete x⁻¹).resolve_left h

open IsLocalRing

instance : IsLocalHom p.toHom := by
  apply ((local_hom_TFAE p.toHom).out 1 4).mpr
  intro x hx
  rw [Ideal.mem_comap, (p.maps_toHom x).unique (p.maps_zero_of_nonunits
    (ValuationSubring.coe_mem_nonunits_iff.mpr hx))]
  exact Ideal.zero_mem _

section
variable {V : ValuationSubring K} (f : V →+* L) [IsLocalHom f]

def ofValuation : Place K L where
  graph := (V.subtype.prod f).range
  functional := by
    rintro x y z ⟨a, ha⟩ ⟨b, hb⟩
    have e : a = b := Subtype.ext ((congrArg Prod.fst ha).trans (congrArg Prod.fst hb).symm)
    subst b
    exact congrArg Prod.snd (ha.symm.trans hb)
  complete x := by
    by_cases hx : x ∈ V
    · exact .inl ⟨f ⟨x,hx⟩, ⟨x,hx⟩, rfl⟩
    obtain ⟨h,h'⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp
      ((V.mem_nonunits_iff_or (x := x⁻¹)).mpr (.inr (by simpa)))
    refine .inr ⟨⟨_, h⟩, Prod.ext rfl ?_⟩
    change f ⟨_, h⟩ = 0
    by_contra hn
    exact h' (IsLocalHom.map_nonunit (f := f) _ (isUnit_iff_ne_zero.mpr hn))

lemma ofValuation_maps : (ofValuation f).Maps x y ↔ ∃ hx : x ∈ V, f ⟨x, hx⟩ = y := by
  constructor
  · rintro ⟨⟨a, h⟩, e⟩
    obtain rfl : a = x := congrArg Prod.fst e
    exact ⟨h, congrArg Prod.snd e⟩
  · rintro ⟨h, rfl⟩; exact ⟨⟨_, h⟩, rfl⟩

@[simp] lemma ofValuation_dom : (ofValuation f).dom = V := by
  ext; simp [mem_dom, ofValuation_maps]

end

@[simp] lemma ofValuation_toHom : ofValuation p.toHom = p := by
  apply ext
  intro x y h
  obtain ⟨hx, rfl⟩ := (ofValuation_maps _).mp h
  exact p.maps_toHom ⟨x, hx⟩

def res (V : ValuationSubring K) : Place K (ResidueField V) := ofValuation (residue V)

@[simp] lemma res_dom (V : ValuationSubring K) : (res V).dom = V := ofValuation_dom _

/-! ## Functoriality -/

def comap (V : ValuationSubring L) : ValuationSubring K := ((res V).comp p).dom

lemma dom_comp_mem (q : Place L M) :
    x ∈ (q.comp p).dom ↔ ∃ y, p.Maps x y ∧ y ∈ q.dom := by
  constructor
  · rintro ⟨_, _, h, g⟩; exact ⟨_, h, g.mem⟩
  · rintro ⟨_, h, _, g⟩; exact ⟨_, _, h, g⟩

lemma mem_comap (V : ValuationSubring L) :
    x ∈ p.comap V ↔ ∃ y, p.Maps x y ∧ y ∈ V := by
  rw [comap, dom_comp_mem, res_dom]

lemma Maps.mem_comap {p : Place K L} (h : p.Maps x y) (V : ValuationSubring L) :
    x ∈ p.comap V ↔ y ∈ V := by
  rw [Place.mem_comap]
  constructor
  · rintro ⟨_, g, hy⟩; exact g.unique h ▸ hy
  · exact fun hy => ⟨_, h, hy⟩

lemma comap_le (V : ValuationSubring L) : p.comap V ≤ p.dom := by
  intro x hx
  obtain ⟨_, h, _⟩ := (p.mem_comap _).mp hx
  exact h.mem

lemma dom_comp (q : Place L M) : (q.comp p).dom = p.comap q.dom :=
  SetLike.ext (fun _ => by rw [dom_comp_mem, mem_comap])

lemma comap_comp (q : Place L M) (V : ValuationSubring M) :
    (q.comp p).comap V = p.comap (q.comap V) := by
  rw [comap, ← comp_assoc, dom_comp]
  rfl

@[simp] lemma comap_ofHom (f : K →+* L) (V : ValuationSubring L) :
    (ofHom f).comap V = V.comap f := by
  ext; simp [mem_comap]

lemma comap_isSpectralMap :
    IsSpectralMap (fun v : RZ L => (⟨p.comap v.1⟩ : RZ K)) := by
  apply isSpectralMap_iff.mpr
  intro x
  by_cases hx : x ∈ p.dom
  · obtain ⟨y, h⟩ := (p.mem_dom).mp hx
    have e : _ = basic y := Set.ext (fun v =>
      show v ∈ ((fun v : RZ L => (⟨p.comap v.1⟩ : RZ K)) ⁻¹' basic x) ↔ _ from
        h.mem_comap v.1)
    rw [e]; exact ⟨isOpen_basic y, isCompact_basic y⟩
  · have e : ((fun v : RZ L => (⟨p.comap v.1⟩ : RZ K)) ⁻¹' basic x) = ∅ :=
      Set.eq_empty_of_forall_notMem (fun v h => hx (p.comap_le v.1 h))
    rw [e]; exact ⟨isOpen_empty, isCompact_empty⟩

def rz : C(RZ L, RZ K) := ⟨_, p.comap_isSpectralMap.continuous⟩

lemma rz_comp (q : Place L M) : (q.comp p).rz = p.rz.comp q.rz :=
  ContinuousMap.ext (fun v => RZ.equiv.injective (p.comap_comp q v.1))

lemma rz_ofHom (f : K →+* L) : (ofHom f).rz = restrict f :=
  ContinuousMap.ext (fun v => RZ.equiv.injective (comap_ofHom f v.1))

section
variable {U : ValuationSubring K} {V : ValuationSubring L} (h : U ≤ p.comap V)

def hom : U →+* V :=
  (p.toHom.comp (Subring.inclusion (show U.toSubring ≤ p.dom.toSubring from
    h.trans (p.comap_le V)))).codRestrict V fun x =>
      ((p.maps_toHom _).mem_comap V).mp (h x.2)

lemma coe_hom (x : U) : (p.hom h x : L) = p.eval x := rfl

lemma maps_hom (x : U) : p.Maps x (p.hom h x) :=
  p.maps_eval (p.comap_le V (h x.2))

instance : IsLocalHom (p.hom (U := p.comap V) le_rfl) := by
  constructor
  rintro x hx
  have hx' : (p.hom le_rfl x : L) ∉ V.nonunits := fun hn =>
    ValuationSubring.coe_mem_nonunits_iff.mp hn hx
  rw [V.mem_nonunits_iff_or, not_or, not_not] at hx'
  by_contra h
  have h' : (x : K) ∈ (p.comap V).nonunits := ValuationSubring.coe_mem_nonunits_iff.mpr h
  have m := p.maps_hom le_rfl x
  exact ((p.comap V).mem_nonunits_iff_or.mp h').resolve_left (m.ne_zero hx'.1)
    (((m.inv hx'.1).mem_comap V).mpr hx'.2)

end

/-! ## Extension theorem -/

variable {A : Type*} [CommRing A]

private def Func (G : Subring (K × L)) : Prop := ∀ y, (0, y) ∈ G → y = 0

private lemma func_range (f : A →+* K) (g : A →+* L)
    (h : RingHom.ker f ≤ RingHom.ker g) : Func (f.prod g).range := by
  rintro y ⟨x, e⟩
  exact (show g x = y from congrArg Prod.snd e) ▸ h (show f x = 0 from congrArg Prod.fst e)

private lemma exists_maximal (G : Subring (K × L)) (hG : Func G) :
    ∃ G', G ≤ G' ∧ Maximal Func G' := by
  refine zorn_le_nonempty₀ {H | Func H} ?_ G hG
  intro c hc hch X hX
  have : Nonempty c := ⟨⟨X, hX⟩⟩
  refine ⟨⨆ H : c, H.1, ?_, fun H h => le_iSup (fun H : c => H.1) ⟨_, h⟩⟩
  intro y hy
  obtain ⟨H, h⟩ := (Subring.mem_iSup_of_directed hch.directedOn.directed_val).mp hy
  exact hc H.2 y h

variable [IsAlgClosed L]

lemma nonempty_algHom [Algebra K A] [Algebra K L] [Algebra.FiniteType K A]
    [Nontrivial A] : Nonempty (A →ₐ[K] L) := by
  obtain ⟨I, _⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field I
  have := finite_of_finite_type_of_isJacobsonRing K (A ⧸ I)
  exact ⟨IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ K I)⟩

-- Maximality + existence of a dominating valuation ring imply completeness:
-- given any element of that valuation ring, specialize its residue together with
-- the already prescribed base, via Nullstellensatz.
private lemma specializes_point {G : Subring (K × L)} (hG : Maximal Func G)
    [IsLocalRing A] (V : ValuationSubring K) (f : A →+* V) (g : A →+* L)
    [IsLocalHom f] [IsLocalHom g] (h : G ≤ ((V.subtype.comp f).prod g).range) (x : V) :
    ∃ y, (x.val, y) ∈ G ∧ (residue V x = 0 → y = 0) := by
  let := (ResidueField.map f).toAlgebra
  let := (ResidueField.lift g).toAlgebra
  let C := Algebra.adjoin (ResidueField A) {residue V x}
  have := C.fg_iff_finiteType.mp ⟨{residue V x}, by rw [Finset.coe_singleton]⟩
  obtain ⟨e⟩ : Nonempty (C →ₐ[ResidueField A] L) := nonempty_algHom
  let S := C.toSubring.comap (residue V)
  let i := V.subtype.comp S.subtype
  let j := e.toRingHom.comp (((residue V).comp S.subtype).codRestrict C (fun z => z.2))
  have le : (i.prod j).range ≤ G := by
    refine hG.2 (func_range i j ?_) (h.trans ?_)
    · intro z hz
      have : z = 0 := Subtype.ext (Subtype.ext hz)
      exact this ▸ Ideal.zero_mem _
    · rintro _ ⟨a, rfl⟩
      have e₁ : residue V (f a) = algebraMap (ResidueField A) (ResidueField V) (residue A a) :=
        (ResidueField.map_residue _ _).symm
      have ha : residue V (f a) ∈ C := by rw [e₁]; exact C.algebraMap_mem _
      refine ⟨⟨f a, ha⟩, Prod.ext rfl ?_⟩
      change e ⟨_, ha⟩ = g a
      rw [show (⟨_, ha⟩ : C) = algebraMap (ResidueField A) C (residue A a) from
        Subtype.ext e₁, e.commutes]
      rfl
  have hx : residue V x ∈ C := Algebra.subset_adjoin (Set.mem_singleton _)
  exact ⟨e ⟨_, hx⟩, le ⟨⟨x, hx⟩, rfl⟩, fun h =>
    (congrArg e (show (⟨_, hx⟩ : C) = 0 from Subtype.ext h)).trans (map_zero e)⟩

private lemma complete_local {G : Subring (K × L)} (hG : Maximal Func G)
    [IsLocalRing A] (f : A →+* K) (g : A →+* L) [IsLocalHom g]
    (h : G ≤ (f.prod g).range) (x : K) :
    (∃ y, (x, y) ∈ G) ∨ (x⁻¹, 0) ∈ G := by
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  have : IsLocalHom (f.codRestrict V hV) := hloc
  have aux := specializes_point hG V (f.codRestrict V hV) g h
  by_cases hx : x ∈ V
  · obtain ⟨y, hy, _⟩ := aux ⟨x, hx⟩
    exact .inl ⟨_, hy⟩
  · have hn : x⁻¹ ∈ V.nonunits :=
      V.mem_nonunits_iff_or.mpr (.inr (by simpa))
    obtain ⟨ha, hb⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp hn
    obtain ⟨y, hy, hy0⟩ := aux ⟨_, ha⟩
    obtain rfl := hy0 ((residue_eq_zero_iff _).mpr hb)
    exact .inr hy

private lemma complete_maximal {G : Subring (K × L)} (hG : Maximal Func G)
    (x : K) : (∃ y, (x, y) ∈ G) ∨ (x⁻¹, 0) ∈ G := by
  let f := (RingHom.fst K L).comp G.subtype
  let g := (RingHom.snd K L).comp G.subtype
  let P := RingHom.ker g
  have : P.IsPrime := RingHom.ker_isPrime g
  have hg : ∀ s : P.primeCompl, IsUnit (g s) :=
    fun s => isUnit_iff_ne_zero.mpr s.2
  have hf : ∀ s : P.primeCompl, IsUnit (f s) := by
    intro s
    refine isUnit_iff_ne_zero.mpr (fun e => s.2 (hG.1 (g s) ?_))
    rw [← e]; exact s.1.2
  let B := Localization.AtPrime P
  let g' : B →+* L := IsLocalization.lift hg
  have : IsLocalHom g' := by
    constructor
    intro b hb
    obtain ⟨⟨a, s⟩, e⟩ := IsLocalization.surj P.primeCompl b
    have hu : IsUnit (g a) := by
      rw [← IsLocalization.lift_eq (S := B) hg a, ← e, map_mul]
      exact hb.mul ((IsLocalization.map_units B s).map g')
    have hu' : IsUnit (algebraMap G B a) :=
      IsLocalization.map_units B (⟨a, hu.ne_zero⟩ : P.primeCompl)
    exact isUnit_of_mul_isUnit_left (e ▸ hu')
  refine complete_local hG (IsLocalization.lift hf) g' ?_ x
  intro a ha
  exact ⟨algebraMap G B ⟨a, ha⟩, Prod.ext (IsLocalization.lift_eq _ _) (IsLocalization.lift_eq _ _)⟩

/-- Specialize the subring of `K` given by `f`, according to any prescribed homomorphism
to an algebraically closed field. -/
theorem exists_maps (f : A →+* K) (g : A →+* L) (h : RingHom.ker f ≤ RingHom.ker g) :
    ∃ p : Place K L, ∀ a, p.Maps (f a) (g a) := by
  obtain ⟨G, le, hm⟩ := exists_maximal _ (func_range f g h)
  refine ⟨⟨G, ?_, complete_maximal hm⟩, fun a => le ⟨_, rfl⟩⟩
  intro x y z hy hz
  refine sub_eq_zero.mp (hm.1 _ ?_)
  rw [← sub_self x]; exact G.sub_mem hy hz

theorem exists_maps_of_injective (f : A →+* K) (g : A →+* L) (hf : Function.Injective f) :
    ∃ p : Place K L, ∀ a, p.Maps (f a) (g a) :=
  exists_maps f g (by rw [(RingHom.injective_iff_ker_eq_bot f).mp hf]; exact bot_le)

theorem exists_extension (f : K →+* M) :
    ∃ q : Place M L, q.comp (ofHom f) = p := by
  obtain ⟨q, h⟩ := exists_maps_of_injective (f.comp p.dom.subtype) p.toHom
    (f.injective.comp Subtype.val_injective)
  refine ⟨q, Eq.symm (ext ?_)⟩
  intro x y hy
  exact ⟨_, (ofHom_maps f).mpr rfl, hy.unique (p.maps_toHom ⟨x, hy.mem⟩) ▸ h ⟨x, hy.mem⟩⟩

end Place
end OAI.NumberTheory.Transcendence.RZ
