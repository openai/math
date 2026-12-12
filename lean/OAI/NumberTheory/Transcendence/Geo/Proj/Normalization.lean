module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleProper
import OAI.NumberTheory.Transcendence.Geo.Proj.Dimension
public import OAI.NumberTheory.Transcendence.Geo.Proj.General
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleAvoid
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Noether normalization by ample sections

Can specify one of the sections in advance, provided its nonvanishing locus
is dense. Others chosen successively to cut down dimension. The basic version
uses a generated ample line bundle on a proper scheme over an infinite field.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Filter TopologicalSpace

variable {X Y : Scheme.{0}} {K : Type} [Field K]

namespace AlgebraicGeometry.Scheme.Hom

private theorem strictMono_auxNN (f : X ⟶ Y) [LocallyQuasiFinite f] : StrictMono f := by
  intro a b h
  refine lt_of_le_not_ge (Specializes.map h.le f.continuous) fun hn => ?_
  have e : f b = f a := ((Specializes.map h.le f.continuous).antisymm hn).eq
  obtain ⟨U, ho, hu⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp
    (f.isDiscrete_preimage_singleton (f a)) a rfl
  have ha : a ∈ U ∩ f ⁻¹' {f a} := hu.symm ▸ Set.mem_singleton _
  have hb : b ∈ U ∩ f ⁻¹' {f a} := ⟨(show b ⤳ a from h.le).mem_open ho ha.1, e⟩
  exact h.ne' (Set.mem_singleton_iff.mp (hu ▸ hb))

theorem exists_height_ge {d : ℕ} (h : d ≤ topologicalKrullDim X) :
    ∃ x : X, d ≤ Order.height x := by
  rw [topologicalKrullDim_eq, Order.krullDim_eq_iSup_height] at h
  obtain _ | d := d
  · obtain ⟨x, -⟩ := lt_iSup_iff.mp (lt_of_lt_of_le (WithBot.bot_lt_coe _) h)
    exact ⟨x, by simp⟩
  obtain ⟨x, hx⟩ := lt_iSup_iff.mp (lt_of_lt_of_le
    (show (d : WithBot ℕ∞) < (d.succ : ℕ) by exact_mod_cast d.lt_succ_self) h)
  exact ⟨x, by rw [Nat.cast_succ, ENat.add_one_le_iff (by simp)]; exact WithBot.coe_lt_coe.mp hx⟩

theorem surjective_of_dim_finite (f : X ⟶ Y) [IsFinite f] [IrreducibleSpace Y]
    {d : ℕ} (hx : d ≤ topologicalKrullDim X) (hy : topologicalKrullDim Y ≤ d) : Surjective f := by
  obtain ⟨x, hx⟩ := exists_height_ge hx
  let y := genericPoint (↥Y)
  have le : f x ≤ y := genericPoint_specializes _
  have ge : y ≤ f x := by
    by_contra hn
    have h : (d : ℕ∞) ≤ Order.height (f x) := hx.trans
      (Order.height_le_height_apply_of_strictMono _ f.strictMono_auxNN _)
    have : (d : ℕ∞) + 1 ≤ d := calc
      _ ≤ Order.height y := le_trans (add_le_add h le_rfl)
        (Order.height_add_one_le (lt_of_le_not_ge le hn))
      _ ≤ _ := WithBot.coe_le_coe.mp ((height_le_dim y).trans hy)
    simp [ENat.add_one_le_iff] at this
  exact ⟨fun z => ((show f x ⤳ y from ge).trans (genericPoint_specializes z)).mem_closed
    f.isClosedMap.isClosed_range (Set.mem_range_self _)⟩

end AlgebraicGeometry.Scheme.Hom

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {L : X.Line}

private theorem finite_generics [NoetherianSpace X] {Z : Set X} (hZ : IsClosed Z) :
    ∃ T : Set X, T.Finite ∧ T ⊆ Z ∧ ∀ x ∈ Z, ∃ y ∈ T, x ≤ y := by
  obtain ⟨S, hS, hc, hi, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  have := hS.to_subtype
  let g (i : S) := (hi _ i.property).genericPoint
  have hg (i) : IsGenericPoint (g i) i.val :=
    (hi _ i.property).isGenericPoint_genericPoint (hc _ i.property)
  refine ⟨Set.range g, Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨i.val, i.property, (hg i).mem⟩
  · rintro x ⟨t, ht, hx⟩
    exact ⟨g ⟨t, ht⟩, Set.mem_range_self _, (hg ⟨t, ht⟩).specializes hx⟩

theorem IsAmple.eventually_dense [AlgebraicGeometry.IsNoetherian X]
    (h : L.IsAmple) (M : X.Line) {U : X.Opens} (hU : Dense (U : Set X)) :
    ∀ᶠ n : ℕ in atTop, ∃ s : X.Raw, (L ^ n * M).Reg s ∧
      Dense (X.unitOpen s : Set X) ∧ X.unitOpen s ≤ U := by
  obtain ⟨T, hT, -, ht⟩ := finite_generics (X := X) isClosed_univ
  choose g hg he using fun y : T => (Scheme.mem_closure_open_iff U.isOpen).mp (hU y)
  have := hT.to_subtype
  have hf := Set.finite_range g
  have hg' : ∀ x ∈ hf.toFinset, x ∈ U := fun x hx =>
    let ⟨y, hy⟩ := hf.mem_toFinset.mp hx
    hy ▸ hg y
  filter_upwards [h.eventually_avoid_finset M hg'] with n hn
  obtain ⟨s, hs, -, hm, hi⟩ := hn
  refine ⟨s, hs, fun x => (Scheme.mem_closure_open_iff (X.unitOpen _).isOpen).mpr ?_, hi⟩
  obtain ⟨y, hy, hxy⟩ := ht x trivial
  exact ⟨g ⟨y, hy⟩, hm _ (hf.mem_toFinset.mpr (Set.mem_range_self _)), hxy.trans (he ⟨y, hy⟩)⟩

variable [Infinite K] (f : X ⟶ Sp K)

include f in
theorem GloballyGenerated.avoid (h : L.GloballyGenerated) {T : Set X} (ht : T.Finite) :
    ∃ s : X.Raw, L.Reg s ∧ ∀ y ∈ T, IsUnit (s y) := by
  let := ht.fintype
  choose v hv he using fun y : T => h y
  have p : ∀ᶠ c in generalCoefficients (↥T) K, ∀ y : T,
      IsUnit ((0 + ∑ i, f.spCoord (c i) * v i) y) :=
    eventually_all.mpr fun y => f.eventually_isUnit_sum 0 ⟨y, he y⟩
  obtain ⟨c, hc⟩ := p.exists
  simp only [zero_add] at hc
  exact ⟨∑ y, f.spCoord (c y) * v y, reg_sum (fun i _ x => (hv i x).left_mul' (f.regAt_spCoord _ x)),
    fun y hy => hc ⟨y, hy⟩⟩

include f in
theorem GloballyGenerated.cover_closed [NoetherianSpace X] (h : L.GloballyGenerated)
    {Z : Set X} (hZ : IsClosed Z) {n : ℕ} (hd : ∀ x ∈ Z, Order.height x < n) :
    ∃ t : Fin n → X.Raw, (∀ i, L.Reg (t i)) ∧ ∀ x ∈ Z, ∃ i, IsUnit (t i x) := by
  induction n generalizing Z with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun x hx => by simpa using hd x hx⟩
  | succ n ih =>
    obtain ⟨T, hT, ht, hg⟩ := finite_generics hZ
    obtain ⟨s, hs, he⟩ := h.avoid f hT
    have h' (x) (hx : x ∈ Z \ X.unitOpen s) : Order.height x < n := by
      obtain ⟨y, hy, hxy⟩ := hg x hx.1
      have hlt : x < y := lt_of_le_not_ge hxy fun hn =>
        hx.2 ((show x ⤳ y from hn).mem_open (X.unitOpen s).isOpen
          (hs.mem_unitOpen.mpr (he _ hy)))
      have hi := lt_of_le_of_lt (Order.height_add_one_le hlt) (hd _ (ht hy))
      rw [Nat.cast_succ] at hi
      exact lt_of_not_ge fun hn => hi.not_ge (add_le_add hn le_rfl)
    obtain ⟨t, ht, hv⟩ := ih (hZ.sdiff (X.unitOpen s).isOpen) h'
    refine ⟨Fin.cons s t, Fin.cases hs ht, fun x hx => ?_⟩
    by_cases hu : x ∈ X.unitOpen s
    · exact ⟨0, hs.mem_unitOpen.mp hu⟩
    obtain ⟨i, hi⟩ := hv x ⟨hx, hu⟩
    exact ⟨i.succ, hi⟩

include f in
theorem GloballyGenerated.extend_dense [AlgebraicGeometry.IsNoetherian X]
    (h : L.GloballyGenerated) {d : ℕ} (hd : topologicalKrullDim X ≤ d)
    {s : X.Raw} (hs : L.Reg s) (hdense : Dense (X.unitOpen s : Set X)) :
    ∃ t : Fin (d+1) → X.Raw, t 0 = s ∧ L.Generates t := by
  have h' (x) (hx : x ∉ X.unitOpen s) : Order.height x < d := by
    obtain ⟨y, hy, hxy⟩ := (Scheme.mem_closure_open_iff (X.unitOpen s).isOpen).mp (hdense x)
    have hlt : x < y := lt_of_le_not_ge hxy fun hn =>
      hx ((show x ⤳ y from hn).mem_open (X.unitOpen s).isOpen hy)
    have hle : Order.height x + 1 ≤ d :=
      (Order.height_add_one_le hlt).trans (WithBot.coe_le_coe.mp ((Scheme.height_le_dim y).trans hd))
    exact lt_of_not_ge fun hn =>
      (ENat.add_one_le_iff (by simp)).mp ((add_le_add hn le_rfl).trans hle) |>.false
  obtain ⟨t, ht, hv⟩ := h.cover_closed f (X.unitOpen s).isOpen.isClosed_compl h'
  refine ⟨Fin.cons s t, rfl, Fin.cases hs ht, fun x => ?_⟩
  by_cases hx : x ∈ X.unitOpen s
  · exact ⟨0, hs.mem_unitOpen.mp hx⟩
  · obtain ⟨i, hi⟩ := hv x hx; exact ⟨i.succ, hi⟩

variable [IsProper f]

theorem IsAmple.noether_normalization (h : L.IsAmple) (hg : L.GloballyGenerated)
    {d : ℕ} (hd : topologicalKrullDim X = d)
    {s : X.Raw} (hs : L.Reg s) (hdense : Dense (X.unitOpen s : Set X)) :
    ∃ (t : Fin (d+1) → X.Raw) (ht : L.Generates t),
      t 0 = s ∧ IsFinite (prod.lift f ht.hom) ∧ Surjective (prod.lift f ht.hom) := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := QuasiCompact.compactSpace_of_compactSpace f
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  obtain ⟨t, e, ht⟩ := hg.extend_dense f hd.le hs hdense
  have := ht.isFinite f h
  exact ⟨t, ht, e, this,
    Scheme.Hom.surjective_of_dim_finite _ hd.ge (by simp [PSpace.dim])⟩

theorem IsVeryAmple.noether_normalization (h : L.IsVeryAmple f)
    {d : ℕ} (hd : topologicalKrullDim X = d)
    {s : X.Raw} (hs : L.Reg s) (hdense : Dense (X.unitOpen s : Set X)) :
    ∃ (t : Fin (d+1) → X.Raw) (ht : L.Generates t),
      t 0 = s ∧ IsFinite (prod.lift f ht.hom) ∧ Surjective (prod.lift f ht.hom) :=
  have := QuasiCompact.compactSpace_of_compactSpace f
  h.isAmple.noether_normalization f h.globallyGenerated hd hs hdense

end OAI.NumberTheory.Transcendence.LineBundle
