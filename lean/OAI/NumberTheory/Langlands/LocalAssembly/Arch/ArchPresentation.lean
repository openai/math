module

public import OAI.NumberTheory.Langlands.LocalAssembly.Arch.ArchCoordinates
import OAI.NumberTheory.Langlands.LocalWeil.Presentation

/-!
# Identification of the archimedean Weil group

Recover the presentation from the atlas. At a real place the lifted
conjugation is chosen to have class -1; then the square is forced by
the trace formula.
-/

public section
noncomputable section

open Function Topology

namespace OAI.NumberTheory.Langlands.LocalAssembly.Arch

open AbsGal WeilAtlas LocalWeil

variable [CFT.LocalFormation] {B K : LObj}

theorem high_injective {T : Atlas P B} {a : Arrow B K}
    {D : Type} [Group D] [TopologicalSpace D] (p : Pin T a D) (hi : High K) :
    Injective p.cl := by
  have := p.tg
  rw [injective_iff_map_eq_one p.cl]
  intro x hx
  refine p.emb.injective ((T.C.separated (p.incl x) ?_).trans (map_one _).symm)
  intro m
  have mem (x) : (T.f m).q (T.gal (p.incl x)) = 1 := by rw [p.comm, hi (p.gal x), map_one, map_one]
  let i := p.incl.toMonoidHom.codRestrict (((T.f m).q.comp T.gal.toMonoidHom).ker) mem
  let χ : D →ₜ* (T.L m : Type)ˣ :=
    ⟨(T.rel m).kerHom.comp i,
     (T.C.proper m).isProperMap.continuous.comp (p.incl.continuous.subtype_mk mem)⟩
  refine ⟨mem x, show χ x = 1 from ?_⟩
  rw [← p.isTopAb.lift_apply χ, hx, map_one]

variable [IsArch K] (T : Atlas P K) {n : ℕ}

private structure Plane (n : ℕ) (k : ℂˣ →ₜ* T.W) : Prop where
  isOpen : IsOpenMap k
  value (z) : coord T.root (T.f n) (k z) = (z : ℂ)⁻¹
  gal (z) : T.gal (k z) = 1
  lift (x) : T.gal x = 1 → ∃ z, k z = x

private theorem plane_exists (hi : High (T.L n)) : ∃ k, Plane T n k := by
  let f := T.f n
  let p := T.root.res f.toArrow
  let D := T.root.over f.toArrow
  let i := (Units.map (e f).toMonoidHom).comp p.cl.toMonoidHom
  have he := Units.map_bijective (f := (e f).toMonoidHom) ⟨(e f).injective, hi.e_surj f⟩
  have inj := high_injective p hi
  have ic : IsClosedEmbedding i :=
    (IsClosedEmbedding.units_map (f := (e f).toMonoidHom) (e_isometry f).isClosedEmbedding).comp
      (IsClosedEmbedding.of_continuous_injective_isClosedMap p.proper.continuous inj p.proper.isClosedMap)
  let t := (MulEquiv.ofBijective i (he.comp ⟨inj, p.surjective⟩)).symm
  have it (z) : i (t z) = z := t.symm_apply_apply z
  have tc : Continuous t := ic.isEmbedding.continuous_iff.mpr
    (continuous_id.congr fun z => (it z).symm)
  let k : ℂˣ →ₜ* T.W :=
    ⟨D.subtype.comp (t.toMonoidHom.comp invMonoidHom),
     continuous_subtype_val.comp (tc.comp continuous_inv)⟩
  refine ⟨k, ?_, ?_, fun z => hi.range f.toArrow (t z⁻¹).prop, ?_⟩
  · have op : IsOpen (D : Set T.W) := f.op.preimage T.root.gal.continuous
    have ot : IsOpenMap t := .of_inverse ic.continuous t.apply_symm_apply it
    exact op.isOpenMap_subtype_val.comp (ot.comp (Homeomorph.inv _).isOpenMap)
  · intro z
    have hv : coord T.root (T.f n) (k z) = i (t z⁻¹) := by
      change e f ((T.rel n).ψ (t z⁻¹)) = e f (p.cl (t z⁻¹))
      rw [p.cl_stage (n := n) f.comp_id, show p.incl _ = _ from T.root.incl_res f.toArrow (t z⁻¹)]
      rfl
    rw [hv, it, Units.val_inv_eq_inv_val]
  · intro x hx
    let y : D := ⟨x, show T.gal x ∈ f.range from hx.symm ▸ f.range.one_mem⟩
    obtain ⟨z, hz⟩ := t.surjective y
    exact ⟨z⁻¹, congrArg Subtype.val (show t z⁻¹⁻¹ = y by rw [inv_inv, hz])⟩

private theorem cover_j (hi : High (T.L n)) (hr : absDegree K = 1) :
    ∃ s : T.W, T.gal s = archConj K ∧ coord T.root (T.f n) (s^2) = -1 := by
  obtain ⟨s, hs⟩ := T.root.surjective (-1 : Kˣ)
  have d : Cut (T.f n) (.id K) (T.f n) := ⟨(T.f n).comp_id⟩
  have hm : archEmb K (T.root.cl s) = -1 := by rw [hs]; simp
  rcases eq_one_or_archConj (T.gal s) with h | h
  · rw [positive T.root _ d hi hr s h] at hm
    have : Complex.normSq (coord T.root (T.f n) s) = -1 := by exact_mod_cast hm
    exact (not_le_of_gt (neg_lt_zero.mpr one_pos) (this ▸ Complex.normSq_nonneg _)).elim
  · exact ⟨s, h, (negative T.root _ d hi hr s h).symm.trans hm⟩

variable {T} {k : ℂˣ →ₜ* T.W}

private theorem eq_k (hk : Plane T n k) (x) (h : T.gal x = 1) (z : ℂˣ)
    (hc : coord T.root (T.f n) x = (z : ℂ)⁻¹) : x = k z := by
  obtain ⟨z', rfl⟩ := hk.lift x h
  exact congrArg k (Units.ext (inv_injective ((hk.value z').symm.trans hc)))

private theorem present (hk : Plane T n k) (hi : High (T.L n)) :
    ∃ g : LocalWeil K →* T.W, (∀ z, g (ofComplex K z) = k z) ∧
      ∀ w, T.gal (g w) = toGalois K w := by
  obtain ⟨s, hs₀, hs⟩ : ∃ s : T.W, (absDegree K = 2 → s = 1) ∧ (absDegree K = 1 →
      T.gal s = archConj K ∧ coord T.root (T.f n) (s^2) = -1) := by
    rcases absDegree_arch K with h | h
    · obtain ⟨s, hs⟩ := cover_j T hi h
      exact ⟨s, by omega, fun _ => hs⟩
    · exact ⟨1, fun _ => rfl, by omega⟩
  have sqr (hr : absDegree K = 1) : s^2 = k (-1) :=
    eq_k hk _ (by rw [map_pow, sq, mul_eq_one_iff_inv_eq, arch_inv]) _ (by simpa using (hs hr).2)
  have mul (hr : absDegree K = 1) (z) : s * k z = k (star z) * s := by
    rw [← div_eq_iff_eq_mul]
    apply eq_k hk _ (by rw [map_div, map_mul, hk.gal, mul_one, div_self'])
    have d : Cut (T.f n) (.id K) (T.f n) := ⟨(T.f n).comp_id⟩
    rw [conj T.root _ d hr s (hs hr).1 _ (hk.gal z), hk.value, map_inv₀]
    rfl
  obtain ⟨g, hg, hj⟩ := exists_archLift K k.toMonoidHom s sqr mul hs₀
  change ∀ z, g (ofComplex K z) = k z at hg
  refine ⟨g, hg, fun w => ?_⟩
  induction w using arch_cases with
  | pos z => rw [hg, hk.gal, toGalois_ofComplex]
  | neg h z =>
    rw [map_mul, map_mul, map_mul, hg, hk.gal, hj, (hs h).1, toGalois_ofComplex, toGalois_j]

theorem concrete_arch (hi : High (T.L n)) :
    ∃ p : Concrete T (.id K), ∀ z,
      coord p.pin (T.f n) (ofComplex K z) = (z : ℂ)⁻¹ := by
  obtain ⟨k, hk⟩ := plane_exists T hi
  obtain ⟨g, hg, gal⟩ := present hk hi
  have onto : Surjective g := by
    intro x
    obtain ⟨w, hw⟩ := surjective_toGalois_arch K (T.gal x)
    obtain ⟨z, hz⟩ := hk.lift (x / g w) (by rw [map_div, gal, hw, div_self'])
    exact ⟨ofComplex K z * w, by rw [map_mul, hg, hz, div_mul_cancel]⟩
  have emb : IsOpenEmbedding g := by
    rw [isOpenEmbedding_iff_continuous_injective_isOpenMap]
    refine ⟨(continuous_arch_iff _).mpr (by simp_rw [hg]; exact k.continuous), ?_, ?_⟩
    · rw [injective_iff_map_eq_one]
      intro w hw
      obtain ⟨z, rfl⟩ := (toGalois_eq_one_iff_arch _ w).mp (by rw [← gal, hw, map_one])
      rw [hg, ← map_one k] at hw
      have h : z = 1 := Units.ext (inv_injective (by rw [← hk.value, ← hk.value, hw]))
      rw [h, map_one]
    · rw [IsTopologicalGroup.isOpenMap_iff_nhds_one, ← map_one (ofComplex K),
        ← (isOpenEmbedding_ofComplex K).map_nhds_eq, Filter.map_map,
        show g ∘ _ = k from funext hg]
      exact IsTopologicalGroup.isOpenMap_iff_nhds_one.mp hk.isOpen
  have cl : IsClosedEmbedding g := ⟨emb.isEmbedding, onto.range_eq ▸ isClosed_univ⟩
  refine ⟨⟨⟨g, emb.continuous⟩, cl, fun w => (gal w).trans (ClosureHom.id_galMap_apply _).symm,
    fun x _ => onto x⟩, fun z => ?_⟩
  change coord T.root _ (g (ofComplex K z)) = _
  rw [hg, hk.value]

end OAI.NumberTheory.Langlands.LocalAssembly.Arch
