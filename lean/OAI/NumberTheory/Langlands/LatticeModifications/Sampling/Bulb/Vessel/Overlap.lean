module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Vessel
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Model
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Overlap geometry

Write θ for the projection from the total germ to the monic cover.
It is universally closed after restricting to a neighborhood
of the site in that cover.
Over a (different) large open set, the map is identified with
the one to the ordinary raw model off the special fiber, i.e.
`FieldView.foot`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open _root_.CategoryTheory AG Space

open Wall Envelope Bin

namespace Vessel

open Langlands

section

variable {k : Type} [Field k] {A B : CommAlgCat.{0} k} {j : A ⟶ B} {r : A}

private lemma iso (h : Clears j r) : IsIso (Spec.map (awayMap j r)) :=
  have := h.iso
  ⟨Spec.map (inv _), by rw [← Spec.map_comp, IsIso.inv_hom_id, Spec.map_id],
    by rw [← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id]⟩

private lemma lift_iso (h : Clears j r) {L : Space k} (o : L ⟶ Spec A)
    (av : ∀ x, r ∉ (ptSpec _ (ptMap o x)).asIdeal) :
    ∃ i, IsPullback i (𝟙 _) (Spec.map j) o := by
  obtain ⟨g, rfl⟩ := (openImm_toAway r).exists_lift o (by
    rintro _ ⟨x, rfl⟩; exact (away_range ..).mpr (av x))
  have := iso h
  let f := Spec.map (awayMap j r)
  have s : IsPullback (g ≫ inv f) (𝟙 _) f g := .of_vert_isIso ⟨by simp⟩
  exact ⟨_, s.paste_horiz (isPushout_toAway j r).spec⟩

end

variable {G : Ground} {σ ρ : Type} {D : Raw G σ ρ} {H : Geometry D}
  {M : Root D} (V : Vessel M)

abbrev E := Spec (box V.χ)
abbrev o := Spec.map (toAway V.d)

/-- Projection is universally closed after restricting by `o`. -/
lemma near : ∃ (X' : Space G.k) (u : X' ⟶ _) (θ' : _),
    IsPullback u θ' (Spec.map V.θ) V.o ∧ UniversallyClosed θ' := by
  have hx : UniversallyClosed (Spec.map M.send) :=
    fun _ _ _ _ _ sq => (M.rooted.perfectEquiv.base sq).isHomeomorph.isClosedMap
  have hc := (isPushout_toAway V.u V.d).spec
  have hb := (isPushout_toAway V.j (V.u V.d)).spec
  have := iso V.shrink
  have hr := pb.isPullback (Spec.map M.send) (Spec.map (toAway (V.j (V.u V.d))))
  rw [θ, ← V.factor, Spec.map_comp, Spec.map_comp]
  refine ⟨_, _, _, hr.paste_vert (hb.paste_vert hc), ?_⟩
  exact (hx.base hr).comp ((ClosedImm.of_isIso _).universallyClosed.comp
    (((finiteMap_spec _).mpr V.finite).universallyClosed.base hc))

/-- Over a large open, projection is the foot map. -/
lemma overlap (W : M.FieldView H)
    {L : Space G.k} {i : L ⟶ V.E} (hi : OpenImm i)
    (av : ∀ x, (into V.χ).hom V.Δ ∉ (ptSpec _ (ptMap i x)).asIdeal) :
    ∃ (k : L ⟶ Spec (AwayAlg M.s)) (P : Space G.k) (l : P ⟶ H.U) (p : _),
      OpenImm k ∧ IsPullback l p W.foot k ∧ IsPullback (l ≫ H.j) p (Spec.map V.θ) i := by
  obtain ⟨r, hr⟩ := lift_iso V.clear i av
  have op := openImm_toAway M.s
  obtain ⟨k, eq⟩ := op.exists_lift r (by
    rintro _ ⟨x, rfl⟩
    specialize av x
    rw [← Category.id_comp i, ← hr.w, ptMap_comp, ptSpec_ptMap] at av
    change (into _ ≫ V.project).hom V.Δ ∉ (ptSpec _ (ptMap r x)).asIdeal at av
    rw [V.base] at av
    rw [away_range]
    have dvd := map_dvd M.adjusted.hom V.dvd
    have e : M.adjusted.hom (var none) = M.s := poly_var _ none
    rw [e] at dvd
    exact fun hx => av (Ideal.mem_of_dvd _ dvd hx))
  have := op.mono
  have hk : OpenImm k := .of_comp (eq.symm ▸ hi.base hr.flip)
  subst r
  have p := pb.isPullback W.foot k
  refine ⟨_, _, _, _, hk, p, ?_⟩
  rw [θ, Spec.map_comp, ← Category.comp_id (pb.snd ..)]
  exact (p.paste_horiz W.over).paste_vert hr

end Vessel
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
