module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.ConstituentAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.PartingAPI
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Constituent.Extension
import OAI.NumberTheory.Langlands.ClosureHom.Correspondence
import OAI.NumberTheory.Langlands.FRep.GlobalDescent
import OAI.NumberTheory.Langlands.FRep.Kernel
import OAI.NumberTheory.Langlands.FinPlace.InertiaFix

/-!
# Producing the staves

Fit our type-extension and multiplicity results to the absolute
Galois groups using a number field for the stabilizer. The remaining
geometric & good-place claims then follow by restriction and
tensoring.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open scoped _root_.OAI.GroupTheory.Langlands

open FRep Constituent

private theorem field_for {H : Subgroup (AbsGal ℚ)} (ho : IsOpen (H : Set (AbsGal ℚ))) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (f : ClosureHom ℚ F), f.range = H := by
  obtain ⟨F, _, f, h, e⟩ := ClosureHom.exists_range ⟨H, ho⟩
  let := f.base.toAlgebra
  have : Module.Finite ℚ F := h
  exact ⟨F, _, NumberField.of_module_finite ℚ F, f, e⟩

variable [PeriodRings] [GeoAPI]

private theorem arithmetic {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal ℚ)} (hx : X.Simple) (geo : X.Geometric)
    {s : Finset (FinPlace ℚ)} (ok : ∀ v ∈ s, X.Good v)
    {M : Subgroup (AbsGal ℚ)} [M.Normal] (prot : Protect s M)
    (mo : IsOpen (M : Set (AbsGal ℚ)))
    {F : Type} [Field F] [NumberField F] {f : ClosureHom ℚ F} (le : M ≤ f.range)
    {T W : FRep (QpBar p) (AbsGal F)} (t : T.Simple)
    (ker : M.comap f.galMap.toMonoidHom ≤ W.ρ.ker)
    (x : X.Iso ((T.tensor W).galInd f)) :
    T.Geometric ∧ W.OpenKer ∧
      ∀ v ∈ s, v.UnramOf f.base ∧
        ∀ u : FinPlace F, u.restrict f.base = v → T.Good u ∧ W.Good u := by
  have artin : W.OpenKer := Subgroup.isOpen_mono ker (mo.preimage f.galMap.continuous)
  have inj : Function.Injective f.galMap.toMonoidHom := f.injective_galMap f.finite
  have embed : T.Embeds (W.linHom (X.galRes f)) := by
    have pos : 0 < ((T.tensor W).galInd f).homDim X := by
      rw [← x.homDim (.refl X)]
      exact hx.homDim_self_pos
    rw [galInd, homDim_ind_left _ _ inj, homDim_curry] at pos
    exact t.embeds_iff.mpr pos
  refine ⟨(artin.geometric.linHom (geo.galRes f)).of_embeds embed, artin, ?_⟩
  intro v hv
  constructor
  · refine (v.unramOf_iff_loc f).mpr fun g hg => ?_
    have c : M ≤ f.range.normalCore := Subgroup.normal_le_normalCore.mpr le
    exact c (prot v hv g hg)
  intro u hu
  -- Also protect W: even its induction has M in its kernel.
  have m : M ≤ (W.galInd f).ρ.ker := (W.le_ker_ind_iff inj M).mpr ⟨.inr le, ker⟩
  have gw : (W.galInd f).Good v := ⟨(ok v hv).1, fun g hg => m (prot v hv g hg)⟩
  have w : W.Good u := (gw.galRes f hu).of_embeds (W.embeds_ind_comp inj)
  exact ⟨(w.linHom ((ok v hv).galRes f hu)).of_embeds embed, w⟩

theorem hasStaves [PartingAPI] : HasStaves := by
  constructor
  intro p _ X hx geo s ok
  obtain ⟨N, _, i, no, kn, hi, h⟩ := stationary_type hx
  have protect : Protect s N := fun v hv g hg => kn ((ok v hv).2 g hg)
  obtain ⟨M, _, l, T, prot, ext⟩ := h.extension no protect

  let H := i.inertia
  have := finiteIndex_inertia hi
  obtain ⟨t, W, ker, x⟩ := ext.split hx hi

  -- Transport across the isomorphism of Galois groups.
  obtain ⟨F, _, _, f, range⟩ := field_for (Subgroup.isOpen_mono i.le_inertia no)
  let r := f.galMap.toMonoidHom.codRestrict H fun g =>
    range.le ⟨g, rfl⟩
  have inj : Function.Injective r := fun _ _ eq =>
    f.injective_galMap f.finite (congrArg Subtype.val eq)
  have surj : Function.Surjective r := by
    intro h
    obtain ⟨g, eq⟩ := range.ge h.prop
    exact ⟨g, Subtype.ext eq⟩
  let e := MulEquiv.ofBijective r ⟨inj, surj⟩
  have transport (D : FRep (QpBar p) H) :
      ((D.comp r).galInd f).Iso (D.ind H.subtype) := by
    have : r.range.FiniteIndex := by rw [r.range_eq_top.mpr surj]; infer_instance
    exact ((D.comp r).ind_trans r H.subtype).symm.trans
      ((D.comp_ind_surjective surj).ind H.subtype)
  have tu := t.comp_of_surjective surj
  have le : M ≤ f.range := l.trans (i.le_inertia.trans range.ge)

  have ker' : M.comap f.galMap.toMonoidHom ≤ (W.comp r).ρ.ker := fun g hg =>
    ker (show r g ∈ M.subgroupOf H from hg)
  have x' := x.trans (transport _).symm
  obtain ⟨a, b, c⟩ := arithmetic hx geo ok prot ext.isOpen le tu ker' x'
  refine ⟨F, _, _, f, T.comp r, W.comp r, tu, a, b, x', c, ?_⟩

  intro Y d o
  let V := Y.comp e.symm.toMonoidHom
  have ce : Continuous e := f.galMap.continuous.subtype_mk _
  have vo : V.OpenKer :=
    o.comp _ (e.toEquiv.toHomeomorphOfContinuousClosed ce ce.isClosedMap).symm.continuous
  have eq : V.comp r = Y := by
    have : e.symm.toMonoidHom.comp r = .id _ := MonoidHom.ext fun g => e.symm_apply_apply g
    change Y.comp (e.symm.toMonoidHom.comp r) = Y
    rw [this]; rfl
  rw [← eq]
  exact ext.solo (Y := V) d vo (transport (T.tensor V))

end OAI.NumberTheory.Langlands.GaloisReciprocity
