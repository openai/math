module

public import OAI.NumberTheory.Langlands.GlobalLocalization
public import OAI.NumberTheory.Langlands.MotionIndex
import OAI.NumberTheory.Langlands.RingHom.ExplicitTower

/-!
# Field transport for the chosen global Weil group
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Relative

open GroupTheory.Langlands

open GW Function Topology

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable (i : ClosureHom ℚ F) (j : ClosureHom ℚ E)

lemma arc_of_embedding
    (u : F →+* E) (k : K)
    (h : ∀ x, j.emb j.finite (u x) = GalCompact.gal K k (i.emb i.finite x)) :
    ∃ a : MotionArc K i j, a.f.base = u ∧ a.k = k⁻¹ := by
  let s := GalCompact.gal K k
  let f : ClosureHom F E :=
    { base := u
      bar := (j.bar.comp s.toRingEquiv.toRingHom).comp (i.barEquiv i.finite).symm.toRingHom
      commutes := fun x => by
        change j.bar (GalCompact.gal K k (i.emb i.finite x)) = _
        rw [← h, j.bar_emb] }
  refine ⟨⟨f, k⁻¹, ?_⟩, rfl, rfl⟩
  rw [map_inv]
  ext x
  change j.bar (s ((i.barEquiv i.finite).symm (i.bar (s⁻¹ x)))) = j.bar x
  simp

/-- The (motion arc) transfer law entails the conjugation law. Here
`u` is the isomorphism induced by `π(z)` when the two fields are
conjugate by that element. -/
theorem conjugation_of_transfer (c : ZF K i →ₜ* IdeleClass F) (c' : ZF K j →ₜ* IdeleClass E)
    (hv : ∀ (a : MotionArc K i j) x, ver a.map.toMonoidHom c'.toMonoidHom x =
      IdeleClass.map a.f.base (c x))
    (u : F →+* E) (hu : Surjective u) (z : TimeGroup K)
    (h : ∀ x, j.emb j.finite (u x) = TimeGroup.gal K z (i.emb i.finite x)) (x : ZF K i) :
    ∃ y, ZF.subtype K j y = z * ZF.subtype K i x * z⁻¹ ∧
      c' y = IdeleClass.map u (c x) := by
  obtain ⟨a, rfl, ha⟩ := arc_of_embedding i j u z.2 h
  have hb : Bijective a.map.toMonoidHom := by
    refine ⟨a.map_injective, ?_⟩
    rwa [← MonoidHom.range_eq_top, ← Subgroup.index_eq_one, a.index_map,
      RingHom.degree_eq_one_iff]
  obtain ⟨y, hy⟩ := hb.2 x
  change a.map y = x at hy
  subst x
  refine ⟨y, ?_, (ver_bijective _ _ hb y).symm.trans (hv a _)⟩
  rw [a.subtype_map, ha]
  ext <;> simp [mul_assoc]

/-- Tate conjugation for the chosen Weil group (Tate convention:
`classGeom = r_E⁻¹ ∘ ab`). -/
theorem conjugation [GlobalWeilLaws]
    (u : F →+* E) (hu : Surjective u) (z : GlobalWeil)
    (h : ∀ x, j.emb j.finite (u x) = TimeGroup.gal _ z (i.emb i.finite x))
    (x : GW i) :
    ∃ y : GW j, ZF.subtype _ j y = z * ZF.subtype _ i x * z⁻¹ ∧
      classGeom j y = IdeleClass.map u (classGeom i x) :=
  conjugation_of_transfer i j _ _ GlobalWeilLaws.ver_classGeom u hu z h x

/-- Checking localizations requires only the ordinary squares with
extension field subgroups (not all arcs). -/
theorem loc_iff [GlobalWeilLaws]
    (v : Place F) (f : ClosureHom F v.Comp)
    (hf : f.base = algebraMap F v.Comp) (l : LocalWeil v.Comp →ₜ* GW i) :
    IsWeilLocalization i v f l ↔
    (∀ w, ZF.gal _ i (l w) = f.galMap (LocalWeil.toGalois _ w)) ∧
    ∀ {L : Type} [Field L] [NumberField L]
      (s : ClosureHom F L)
      (v' : Place L) (f' : ClosureHom L v'.Comp), f'.base = algebraMap L v'.Comp →
      ∀ (g : ClosureHom v.Comp v'.Comp) (hg : Continuous g.base), g.comp f = f'.comp s →
      ∀ (w : LocalWeil v'.Comp) (x : GW (s.comp i)),
        (MotionArc.incl _ s rfl).map x = l (LocalWeil.map g hg w) →
        classArith _ x = IdeleClass.single v' (LocalWeil.classArith _ w) := by
  constructor
  · exact fun h => ⟨h.gal, fun s => h.square (.incl _ s rfl)⟩
  rintro ⟨h, hs⟩
  refine ⟨hf, h, ?_⟩
  intro L _ _ i' a v' f' hf' g hg he w x hx
  let b := MotionArc.incl (ι := i) GlobalWeilCompact a.f rfl
  let c : MotionArc GlobalWeilCompact (a.f.comp i) i' := ⟨.id L, a.k, a.eq⟩
  have ha : c.comp b = a := by ext <;> simp [b, c]
  have hm : b.map (c.map x) = l (LocalWeil.map g hg w) := by
    rw [← hx]
    simpa only [MotionArc.comp_map, ContinuousMonoidHom.coe_comp, Function.comp_apply] using
      congrArg (fun a' => (MotionArc.map a') x) ha
  have hh := hs _ v' f' hf' g hg he w _ hm
  rw [GlobalWeilLaws.classArith_map] at hh
  have hi := GlobalWeilLaws.classArith_map (MotionArc.id _ i') x
  rw [MotionArc.id_map] at hi
  exact hi.trans hh

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Relative
