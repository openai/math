module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.UVE
public import OAI.NumberTheory.Transcendence.MixedTate.AV.AVUVE
import OAI.NumberTheory.Transcendence.MixedTate.AV.AddMarkers
import OAI.NumberTheory.Transcendence.MixedTate.AV.ExtLift
import OAI.NumberTheory.Transcendence.MixedTate.AV.GeomProof
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageGeometric
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Universal vector extensions of 1-motives

Final reduction to the abelian case.
-/

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence

namespace OneMotive.VecExt

open AGp

variable [ExpTheory] {k : Type} [Field k] {M : OneMotive k}
  {s : (Sp k).pt ℂ} {E F : M.VecExt} {f : E.total ⟶ F.total}

lemma map_lift_eq (hp : f ≫ F.p = E.p)
    (hu : ∀ y, f.pt _ (E.u y) = F.u y) (x : M.Lat s) :
    f.d s (E.lift s x) = F.lift s x :=
  F.eq_lift _ _ (by rw [← LinearMap.comp_apply, ← d_comp,hp,E.d_lift])
    (by rw [← pt_exp,E.exp_lift,pt_ratMap,hu])

lemma Balanced.unique_map (hb : E.Balanced s) {g : E.total ⟶ F.total}
    (hf : f ≫ F.p = E.p ∧ ∀ y, f.pt _ (E.u y) = F.u y)
    (hg : g ≫ F.p = E.p ∧ ∀ y, g.pt _ (E.u y) = F.u y) :
    f = g := by
  have := GeometryTheory.assemblyStep
  exact E.good.d_injective s (LinearMap.ext_on hb.span (by
    rintro _ ⟨x,rfl⟩
    rw [map_lift_eq hf.1 hf.2,map_lift_eq hg.1 hg.2]))

lemma Balanced.isIso_map (hb : E.Balanced s) (hb' : F.Balanced s)
    (hp : f ≫ F.p = E.p) (hu : ∀ y, f.pt _ (E.u y) = F.u y) :
    IsIso f := by
  have ds : Function.Surjective (f.d s) := by
    refine LinearMap.range_eq_top.mp (top_unique ?_)
    rw [← hb'.span, Submodule.span_le]
    rintro _ ⟨x,rfl⟩
    exact ⟨_,map_lift_eq hp hu x⟩
  have di : Function.Injective (f.d s) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [finrank_lie_eq,finrank_lie_eq,hb.dim,hb'.dim])).mpr ds
  have : CharZero k := RingHom.charZero s.toRingHom
  apply Hom.isIso_of_geom f s
  constructor
  · refine (injective_iff_map_eq_zero _).mpr ?_
    intro x hx
    obtain ⟨w,hw,hxw⟩ := E.toVecExt.exists_lift x 0 (by simp [← hp,hx])
    obtain rfl : w = 0 := di (by
      apply F.toVecExt.lift_unique
      · rw [← LinearMap.comp_apply, ← d_comp,hp,hw]
        simp
      · rw [← pt_exp,hxw,hx]
        simp)
    exact hxw.symm.trans (map_zero _)
  · intro x
    obtain ⟨w,rfl⟩ := F.exp_surjective s x
    obtain ⟨v,rfl⟩ := ds w
    exact ⟨_,pt_exp ..⟩

lemma Balanced.transport (hb : E.Balanced s) (i : E.total ≅ F.total)
    (hp : i.hom ≫ F.p = E.p) (hu : ∀ y, i.hom.pt _ (E.u y) = F.u y) :
    F.Balanced s := by
  let l : _ ≃ₗ[ℂ] _ := LinearEquiv.ofLinearMap (i.hom.d s) (i.inv.d s)
    (by rw [← d_comp]; simp)
    (by rw [← d_comp]; simp)
  refine F.balanced_iff.mpr ⟨?_, ?_⟩
  · rw [← finrank_lie_eq _ s, ← l.finrank_eq, finrank_lie_eq, hb.dim]
  · have : Set.range (F.lift s) = l.toLinearMap '' Set.range (E.lift s) := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext fun x => (map_lift_eq hp hu x).symm)
    rw [this,← Submodule.map_span,hb.span]
    simp

lemma balanced_iff_total [Subsingleton M.Y] :
    E.Balanced s ↔ E.total.Balanced s := by
  have : Set.range (Lambda.logLinear E.total E.u s) =
      (E.total.lattice s : Set (E.total.Lie s)) := by
    rw [← (Lambda.incl_surjective E.total E.u s).range_comp]
    exact Subtype.range_coe
  rw [balanced_iff_log,baseChange_iff_finrank_span,AGp.balanced_iff,
    ← (Lambda.inclEquiv _ _ _).finrank_eq,this]

variable [AVUVETheory]

lemma exists_both (M : OneMotive k) (s : (Sp k).pt ℂ) :
    ∃ E : M.VecExt, E.Universal ∧ E.Balanced s := by
  obtain ⟨P,hb,h⟩ := exists_weak M s
  exact ⟨P, fun F => (h F).imp fun _ g => ⟨g, fun _ g' => hb.unique_map g' g⟩, hb⟩

lemma iff_proof (s : (Sp k).pt ℂ) (E : M.VecExt) : E.Universal ↔ E.Balanced s := by
  obtain ⟨P,h,hb⟩ := exists_both M s
  refine ⟨fun he => hb.transport (h.iso he) (h.iso_p he) (h.iso_u he), fun he F => ?_⟩
  obtain ⟨a,hp,hu⟩ := (h E).exists
  have := hb.isIso_map he hp hu
  obtain ⟨b,hp',hu'⟩ := (h F).exists
  refine (existsUnique_of_exists_of_unique ?_ (fun _ _ => he.unique_map))
  refine ⟨inv a ≫ b,?_⟩
  exact ⟨by rw [Category.assoc,hp',← hp,IsIso.inv_hom_id_assoc],fun y => by
      rw [← hu]
      change ((a ≫ inv a ≫ b).pt _) _ = _
      rw [IsIso.hom_inv_id_assoc,hu']⟩

end OneMotive.VecExt

open AGp OneMotive.VecExt

public theorem UVETheory.assemblyStep [ExpTheory] [AVUVETheory] : UVETheory where
  exists_universal h s := by
    obtain ⟨d⟩ := h
    obtain ⟨E,hE,_⟩ := exists_both d.motive s
    exact ⟨_, (OneMotive.universal_iff E).mp hE⟩
  universal_iff h s E := by
    obtain ⟨d⟩ := h
    let F := d.motive.ofVecExt E
    exact (OneMotive.universal_iff F).symm.trans
      ((iff_proof s F).trans balanced_iff_total)
  exists_universal_one M s := (exists_both M s).imp fun _ h => h.1
  universal_one_iff := iff_proof

end OAI.NumberTheory.Transcendence
