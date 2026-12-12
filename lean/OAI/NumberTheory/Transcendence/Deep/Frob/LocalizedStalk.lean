module

public import OAI.NumberTheory.Transcendence.Deep.Frob.Localized
public import OAI.NumberTheory.Transcendence.Geo.Scheme.Stalk
import OAI.NumberTheory.Transcendence.Geo.Point.Local

/-! # Local rings on scheme fiber products -/

@[expose] public section
noncomputable section

open CategoryTheory
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace CategoryTheory.IsPullback

variable {X Y S P : Scheme.{u}}
variable {i : P ⟶ X} {j : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}

private lemma pt' (f : X ⟶ S) (x : X) (s : S) (h : f x = s) :
    f.pt (X.ptOs x) = (S.ptOs s).map (f.mapOs' x s h) := by
  subst s
  exact pt_ptOs f x

/-- Local rings on a pullback are localizations of tensor products. -/
lemma localizedPushout_mapOs' (h : IsPullback i j f g)
    (p : P) (x : X) (y : Y) (s : S)
    (hx : i p = x) (hy : j p = y) (hf : f x = s) (hg : g y = s) :
    RingHom.LocalizedPushout (f.mapOs' x s hf) (g.mapOs' y s hg)
      (i.mapOs' p x hx) (j.mapOs' p y hy) := by
  apply RingHom.LocalizedPushout.of_liftLocal
  · rw [← Hom.comp_mapOs', ← Hom.comp_mapOs']
    congr 1
    exact h.w
  · intro T _ q _ a b e ha hb
    have := q.domain_nontrivial
    have : IsLocalRing T := IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add (by
      intro r s hrs
      rw [← isUnit_map_iff q, ← isUnit_map_iff q s]
      apply IsLocalRing.isUnit_or_isUnit_of_isUnit_add
      rw [← map_add]
      exact hrs.map q)
    have e' : f.pt ((X.ptOs x).map a) = g.pt ((Y.ptOs y).map b) := by
      rw [pt.pt_map, pt.pt_map, pt' _ _ _ hf, pt' _ _ _ hg, pt.map_map, pt.map_map, e]
    obtain ⟨l₀, hi₀, hj₀⟩ := h.exists_lift _ _ (congrArg pt.hom e')
    let l : P.pt T := ⟨l₀⟩
    have hi : i.pt l = (X.ptOs x).map a := pt.ext hi₀
    have hj : j.pt l = (Y.ptOs y).map b := pt.ext hj₀
    have el : l.map q = P.ptOs p := by
      have H₁ : i.pt (l.map q) = i.pt (P.ptOs p) := by
        rw [pt.pt_map, hi, pt.map_map, ha, pt' _ _ _ hx]
      have H₂ : j.pt (l.map q) = j.pt (P.ptOs p) := by
        rw [pt.pt_map, hj, pt.map_map, hb, pt' _ _ _ hy]
      exact pt.ext (h.hom_ext (congrArg pt.hom H₁) (congrArg pt.hom H₂))
    have hs : l.support = p := by rw [← pt.support_map l q, el, pt.support_ptOs]
    refine ⟨l.evalOs' p hs, ptOs_map_injective p ?_, ptOs_map_injective x ?_,
      ptOs_map_injective y ?_⟩
    · rw [← pt.map_map, pt.ptOs_map_evalOs', el, pt.map_id]
    · rw [← pt.map_map, ← pt', ← pt.pt_map, pt.ptOs_map_evalOs', hi]
    · rw [← pt.map_map, ← pt', ← pt.pt_map, pt.ptOs_map_evalOs', hj]

lemma localizedPushout_mapOs (h : IsPullback i j f g) (p : P) :
    RingHom.LocalizedPushout (f.mapOs (i p))
      (g.mapOs' (j p) (f (i p)) (congrArg (fun k : P ⟶ S => k p) h.w.symm))
      (i.mapOs p) (j.mapOs p) :=
  h.localizedPushout_mapOs' p _ _ _ rfl rfl rfl _

end CategoryTheory.IsPullback
