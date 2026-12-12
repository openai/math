module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkTie
public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Hcell
public import OAI.NumberTheory.Transcendence.Geo.Topos.PushDiagram

/-!
# Reading a tie through an intermediate site

A coefficient arrow F : A → B lies over a composite site map
X → T → S. A class on S is tied to a constant-coefficient
class over a "center" U → S. We want to compute the image in
B-cohomology: it turns out again to come from a constant-coefficient
class, this time on T. The test is

* cohomology on T with coefficients in the (naive) pushforward from X
  is detected on a "special fiber" V → T;
* V maps to U, and proposed class restricts correctly there;
* tie modulus maps to zero.

This allows us to apply proper base change without studying X over V.

Everything here works with diagrams and cell cohomology.
-/

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

attribute [local irreducible] CxSh.god CxSh.Arrow.rg

variable {J : Type*} [Category* J] {W : Cell J} {i : ℤ}
variable {S : Sites J} {U : Sites J} {T : Sites J} {V : Sites J} {X : Sites J}
variable {R : Type*} [CommRing R] {D : Type*} [CommRing D] {K : Type*} [CommRing K]
variable {g : U.Map S} {z : U.hcellZ W i} {t : R}

namespace Tied

variable {A : Coeffs S} [A.Scalar R] {e : A.UnitMark} {x : A.hcell W i}
variable {B : Coeffs T} [B.Scalar D] {σ : R →+* D}

open Coeffs

lemma over (h : Tied g e t z x) (u : A.Arrow B) (d : (T.constants K).Hom B)
    (q : T.Map U) (hu : u.base = g.comp q)
    (hc : u.comp e.arrow =
      d.arrow.comp (Arrow.const u.base (Cx.single.map 0 (Int.castAddHom K))))
    (hs : u.Semilinear σ) (ht : σ t = 0) :
    u.hcell W i x = d.arrow.hcell W i (q.contra W i (Int.castAddHom K) z) := by
  have ha : u.Aligned e (d.comp (Hom.const T (Cx.single.map 0 (Int.castAddHom K)))) := by
    unfold Arrow.Aligned
    rw [hc, Hom.comp_arrow, Hom.const_arrow, Arrow.comp_assoc, ← Arrow.const_comp,
      Sites.Map.comp_id, Cx.Hom.comp_id]
  have hk := h.specialize u q hu ha hs
  rw [hk.eq_of (by rw [ht]; exact zero_smul _), ← Hom.hcell_arrow, ← Sites.Map.restrict_int]
  rw [Hom.comp_arrow, Hom.const_arrow]
  rw [Arrow.hcell_comp, AddMonoidHom.comp_apply, ← Sites.Map.contra,
    Sites.Map.contra_restrict, Sites.Map.comp_id]

lemma via (h : Tied g e t z x) (u : A.Arrow B) (d : (T.constants K).Hom B)
    (k : V.Map T) (q : V.Map U) (hu : u.base.comp k = g.comp q)
    (hc : u.comp e.arrow =
      d.arrow.comp (Arrow.const u.base (Cx.single.map 0 (Int.castAddHom K))))
    (hs : u.Semilinear σ) (ht : σ t = 0)
    (hi : Function.Injective ((k.pullArrow B).hcell W i)) (y : T.H W K i)
    (hy : k.restrict W K i y = q.contra W i (Int.castAddHom K) z) :
    u.hcell W i x = d.arrow.hcell W i y := by
  obtain ⟨d', he⟩ : ∃ d' : (V.constants K).Hom (k.pullCoeffs B),
      d'.arrow.comp (Arrow.const k (.id _)) = (k.pullArrow B).comp d.arrow :=
    ⟨_,(Arrow.isPull_const_id k _).descend_comp _ (by simp)⟩
  have hc' : ((k.pullArrow B).comp u).comp e.arrow =
      d'.arrow.comp (Arrow.const (u.base.comp k) (Cx.single.map 0 (Int.castAddHom K))) := by
    rw [Arrow.comp_assoc, hc, ← Arrow.comp_assoc, ← he,
      Arrow.comp_assoc, ← Arrow.const_comp, Cx.Hom.id_comp]
  apply hi
  rw [← AddMonoidHom.comp_apply, ← Arrow.hcell_comp,
    over h ((k.pullArrow B).comp u) d' q hu hc' ((k.linear_pullArrow B).semi.comp hs) ht, ← hy]
  exact Arrow.hcell_square he W i y

end Tied

variable {A : CDGACoeffs S} {B : CDGACoeffs X} [A.cx.Scalar R] [B.cx.Scalar D] {σ : R →+* D}

open Coeffs

public theorem tie_through {x} (h : A.tied g t z x) (u : A.Arrow B) (d : B.ConstMap K)
    (a : T.Map S) (r : X.Map T) (hu : u.base = a.comp r) (hs : u.cx.Semilinear σ) (ht : σ t = 0)
    (k : V.Map T) (q : V.Map U) (hc : a.comp k = g.comp q)
    (hi : Function.Injective ((k.pullArrow (r.pushCoeffs B.cx)).hcell W i))
    (y : T.H W K i) (hy : k.restrict W K i y = q.contra W i (Int.castAddHom K) z) :
    u.hcell W i x = d.hcell W i (r.restrict W K i y) := by
  let w := r.intoPush a u.cx hu
  have ew : (r.counitCoeffs B.cx).comp w = u.cx := r.counit_intoPush ..
  obtain ⟨b, eb⟩ : ∃ b : (T.constants K).Hom (r.pushCoeffs B.cx),
      (r.counitCoeffs B.cx).comp b.arrow =
        d.single.arrow.comp (Arrow.const r (.id _)) :=
    ⟨_,r.counit_liftPush _ (by simp)⟩
  have ha : w.comp A.unitMark.arrow =
      b.arrow.comp (Arrow.const a (Cx.single.map 0 (Int.castAddHom K))) := by
    have hcast : (default : A.ConstMap ℤ).Maps d (Int.castRingHom K) u :=
      Subsingleton.elim ..
    apply r.intoPush_ext
    · simp [w]
      exact r.intoPush_base a u.cx hu
    · rw [← Arrow.comp_assoc, ew, ← Arrow.comp_assoc, eb, Arrow.comp_assoc, ← Arrow.const_comp,
        Cx.Hom.id_comp, ← hu]
      exact hcast.single
  have hw : w.Semilinear σ := r.semilinear_of_counit (by rwa [ew])
  rw [CDGACoeffs.Arrow.hcell, ← ew, Arrow.hcell_comp, AddMonoidHom.comp_apply,
    Tied.via h w b k q hc ha hw ht hi y hy, CDGACoeffs.ConstMap.hcell,
    ← Hom.hcell_arrow d.single]
  exact Arrow.hcell_square eb W i y

end OAI.NumberTheory.Transcendence.MumfordTate.M
