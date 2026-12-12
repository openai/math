module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.System
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.GeometricPoint
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Bass
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Tau
public import OAI.NumberTheory.Transcendence.Geo.Cx.ConeFiber

/-! K is affine-local; GL telescope comparison on DA probes. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK

open CategoryTheory AlgebraicGeometry Opposite
open DAgm Cx KTheory

variable {k : Type} [Field k] (S : System k) (M : RingKModel)

lemma System.etProbe [CharZero k] (A) : EtProbe (S.probe A).rings := by
  intro P h
  change (S.probe A).Null (globalize k P)
  refine S.etale ?_ _
  intro X i x p
  obtain ⟨Y,f,q,e,w,t⟩ := h.globalize_near X p i x
  exact ⟨Y,f,q,1,e,w,one_ne_zero, by rwa [one_smul]⟩

lemma System.tau [CharZero k] (A) : (S.probe A).rings.Weq M.traceGL :=
  (S.etProbe A).weq (traceGL_etIso M)

namespace Theory

open BG (Aff)

lemma gal (p : BG.GalCover k) :
    Cell.GalExact (Theory k M) p.f.sp (fun i => (p.σ i).sp) := by
  intro i
  let u (A : Aff k) :
      ((Theory k M).obj (op A.sp)).H i →+ (M.obj A.R).H i := (atAff _ _).hom.H i
  have bij (A) : Function.Bijective (u A) := iso_qiso (atAff _ _) i
  have nat {A B : Aff k} (f : A ⟶ B) (x) :
      u B (((Theory k M).map f.sp.op).H i x) = (M.map f.hom).H i (u A x) := by
    unfold u
    rw [← AddMonoidHom.comp_apply, ← comp_H, atAff_nat, comp_H]; rfl
  obtain ⟨inj,norm⟩ := M.gal p.gal i
  constructor
  · exact fun x y h => (bij _).1 (inj (by rw [← nat, ← nat, h]))
  · intro y
    obtain ⟨x,e⟩ := norm (u _ y)
    obtain ⟨x,rfl⟩ := (bij _).2 x
    exact ⟨x, (bij _).1 (by simp only [nat, map_sum, e])⟩

lemma nis (p : BG.Patch k) :
    IsCart ((Theory k M).map p.i.sp.op) ((Theory k M).map p.f.sp.op)
      ((Theory k M).map p.g.sp.op) ((Theory k M).map p.j.sp.op) := by
  have e : M.map p.i.hom ≫ M.map p.g.hom = M.map p.f.hom ≫ M.map p.j.hom := by
    rw [← M.map_comp, ← M.map_comp, ← Aff.comp_hom, ← Aff.comp_hom, p.sq]
  have e' : (Theory k M).map p.i.sp.op ≫ (Theory k M).map p.g.sp.op =
      (Theory k M).map p.f.sp.op ≫ (Theory k M).map p.j.sp.op := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, p.sp_sq]
  have h (A : Aff k) := iso_qiso (atAff M.K A)
  refine (isCart_iff_of_cube _ _ _ _ (atAff_nat _) (atAff_nat _) (atAff_nat _) (atAff_nat _)
    e' e (h _) (h _) (h _) (h _)).mpr ⟨e, (cone_map_iff_fiber_map ..).mp ?_⟩
  exact M.nis p.A.sm p.nis

end Theory

theorem affineLocal : IsAffineLocal (Theory k M) where
  rat _ := hasRatH_of_module ℚ _
  empty A _ := (iso_qiso (atAff _ _)).acyclic_iff.mpr (M.empty A.R)
  nis := Theory.nis M
  gal := Theory.gal M
  line A := by
    have : IsAffine A.sp.X := inferInstanceAs (IsAffine (Sp A.R))
    exact Plus.line_qiso M A.sp

theorem System.k_iso {A : Cell (SmFT k)} (h : A.AllAffine) (i) :
    Function.Bijective (S.cl A (Theory k M) i) :=
  S.local_bijective (affineLocal M) h i

end OAI.NumberTheory.Transcendence.MixedTate.DAK
