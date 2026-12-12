module

public import OAI.NumberTheory.Transcendence.Geo.Affine.WLBoundary
public import OAI.NumberTheory.Transcendence.Geo.Affine.WLSlice
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
import Mathlib.Algebra.CharZero.Infinite
import OAI.NumberTheory.Transcendence.Geo.Betti.RelVanishing
import OAI.NumberTheory.Transcendence.Geo.Betti.PathConnected
import OAI.NumberTheory.Transcendence.Geo.Proj.Pointed
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Resolution.Dimension
import OAI.NumberTheory.Transcendence.Geo.Point.RatPt
import OAI.NumberTheory.Transcendence.Geo.An.Eval
import OAI.NumberTheory.Transcendence.Geo.PD.SNC

/-! # Weak Lefschetz slices via pointed Bertini
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.WeakLefschetz

open Betti SFT Set Scheme.IdealSheafData

variable {K : Type} [Field K] {X : SchFT K}

private lemma lift_point (p : base (Sp K) ⟶ X) (I : X.X.IdealSheafData)
    (h : (X.ratEquiv.symm p).val.support ∈ I.support) :
    ∃ q, q ≫ X.closedImm I = p := by
  have : (X.ratEquiv.symm p).val ∈ range (X.closedImm I).hom.pt := by
    rw [(X.closedImm I).hom.range_pt_support, closedImm_hom, range_subschemeι]
    exact h
  obtain ⟨q,hq⟩ := this
  have w : q.hom ≫ (X.closedImm I).hom = p.hom := congrArg Scheme.pt.hom hq
  refine ⟨⟨q.hom, ?_⟩, Hom.ext w⟩
  rw [← (X.closedImm I).over, ← Category.assoc, w, p.over]

variable [CharZero K]

private lemma compactify [Resolution] (X : SchFT K) [IsQuasiProjective X.π] [Smooth X.π]
    (d : ℕ) (hd : ∀ x, X.π.rdim x = d) :
    ∃ (Z : SchFT K) (j : X ⟶ Z) (κ : Type) (D : κ → Z.X.IdealSheafData),
      IsProjective Z.π ∧ IsOpenImmersion j.hom ∧ Z.π.SNC D ∧
      (∀ z, Z.π.rdim z = d) ∧
      ∀ z, z ∈ range j.hom ↔ ∀ k, z ∉ (D k).support := by
  obtain ⟨M,hM⟩ := Resolution.compactify X.π inferInstance
  have := IsProjective.isProper M.π
  have : IsSFT M.π := {}
  let Z : SchFT K := ⟨_,M.π⟩
  exact ⟨Z,⟨M.j,M.over⟩,_,M.V,hM,M.openImm,M.snc,M.rdim_eq hd,M.range⟩

private lemma once [Resolution] (wl : Boundary)
    (X : SchFT K) [IsQuasiProjective X.π] [Smooth X.π]
    (d : ℕ) (hd : ∀ x, X.π.rdim x = d) (hd0 : 0 < d)
    {ι : Type} [Finite ι] (p : ι → (base (Sp K) ⟶ X)) :
    ∃ (Y : SchFT K) (f : Y ⟶ X) (q : ι → (base (Sp K) ⟶ Y)),
      IsClosedImmersion f.hom ∧ (∀ i, q i ≫ f = p i) ∧
      Smooth Y.π ∧ (∀ y, Y.π.rdim y = d-1) ∧
      ∀ (s : K →+* ℂ) (n : ℤ), n < d →
        Subsingleton (relCohom ℚ (f.an (Sp.pt s)) n) := by
  obtain ⟨Z,j,κ,D,hZ,op,h,dim,r⟩ := compactify X d hd
  let x := fun i => (j.pt (X.ratEquiv.symm (p i))).val
  have b₁ (z) (hz : z ∈ range x) : Z.π.pt z = Sp.pt (.id K) := by
    obtain ⟨i,rfl⟩ := hz
    exact (j.pt (X.ratEquiv.symm (p i))).property
  have b₂ (z) (hz : z ∈ range x) :
      Nat.card (Scheme.Hom.active z.support D) < Z.π.rdim z.support := by
    obtain ⟨i,rfl⟩ := hz
    have hx := (r (x i).support).mp ⟨_,rfl⟩
    have : IsEmpty (Scheme.Hom.active (x i).support D) := ⟨fun k => hx k k.2⟩
    simpa [dim] using hd0
  obtain ⟨I,sn,supp,aff⟩ := h.bertini_pointed (finite_range x) b₁ b₂
  choose q hq using fun i => lift_point (p i) (I.comap j.hom) (by
    rw [support_comap]; exact supp (x i) ⟨i,rfl⟩)
  have hx := j.snc_comap sn
  refine ⟨_, X.closedImm _, q, inferInstance, hq, (snc_closedSub hx none).smooth,
    pureDim_closedSub hx none hd, fun s => ?_⟩
  have := IsProjective.isProper Z.π
  refine wl s sn none aff d dim j ?_
  intro z
  simp [r, Option.forall]


theorem StrongSlice.assemblyStep : Resolution → Boundary → StrongSlice := by
  intro _ wl K _ _ X _ _ d
  induction d using Nat.strong_induction_on generalizing X with
  | _ d ih =>
    intro hd ι _ p m hm
    rcases hm.eq_or_lt with rfl|hlt
    · refine ⟨X, 𝟙 _, p, inferInstance, fun _ => Category.comp_id _, inferInstance, hd,
        fun s n _ => ?_⟩
      rw [relCohom_zero_iff (sub_add_cancel n 1)]
      simp [Function.surjective_id, Function.injective_id]
    obtain ⟨Y,f,q,hf,hq,sm,dim,hv⟩ := once wl X d hd (by omega) p
    have : IsQuasiProjective f.hom := .of_isImmersion _
    have : IsQuasiProjective Y.π := by rw [← f.over]; infer_instance
    obtain ⟨Z,g,q',hg,hq',sm',dim',hv'⟩ :=
      ih (d-1) (by omega) Y dim q m (by omega)
    refine ⟨Z, g ≫ f, q', by rw [comp_hom]; infer_instance, fun i => by rw [← Category.assoc, hq', hq],
      sm',dim', fun s n hn => ?_⟩
    obtain ⟨sf,jf⟩ := (relCohom_zero_iff (sub_add_cancel n 1)).mp (hv s n (by omega))
    obtain ⟨sg,jg⟩ := (relCohom_zero_iff (sub_add_cancel n 1)).mp (hv' s n hn)
    rw [relCohom_zero_iff (sub_add_cancel n 1)]
    simp only [comp_an,pullH_comp]
    exact ⟨sg.comp sf, jg.comp jf⟩

theorem Slice.assemblyStep : StrongSlice → Slice := by
  intro wl K _ s X _ _ pc d hd ι _ p m hm hmd
  have : CharZero K := s.charZero
  have : IsQuasiProjective X.π := .of_affine _
  obtain ⟨Y,f,q,hf,hq,sm,dim,hv⟩ := wl X d hd p m hmd
  have hinj (i) (hi : i ≤ (m:ℤ)) :=
    ((relCohom_zero_iff (sub_add_cancel i 1)).mp (hv s i hi)).2
  refine ⟨Y,f,q,hf,hq,sm,dim,isAffine_of_isAffineHom f.hom,?_,hinj⟩
  exact (pathConnectedSpace_iff_of_bijective_pull (f.an (Sp.pt s)) (A := ℚ)
    ⟨hinj 0 (by omega), ((relCohom_zero_iff rfl).mp (hv s _ (by omega))).1⟩).mpr pc

end OAI.NumberTheory.Transcendence.WeakLefschetz
