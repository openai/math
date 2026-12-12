module

public import OAI.NumberTheory.Transcendence.Geo.Topos.AbShift
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodExact

/-!
# Cohomology long exact sequence for abelian sheaves

`AbSh.ShortExact.connOn`, `conn`, `lesOn`, `les`.
Boundary takes the differential of a lift, with positive sign.
It is unchanged under the `AbShift` identification for other
single-degree placements.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.AbSh
open Function

variable {S : Site} {T : Site}
variable {K : Type*} [Ring K] {i j : ℤ}
variable {U : Sh S} {V : Sh T} {U' : Sh S}
variable {A : AbSh S} {B : AbSh S} {C : AbSh S}
variable {f : A.Hom B} {g : B.Hom C}

namespace ShortExact

variable (s : ShortExact f g)

def connOn (U : Sh S) ⦃i j : ℤ⦄ (h : i + 1 = j) : C.HOn U i →+ A.HOn U j :=
  ((s.single 0).onCochains U).δ h

def conn ⦃i j : ℤ⦄ (h : i + 1 = j) : C.H i →+ A.H j :=
  s.connOn _ h

lemma lesOn (U : Sh S) : Cx.LES (f.HOn U) (g.HOn U) (s.connOn U) :=
  ((s.single 0).onCochains U).les

lemma les : Cx.LES f.H g.H s.conn := s.lesOn _

section
variable [A.Scalar K] [B.Scalar K] [C.Scalar K]
variable (hf : f.Linear K) (hg : g.Linear K)
include hf hg

lemma connOn_smul (U : Sh S) (h : i + 1 = j) (r : K) (x) :
    s.connOn U h (r • x) = r • s.connOn U h x :=
  ((s.single 0).onCochains U).δ_smul
    ((hf.single 0).onCochains U) ((hg.single 0).onCochains U) h r x

lemma conn_smul (h : i + 1 = j) (r : K) (x) :
    s.conn h (r • x) = r • s.conn h x :=
  s.connOn_smul hf hg _ h r x

def connOnLinear (U : Sh S) (h : i + 1 = j) : C.HOn U i →ₗ[K] A.HOn U j :=
  ⟨s.connOn U h, s.connOn_smul hf hg U h⟩

def connLinear (h : i + 1 = j) : C.H i →ₗ[K] A.H j :=
  ⟨s.conn h, s.conn_smul hf hg h⟩

@[simp] lemma connOnLinear_apply (U : Sh S) (h : i + 1 = j) (x) :
    s.connOnLinear hf hg U h x = s.connOn U h x := rfl

@[simp] lemma connLinear_apply (h : i + 1 = j) (x) :
    s.connLinear hf hg h x = s.conn h x := rfl

end

/-! ## Naturality -/

lemma mapsRes (l : U'.Hom U) :
    (s.lesOn U).Maps (s.lesOn U') (A.resH l) (B.resH l) (C.resH l) :=
  ((s.single 0).onCochains U).maps ((s.single 0).onCochains U')
    _ _ _ ((f.single 0).onCochains_res l) ((g.single 0).onCochains_res l)

lemma connOn_res (l : U'.Hom U) (h : i + 1 = j) (x) :
    s.connOn U' h (C.resH l i x) = A.resH l j (s.connOn U h x) :=
  DFunLike.congr_fun ((s.mapsRes l).comm_δ h) x

section
variable {A' : AbSh S} {B' : AbSh S} {C' : AbSh S}
variable {f' : A'.Hom B'} {g' : B'.Hom C'} (s' : ShortExact f' g')
variable (a : A.Hom A') (b : B.Hom B') (c : C.Hom C')
variable (hf : f'.comp a = b.comp f) (hg : g'.comp b = c.comp g)

private lemma hom_sq (hf : f'.comp a = b.comp f) (U : Sh S) :
    ((f'.single 0).onCochains U).comp ((a.single 0).onCochains U) =
      ((b.single 0).onCochains U).comp ((f.single 0).onCochains U) := by
  rw [← CxSh.Hom.onCochains_comp, ← CxSh.Hom.onCochains_comp,
    ← Hom.single_comp, ← Hom.single_comp, hf]

include hf hg

lemma mapsOn (U : Sh S) :
    (s.lesOn U).Maps (s'.lesOn U) (a.HOn U) (b.HOn U) (c.HOn U) :=
  ((s.single 0).onCochains U).maps ((s'.single 0).onCochains U)
    _ _ _ (hom_sq _ _ hf U) (hom_sq _ _ hg U)

lemma maps : s.les.Maps s'.les a.H b.H c.H :=
  s.mapsOn s' a b c hf hg _

lemma connOn_natural (U : Sh S) (h : i + 1 = j) (x) :
    s'.connOn U h (c.HOn U i x) = a.HOn U j (s.connOn U h x) :=
  DFunLike.congr_fun ((s.mapsOn s' a b c hf hg U).comm_δ h) x

lemma conn_natural (h : i + 1 = j) (x) :
    s'.conn h (c.H i x) = a.H j (s.conn h x) :=
  s.connOn_natural s' a b c hf hg _ h x

end

section
variable {A' : AbSh T} {B' : AbSh T} {C' : AbSh T}
variable {f' : A'.Hom B'} {g' : B'.Hom C'} (s' : ShortExact f' g')
variable (a : A.Arrow A') (b : B.Arrow B') (c : C.Arrow C')
variable (hf : f'.arrow.comp a = b.comp f.arrow)
variable (hg : g'.arrow.comp b = c.comp g.arrow)
variable (k : Sh.Piece a.base U V) (l : Sh.Piece b.base U V) (m : Sh.Piece c.base U V)
variable (hkl : ∀ p (e : a.base p = b.base p) x, e ▸ k.app p x = l.app p x)
variable (hlm : ∀ p (e : b.base p = c.base p) x, e ▸ l.app p x = m.app p x)

include hf hkl

private lemma arrow_sq :
    ((f'.single 0).onCochains V).comp ((a.single 0).onCochains k) =
      ((b.single 0).onCochains l).comp ((f.single 0).onCochains U) := by
  rw [← CxSh.Hom.onCochains_arrow, ← CxSh.Hom.onCochains_arrow,
    ← CxSh.Arrow.onCochains_comp, ← CxSh.Arrow.onCochains_comp]
  exact CxSh.Arrow.onCochains_congr (congrArg (Arrow.single 0) hf) hkl

include hg hlm

lemma mapsArrowOn :
    (s.lesOn U).Maps (s'.lesOn V) (a.HOn k) (b.HOn l) (c.HOn m) :=
  ((s.single 0).onCochains U).maps ((s'.single 0).onCochains V)
    _ _ _ (arrow_sq _ _ hf k l hkl) (arrow_sq _ _ hg l m hlm)

lemma connOn_arrow (h : i + 1 = j) (x) :
    s'.connOn V h (c.HOn m i x) = a.HOn k j (s.connOn U h x) :=
  DFunLike.congr_fun ((s.mapsArrowOn s' a b c hf hg k l m hkl hlm).comm_δ h) x

omit hkl hlm

lemma mapsArrow : s.les.Maps s'.les a.H b.H c.H :=
  s.mapsArrowOn s' a b c hf hg (.unit _ _) (.unit _ _) (.unit _ _)
    (fun _ _ _ => Unit.ext _ _) (fun _ _ _ => Unit.ext _ _)

lemma conn_arrow (h : i + 1 = j) (x) :
    s'.conn h (c.H i x) = a.H j (s.conn h x) :=
  DFunLike.congr_fun ((s.mapsArrow s' a b c hf hg).comm_δ h) x

end

/-! ## Single shifts -/

lemma shiftEquivOn_δ (U : Sh S) {i' j' m : ℤ} (h : i + 1 = j) (h' : i' + 1 = j')
    (e : i + m = i') (e' : j + m = j') (x) :
    A.shiftEquivOn U e' (((s.single m).onCochains U).δ h' x) =
      s.connOn U h (C.shiftEquivOn U e x) := by
  obtain ⟨y,t,hyt,rfl⟩ := ((s.single m).onCochains U).lift_class h' x
  have h0 :
      ((f.single 0).onCochains U).f j ((A.asSingle m).shiftEntry U e' t) =
        ((B.single 0).cochains U).d h ((B.asSingle m).shiftEntry U e y) := by
    rw [← (A.asSingle m).shiftEntry_hom _ _ _ (asSingle_hom f m), hyt,
      (B.asSingle m).shiftEntry_d e h]
  rw [((s.single m).onCochains U).δ_cl h' hyt,
    shiftEquivOn_cl _ (((s.single m).onCochains U).cycle_of_lift h' hyt),
    shiftEquivOn_cl _ (((s.single m).onCochains U).cycle_g_of_lift h' hyt),
    (B.asSingle m).shiftEntry_hom _ _ _ (asSingle_hom g m),
    connOn, ((s.single 0).onCochains U).δ_cl h h0]

lemma shiftEquiv_δ {i' j' m : ℤ} (h : i + 1 = j) (h' : i' + 1 = j')
    (e : i + m = i') (e' : j + m = j') (x) :
    A.shiftEquiv e' ((s.single m).rg.δ h' x) =
      s.conn h (C.shiftEquiv e x) :=
  s.shiftEquivOn_δ _ h h' e e' x

/-! ## Acyclicity -/

include s

lemma acyclicOn_mid (hA : A.AcyclicOn U) (hC : C.AcyclicOn U) : B.AcyclicOn U :=
  fun i hi => Cx.zero_of_exact_zero ((s.lesOn U).mid i) (hA i hi) (hC i hi)

lemma acyclicOn_right (hA : A.AcyclicOn U) (hB : B.AcyclicOn U) : C.AcyclicOn U :=
  fun i hi => Cx.zero_of_exact_zero ((s.lesOn U).right rfl) (hB i hi) (hA (i+1) (by omega))

lemma acyclic_mid (hA : A.Acyclic) (hC : C.Acyclic) : B.Acyclic :=
  s.acyclicOn_mid hA hC

lemma acyclic_right (hA : A.Acyclic) (hB : B.Acyclic) : C.Acyclic :=
  s.acyclicOn_right hA hB

lemma surjective_HOn_of_acyclicOn (hA : A.AcyclicOn U) (i : ℤ) :
    Surjective (g.HOn U i) := by
  by_cases hi : i < 0
  · exact fun _ => ⟨0,(C.HOn_neg U hi).allEq ..⟩
  · exact Cx.surj_of_exact_zero ((s.lesOn U).right rfl) (hA _ (by omega))

lemma surjective_onSection_of_acyclicOn (hA : A.AcyclicOn U) :
    Surjective (g.onSection U) := by
  intro t
  obtain ⟨y,e⟩ := s.surjective_HOn_of_acyclicOn hA 0 (C.hZeroOn U t)
  obtain ⟨u,rfl⟩ := (B.hZeroOn U).surjective y
  exact ⟨u,(C.hZeroOn U).injective (by rwa [← g.HOn_hZeroOn])⟩

lemma acyclicOn_left (hB : B.AcyclicOn U) (hC : C.AcyclicOn U)
    (hs : Surjective (g.onSection U)) :
    A.AcyclicOn U := by
  intro i hi
  suffices hf : Injective (f.HOn U i) from
    letI := hB i hi
    hf.subsingleton
  by_cases h : i = 1
  · subst i
    rw [injective_iff_map_eq_zero]
    intro x hx
    have e : (0 : ℤ) + 1 = 1 := rfl
    obtain ⟨y,rfl⟩ := ((s.lesOn U).left e x).mp hx
    obtain ⟨t,rfl⟩ := (C.hZeroOn U).surjective y
    obtain ⟨u,rfl⟩ := hs t
    exact ((s.lesOn U).right e _).mpr ⟨_,g.HOn_hZeroOn U u⟩
  · exact Cx.inj_of_exact_zero ((s.lesOn U).left (sub_add_cancel i 1)) (hC _ (by omega))

end ShortExact

/-! ## Isomorphisms -/

lemma Hom.bijective_HOn (f : A.Hom B) (U : Sh S)
    (h : ∀ p, U p → Bijective (f.app p)) (i : ℤ) :
    Bijective (f.HOn U i) :=
  (f.single 0).qiso_onCochains U (fun p x => Cx.Hom.qiso_of_bijective _ fun j =>
    ⟨Cx.single.map_f_injective 0 j _ (h p x).1, Cx.single.map_f_surjective 0 j _ (h p x).2⟩) i

lemma Hom.bijective_H (f : A.Hom B) (h : ∀ p, Bijective (f.app p)) (i : ℤ) :
    Bijective (f.H i) :=
  f.bijective_HOn _ (fun p _ => h p) i

lemma acyclicOn_iff_of_bijective (f : A.Hom B)
    (h : ∀ p, U p → Bijective (f.app p)) :
    A.AcyclicOn U ↔ B.AcyclicOn U := by
  constructor
  · intro ha i hi; have := ha i hi
    exact (f.bijective_HOn U h i).2.subsingleton
  · intro hb i hi; have := hb i hi
    exact (f.bijective_HOn U h i).1.subsingleton

lemma acyclic_iff_of_bijective (f : A.Hom B)
    (h : ∀ p, Bijective (f.app p)) :
    A.Acyclic ↔ B.Acyclic :=
  acyclicOn_iff_of_bijective f (fun p _ => h p)

/-! ## Low connecting homomorphism -/

/-- Class in degree one (used when `δ1 z = 0`). -/
def clLow (A : AbSh S) (z : A.D1) : A.H 1 :=
  (A.single 0).Rsections.cl (((A.asSingle 0).low1 (i := 1) rfl).symm z)

private lemma cycle_low1_symm {z : A.D1} (hz : A.δ1 z = 0) :
    (A.single 0).Rsections.Cycle (((A.asSingle 0).low1 (i := 1) rfl).symm z) := by
  rw [(A.asSingle 0).cycle_iff_low1 (i := 1) rfl, AddEquiv.apply_symm_apply]
  exact hz

lemma clLow_surj (x : A.H 1) :
    ∃ z : A.D1, A.δ1 z = 0 ∧ A.clLow z = x := by
  obtain ⟨x,hx,rfl⟩ := Cx.cl_surj x
  exact ⟨_,((A.asSingle 0).cycle_iff_low1 (i := 1) rfl _).mp hx,
    by rw [clLow, AddEquiv.symm_apply_apply]⟩

lemma clLow_add {z z' : A.D1} (hz : A.δ1 z = 0) (hz' : A.δ1 z' = 0) :
    A.clLow (z + z') = A.clLow z + A.clLow z' := by
  rw [clLow, map_add]
  exact Cx.cl_add (cycle_low1_symm hz) (cycle_low1_symm hz')

lemma clLow_eq_zero {z : A.D1} (hz : A.δ1 z = 0) :
    A.clLow z = 0 ↔ ∃ t, A.δ0 t = z := by
  let e : (0 : ℤ) + 1 = 1 := rfl
  rw [clLow, Cx.cl_eq_zero (cycle_low1_symm hz), Cx.bdry_iff e]
  constructor
  · rintro ⟨t,h⟩
    exact ⟨(A.asSingle 0).low0 t,by
      rw [← (A.asSingle 0).low1_d e, h, AddEquiv.apply_symm_apply]⟩
  · rintro ⟨t,rfl⟩
    obtain ⟨t,rfl⟩ := (A.asSingle 0).low0.surjective t
    exact ⟨t,by rw [← (A.asSingle 0).low1_d e, AddEquiv.symm_apply_apply]⟩

lemma Arrow.H_clLow {D : AbSh T} (u : A.Arrow D) {z : A.D1} (hz : A.δ1 z = 0) :
    u.H 1 (A.clLow z) = D.clLow (u.d1 z) := by
  change (u.single 0).rg.H 1 _ = _
  rw [clLow, Cx.Hom.H_cl _ (cycle_low1_symm hz), clLow]
  refine congrArg _ (((D.asSingle 0).low1 (i := 1) rfl).injective ?_)
  rw [(A.asSingle 0).low1_arrow _ _ _ (asSingle_arrow u 0),
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

lemma Hom.H_clLow (f : A.Hom B) {z : A.D1} (hz : A.δ1 z = 0) :
    f.H 1 (A.clLow z) = B.clLow (f.d1 z) := by
  rw [← arrow_H, Arrow.H_clLow _ hz, arrow_d1]

attribute [local implicit_reducible] Sh.const

lemma hZero_eq_cl_low0 (A : AbSh S) (t : A.Sections) :
    A.hZero t =
      (A.single 0).Rsections.cl ((A.asSingle 0).low0.symm (fun p => t p ())) := by
  rw [hZero, hZeroOn, sectionEquivOn_apply]
  refine congrArg _ ((A.asSingle 0).low0.injective ?_)
  rw [AddEquiv.apply_symm_apply, CxSh.AsSingle.low0_apply, CxSh.AsSingle.col_into, read0_aug]
  rfl

lemma ShortExact.conn_connecting (s : ShortExact f g)
    (t : C.Sections) (z : A.D1) (h : f.Connecting g (fun p => t p ()) z) :
    s.conn (j := 1) rfl (C.hZero t) = A.clLow z := by
  let e : (0 : ℤ) + 1 = 1 := rfl
  obtain ⟨y,hy,hz⟩ := h
  obtain ⟨y,rfl⟩ := (B.asSingle 0).low0.surjective y
  obtain ⟨x,rfl⟩ := ((A.asSingle 0).low1 e).surjective z
  have hx : (f.single 0).rg.f 1 x = (B.single 0).Rsections.d e y := by
    apply ((B.asSingle 0).low1 e).injective
    rw [(A.asSingle 0).low1_hom _ _ _ (asSingle_hom f 0), CxSh.AsSingle.low1_d, hz]
  rw [clLow, AddEquiv.symm_apply_apply, hZero_eq_cl_low0, ← hy,
    ← (B.asSingle 0).low0_hom _ _ _ (asSingle_hom g 0), AddEquiv.symm_apply_apply]
  exact (s.single 0).rg.δ_cl e hx

end OAI.NumberTheory.Transcendence.AbSh
