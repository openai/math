module

public import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
public import OAI.NumberTheory.Transcendence.Modularity.EC.Iso

/-! # A monomorphism is given by a Weierstrass change of variables -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Modularity.EC

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {E F : EC R}

lemma Pt.aff_of_fields (P : E.Pt)
    (h : ∀ {K : Type} [Field K] (i : R →+* K), P.map i ≠ 0) : P.IsAff := by
  change ⊤ ≤ P.val.hom ⁻¹ᵁ PSpace.chart 2
  intro x _
  obtain ⟨i,hi⟩ := Sp.ptEquiv.symm.surjective ((Sp R).ptRes x)
  have e := congrArg Scheme.pt.support hi
  rw [Scheme.pt.support_ptRes] at e
  rw [← e]
  exact PSpace.inChart_iff.mp (show (P.map i).IsAff from isAff_iff.mpr (h _))

namespace Hom

variable (f : E.Hom F) [hf : Mono f.mor.hom]

lemma act_injective (i : R →+* S) : Function.Injective (f.act i) :=
  fun _ _ h => E.lift_injective i (f.mor.hom.pt_injective (by rw [← lift_act, ← lift_act,h]))

lemma act_aff (i : R →+* S) (P) :
    (f.act i P).IsAff ↔ P.IsAff := by
  constructor
  · intro h
    apply Pt.aff_of_fields
    intro _ _ j he
    exact (h.map j).ne_zero ((f.act_map i P j).symm.trans
      ((congrArg (f.act _) he).trans (_root_.map_zero _)))

  · intro h
    apply Pt.aff_of_fields
    intro _ _ j he
    exact (h.map j).ne_zero (f.act_injective (j.comp i)
      ((f.act_map i P j).trans (he.trans (_root_.map_zero _).symm)))

lemma t_associated [IsLocalRing S] (i : R →+* S) (P) (h : ¬ P.IsAff) (hr : IsRegular P.t) :
    Associated (f.act i P).t P.t := by
  have hn := (f.act_aff i P).not.mpr h
  have e {T : Type} [CommRing T] (j : S →+* T) :
      j (f.act i P).t = 0 ↔ j P.t = 0 := by
    rw [← Pt.map_zero_iff hn, ← Pt.map_zero_iff h, ← act_map]
    exact map_eq_zero_iff (f.act (j.comp i)) (f.act_injective _)


  have hdiv (x : S) : x ∣ (f.act i P).t ↔ x ∣ P.t := by
    simpa only [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] using
      e (Ideal.Quotient.mk (Ideal.span {x}))
  obtain ⟨u,hu⟩ := (hdiv P.t).mpr dvd_rfl
  obtain ⟨v,hv⟩ := (hdiv (f.act i P).t).mp dvd_rfl
  have : IsUnit v := isUnit_iff_exists_inv'.mpr ⟨u, hr.1 (by
    change P.t * (u*v) = P.t * 1; rw [← mul_assoc,← hu,← hv,mul_one])⟩
  exact ⟨this.unit,hv.symm⟩

open Chart

def sample : (F.map (inc E)).Pt := f.act _ (point E)

lemma sample_aff : f.sample.IsAff := (f.act_aff _ _).mpr (Chart.aff _)


variable [IsLocalRing R] (a : E.Probe)

omit hf in
lemma probe_val :
    (f.sample.map a.g).val = ((f.act a.i a.P).map a.j).val := by
  have h := congrArg (fun t => f.mor.hom.pt ⟨t⟩) a.square
  change f.mor.hom.pt ((E.lift _ (point E)).map a.g) =
    f.mor.hom.pt ((E.lift _ a.P).map a.j) at h
  rw [Scheme.pt.pt_map, Scheme.pt.pt_map, ← lift_act, ← lift_act, map_lift,map_lift] at h
  exact (F.emb_lift (a.g.comp (inc E)) (f.sample.map a.g)).symm.trans
    ((congrArg F.emb.pt h).trans (F.emb_lift (a.j.comp a.i) ((f.act a.i a.P).map a.j)))

omit hf [IsLocalRing R] in
lemma probe_u :
    a.ε (f.act a.i a.P).u = 1 := by
  have hz : (f.act a.i a.P).map a.ε = 0 :=
    (f.act_map ..).symm.trans ((congrArg (f.act (a.ε.comp a.i)) a.zero).trans (_root_.map_zero _))
  have hy := (Pt.atY_map_iff a.ε).mp (hz.symm ▸ Pt.atY_zero)
  rw [← hy.u_map,hz,Pt.u_zero]


open WeierstrassCurve

lemma coords :
    ∃ c : VariableChange R,
      f.sample.x = inc E (c.u^2) * x E + inc E c.r ∧
      f.sample.y = inc E (c.u^3) * y E + inc E (c.s * c.u^2) * x E + inc E c.t := by
  obtain ⟨a⟩ := E.exists_probe
  let Q := f.act a.i a.P
  have hq : Q.AtY := Pt.atY_of_not ((f.act_aff _ _).not.mpr a.notAff)
  have he : (Q.map a.j).IsAff :=
    (f.act_map a.i a.P a.j) ▸ ((f.act_aff (a.j.comp a.i) _).mpr a.aff)
  obtain ⟨u,hu⟩ := f.t_associated a.i a.P a.notAff a.regular_t
  have hx : a.j a.P.t ^ 2 * a.g f.sample.x = a.j (u^2 * Q.u) := by
    rw [← hu,_root_.map_mul,mul_pow,mul_comm,← mul_assoc,← f.sample_aff.x_map]
    rw [show (f.sample.map a.g).x = (Q.map a.j).x from
      congrArg (fun p => PSpace.normVec 2 p 0) (probe_val f a)]
    change _ * a.j Q.t ^ _ * _ = _
    rw [← hq.t_map, mul_comm (Q.map _).x, (hq.map _).t_pow_x he,hq.u_map,_root_.map_mul,_root_.map_pow,mul_comm]


  have hy : a.j a.P.t ^ 3 * a.g f.sample.y = a.j (u^3 * Q.u) := by
    rw [← hu,_root_.map_mul,mul_pow,mul_comm,← mul_assoc,← f.sample_aff.y_map]
    rw [show (f.sample.map a.g).y = (Q.map a.j).y from
      congrArg (fun p => PSpace.normVec 2 p 1) (probe_val f a)]
    change _ * a.j Q.t ^ _ * _ = _
    rw [← hq.t_map, mul_comm (Q.map _).y, (hq.map _).t_pow_y he,hq.u_map,_root_.map_mul,_root_.map_pow,mul_comm]


  let w := Units.map a.ε.toMonoidHom u
  have cx : (basis E).repr f.sample.x (1,0) = (w : R)^2 :=
    (a.coeff_repr _ _ _ hx).trans (by
      rw [_root_.map_mul,_root_.map_pow,show a.ε Q.u = 1 from f.probe_u a,mul_one]; rfl)
  have cy : (basis E).repr f.sample.y (0,1) = (w : R)^3 :=
    (a.coeff_repr _ _ _ hy).trans (by
      rw [_root_.map_mul,_root_.map_pow,show a.ε Q.u = 1 from f.probe_u a,mul_one]; rfl)
  have z : (basis E).repr f.sample.x (0,1) = 0 :=
    a.coeff_zero _ _ _ hx (by decide)
  obtain ⟨s,hs⟩ : (w : R)^2 ∣ (basis E).repr f.sample.y (1,0) :=
    (w.isUnit.pow _).dvd
  refine ⟨⟨w,(basis E).repr f.sample.x (0,0),s,(basis E).repr f.sample.y (0,0)⟩,?_,?_⟩
  · exact (a.low_repr _ _ _ hx (by decide)).trans (by
      rw [cx,z,_root_.map_zero,zero_mul,add_zero]
      exact add_comm ..)
  · exact (a.low_repr _ _ _ hy (by decide)).trans (by
      dsimp only; rw [cy,hs,mul_comm s]
      abel)


end Hom

open WeierstrassCurve Chart

lemma unique_equation
    (h : (F.map (inc E)).toAffine.Equation (x E) (y E)) :
    F = E := by
  have test (G : EC R)
      (eq : (G.map (inc E)).toAffine.Equation (x E) (y E)) :
      G.a₁ • basis E (1,1) + G.a₃ • basis E (0,1) -
        (G.a₂ • basis E (2,0) + G.a₄ • basis E (1,0) + G.a₆ • basis E (0,0)) =
        x E ^ 3 - y E ^ 2 := by
    simp [basis_apply, Algebra.smul_def]
    simp [Affine.equation_iff,toAffine] at eq
    linear_combination eq
  have h' := congrArg (basis E).repr ((test F h).trans (test E (equation E)).symm)
  simp only [map_add,map_sub,map_smul,Module.Basis.repr_self] at h'
  ext
  · simpa using DFunLike.congr_fun h' (1,1)
  · simpa using DFunLike.congr_fun h' (2,0)
  · simpa using DFunLike.congr_fun h' (0,1)
  · simpa using DFunLike.congr_fun h' (1,0)
  · simpa using DFunLike.congr_fun h' (0,0)


open Projective in
lemma Hom.of_mono [IsLocalRing R] (f : E.Hom F) [Mono f.mor.hom] :
    ∃ σ : E.Iso F, σ.hom = f := by
  obtain ⟨c,hx,hy⟩ := f.coords
  let τ : (c • F).Iso F := ⟨c,rfl⟩
  have ve : f.sample.Rep ((τ.map (inc E)).vec ![x E,y E,1]) := by
    simpa [Iso.vec,τ,hx,hy] using f.sample_aff.rep
  have e : c • F = E := by
    apply unique_equation
    have w := ve.eqn
    rw [equation_eqn,Iso.eqn_vec] at w
    have w' := ((τ.map (inc E)).c.u.isUnit.pow 6).mul_right_inj.mp
      (w.trans (mul_zero _).symm)
    exact (equation_some ..).mp w'
  let σ : E.Iso F := ⟨c,e⟩
  refine ⟨σ,mor_injective (E.mapOn_ext_chart ?_)⟩
  have hv := (Chart.aff E).rep
  rw [px,py] at hv
  exact (σ.rep_act _ hv).unique ve


lemma j_iff {K : Type} [Field K] [IsSepClosed K] (E F : EC K) :
    E.j = F.j ↔ Nonempty (E.Iso F) := by
  refine ⟨fun h => ?_, fun ⟨σ⟩ => σ.j⟩
  obtain ⟨c,hc⟩ := exists_variableChange_of_j_eq _ _ h.symm
  exact ⟨⟨c,coe_injective hc⟩⟩

lemma mono_iff_mapOn (f : E.scheme ⟶ F.scheme) :
    Mono f.hom ↔ ∀ {S : Type} [CommRing S] (i : R →+* S), Function.Injective (mapOn f i) := by
  constructor
  · intro _ S _ i P Q e
    exact E.lift_injective i (f.hom.pt_injective
      (by rw [← lift_mapOn, ← lift_mapOn,e]))
  · intro h
    apply Scheme.Hom.mono_of_pt
    intro S _ x y e
    obtain ⟨i,P,rfl⟩ := E.exists_lift x
    obtain ⟨j,Q,rfl⟩ := E.exists_lift y
    rw [← lift_mapOn, ← lift_mapOn] at e
    obtain rfl := Glue.lift_inj e
    rw [h i (F.lift_injective _ e)]

lemma Hom.of_injective [IsLocalRing R] (f : E.Hom F)
    (h : ∀ {S : Type} [CommRing S] (i : R →+* S), Function.Injective (f.act i)) :
    ∃ σ : E.Iso F, σ.hom = f := by
  have := (mono_iff_mapOn f.mor).mpr h
  exact f.of_mono


lemma Hom.of_left_inverse [IsLocalRing R] (f : E.Hom F) (g : F.Hom E) (e : g.comp f = 1) :
    ∃ σ : E.Iso F, σ.hom = f :=
  f.of_injective fun i => Function.LeftInverse.injective (g := g.act i) (by
    intro P; rw [← comp_act,e,one_act])

/-! ## Translations -/

lemma exists_translate (P : E.Pt) :
    ∃ f : E.scheme ⟶ E.scheme,
      ∀ {S : Type} [CommRing S] (i : R →+* S) (Q),
      mapOn f i Q = Q + P.map i :=
  exists_mapOn (fun i Q => Q + P.map i) (by
    intros; rw [Pt.map_add,Pt.map_map]; rfl)

def translate (P : E.Pt) : E.scheme ⟶ E.scheme :=
  (exists_translate P).choose

lemma mapOn_translate (P : E.Pt) (i : R →+* S) (Q) :
    mapOn (translate P) i Q = Q + P.map i :=
  (exists_translate P).choose_spec ..

lemma translate_zero : translate (0 : E.Pt) = 𝟙 E.scheme :=
  mapOn_ext (by simp [mapOn_translate,mapOn_id])

lemma translate_add (P Q : E.Pt) :
    translate P ≫ translate Q = translate (P+Q) :=
  mapOn_ext (by simp [mapOn_translate,mapOn_comp,add_assoc])

instance (P : E.Pt) : IsIso (translate P) :=
  ⟨translate (-P), by rw [translate_add,add_neg_cancel,translate_zero],
    by rw [translate_add,neg_add_cancel,translate_zero]⟩


lemma iso_of_mono [IsLocalRing R] (f : E.scheme ⟶ F.scheme) [Mono f.hom] :
    Nonempty (E.Iso F) := by
  let P : F.Pt := mapOn f (RingHom.id R) 0
  let g := f ≫ translate (-P)
  have h : mapOn g (RingHom.id R) 0 = 0 := by
    rw [mapOn_comp,mapOn_translate,Pt.map_id]
    exact add_neg_cancel P
  have : Mono (Hom.ofPointed g h).mor.hom :=
    inferInstanceAs (Mono (f.hom ≫ (translate (-P)).hom))
  obtain ⟨σ,_⟩ := (Hom.ofPointed g h).of_mono
  exact ⟨σ⟩

lemma iso_iff_scheme [IsLocalRing R] :
    Nonempty (E.Iso F) ↔ Nonempty (E.scheme ≅ F.scheme) :=
  ⟨fun ⟨σ⟩ => ⟨σ.schemeIso⟩, fun ⟨e⟩ => iso_of_mono e.hom⟩

lemma translate_mor (P : E.Pt) (f : E.Hom F) :
    translate P ≫ f.mor = f.mor ≫ translate (f.pt P) := by
  apply mapOn_ext
  intro S _ _ i Q
  rw [mapOn_comp,mapOn_comp,mapOn_translate,mapOn_translate,f.map_pt]
  exact map_add (f.act i) Q (P.map i)

end OAI.NumberTheory.Transcendence.Modularity.EC
