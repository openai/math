module

public import OAI.NumberTheory.Transcendence.Modularity.EC.Rigidity

/-! # Weierstrass isomorphisms -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Modularity.EC

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {E F G : EC R}

namespace Glue

structure Patch (E : EC R) where
  A : Type
  [ring : CommRing A]
  i : R →+* A
  P : (E.map i).Pt
  [op : IsOpenImmersion (E.lift i P).hom]
  v : Fin 3 → A
  rep : P.Rep v

attribute [instance] Patch.ring Patch.op

def aff (E : EC R) : Patch E where
  A := Chart.A E
  i := Chart.inc E
  P := Chart.point E
  op := inferInstanceAs (IsOpenImmersion (Chart.morph E))
  v := _
  rep := (Chart.aff E).rep

def high (E : EC R) : Patch E where
  A := High.A E
  i := High.inc E
  P := High.point E
  op := inferInstanceAs (IsOpenImmersion (High.morph E))
  v := _
  rep := High.rep E

lemma factors [IsLocalRing S] (x : E.scheme.X.pt S) :
    ∃ a : Patch E, x ∈ Set.range (E.lift a.i a.P).hom.pt := by
  rcases E.cover x with h|h
  · exact ⟨aff E,h⟩
  · exact ⟨high E,h⟩


lemma lift_inj {i j : R →+* S} {P : (E.map i).Pt} {Q : (E.map j).Pt}
    (h : E.lift i P = E.lift j Q) : i = j := by
  apply Sp.ptEquiv.symm.injective
  change Sp.pt i = Sp.pt j
  rw [← π_lift E i P,h,π_lift]

variable (rel : ∀ {S : Type} [CommRing S] [IsLocalRing S] (i : R →+* S),
  (E.map i).Pt → (F.map i).Pt → Prop)

def lifts [IsLocalRing S] (x : E.scheme.X.pt S) (y : F.scheme.X.pt S) : Prop :=
  ∃ i P Q, E.lift i P = x ∧ F.lift i Q = y ∧ rel i P Q

lemma iff_lift [IsLocalRing S] (i : R →+* S) (P Q) :
    lifts rel (E.lift i P) (F.lift i Q) ↔ rel i P Q := by
  refine ⟨?_, fun h => ⟨_,_,_,rfl,rfl,h⟩⟩
  rintro ⟨j,P',Q',hp,hq,h⟩
  obtain rfl := lift_inj hp
  rwa [← E.lift_injective _ hp, ← F.lift_injective _ hq]

theorem glue
    (uniq : ∀ {S : Type} [CommRing S] [IsLocalRing S] (i : R →+* S) (P Q Q'),
      rel i P Q → rel i P Q' → Q = Q')
    (local' : ∀ a : Patch E, ∃ Q : (F.map a.i).Pt,
      ∀ {S : Type} [CommRing S] [IsLocalRing S] (f : a.A →+* S),
        rel (f.comp a.i) (a.P.map f) (Q.map f)) :

    ∃ g : E.scheme ⟶ F.scheme, ∀ {S : Type} [CommRing S] [IsLocalRing S]
      (i : R →+* S) (P), rel i P (mapOn g i P) := by
  have un {S : Type} [CommRing S] [IsLocalRing S] (x : E.scheme.X.pt S)
      {y z} (hy : lifts rel x y) (hz : lifts rel x z) : y = z := by
    obtain ⟨i,P,Q,rfl,rfl,h⟩ := hy
    obtain ⟨j,P',Q',he,rfl,h'⟩ := hz
    obtain rfl := lift_inj he
    obtain rfl := E.lift_injective _ he
    rw [uniq _ _ _ _ h h']
  let U := fun a : Patch E => Sp a.A
  let p := fun a : Patch E => (E.lift a.i a.P).hom
  have : EffectiveEpiFamily U p := Scheme.eff_smooth_family U p (by
    intro x
    obtain ⟨a,y,hy⟩ := factors (E.scheme.X.ptRes x)
    exact ⟨a,y.support,by
      change (E.lift a.i a.P).hom y.support = _
      rw [← Scheme.pt.support_pt,hy,Scheme.pt.support_ptRes]⟩)
  choose Q hQ using local'
  let t := fun a : Patch E => (F.lift a.i (Q a)).hom
  have ht {S : Type} [CommRing S] [IsLocalRing S] (a) (x : (U a).pt S) :
      lifts rel ((p a).pt x) ((t a).pt x) := by
    obtain ⟨f,rfl⟩ := Sp.ptEquiv.symm.surjective x
    change lifts rel ((E.lift _ a.P).map f) ((F.lift _ (Q a)).map f)
    erw [map_lift, map_lift, iff_lift]
    exact hQ a f


  obtain ⟨g,hg⟩ : ∃ g : E.scheme.X ⟶ F.scheme.X, ∀ a, p a ≫ g = t a :=
    ⟨_, EffectiveEpiFamily.fac U p t (by
      intro Z a b u v e
      apply Scheme.Hom.ext_local_pt
      intro S _ _ x
      rw [Scheme.pt.pt_comp,Scheme.pt.pt_comp]
      refine un _ (ht _ _) ?_
      rw [← Scheme.pt.pt_comp,e,Scheme.pt.pt_comp]
      exact ht ..)⟩
  have eq {S : Type} [CommRing S] [IsLocalRing S] (x : E.scheme.X.pt S) :
      lifts rel x (g.pt x) := by
    obtain ⟨a,y,rfl⟩ := factors x
    change lifts rel _ (g.pt ((p a).pt y))
    rw [← Scheme.pt.pt_comp,hg]
    exact ht ..
  have w : g ≫ F.scheme.π = E.scheme.π := by
    apply Scheme.Hom.ext_local_pt
    intro S _ _ x
    obtain ⟨_,_,_,hp,hq,_⟩ := eq x
    rw [Scheme.pt.pt_comp,← hq,π_lift,← hp,π_lift]
  exact ⟨⟨g,w⟩, fun i P => by rw [← iff_lift rel, lift_mapOn]; exact eq _⟩

end Glue


open WeierstrassCurve

instance : MulAction (VariableChange R) (EC R) where
  smul c E := ⟨c • E.toWeierstrassCurve⟩
  one_smul E := coe_injective (one_smul (VariableChange R) E.toWeierstrassCurve)
  mul_smul c d E := coe_injective (mul_smul c d E.toWeierstrassCurve)

@[simp] lemma change_coe (c : VariableChange R) (E : EC R) :
    (c • E).toWeierstrassCurve = c • E.toWeierstrassCurve := rfl

lemma map_change (c : VariableChange R) (E : EC R) (i : R →+* S) :
    (c • E).map i = c.map i • E.map i :=
  coe_injective (map_variableChange ..).symm

/-- An admissible change of variables defining an isomorphism E → F.
The coefficients of F change to the coefficients of E. -/
@[ext] structure Iso (E F : EC R) where
  c : VariableChange R
  eq : c • F = E

namespace Iso

variable (σ : E.Iso F)

lemma equation : σ.c • F.toWeierstrassCurve = E.toWeierstrassCurve :=
  congrArg toWeierstrassCurve σ.eq

include σ in
lemma j : E.j = F.j := by
  obtain ⟨c,h⟩ := σ
  subst E
  exact variableChange_j ..

def refl (E : EC R) : E.Iso E := ⟨1,one_smul ..⟩

def symm : F.Iso E :=
  ⟨σ.c⁻¹, inv_smul_eq_iff.mpr σ.eq.symm⟩


def trans (τ : F.Iso G) : E.Iso G :=
  ⟨σ.c * τ.c,(mul_smul ..).trans ((congrArg (σ.c • ·) τ.eq).trans σ.eq)⟩

def map (i : R →+* S) : (E.map i).Iso (F.map i) :=
  ⟨σ.c.map i, (map_change ..).symm.trans (congrArg (·.map i) σ.eq)⟩

@[simp] lemma refl_c : (refl E).c = 1 := rfl
@[simp] lemma symm_c : σ.symm.c = σ.c⁻¹ := rfl
@[simp] lemma trans_c (τ : F.Iso G) : (σ.trans τ).c = σ.c * τ.c := rfl
@[simp] lemma map_c (i : R →+* S) : (σ.map i).c = σ.c.map i := rfl

@[simp] lemma refl_trans : (refl E).trans σ = σ := Iso.ext (one_mul _)
@[simp] lemma trans_refl : σ.trans (refl F) = σ := Iso.ext (mul_one _)
@[simp] lemma symm_trans : σ.symm.trans σ = refl F := Iso.ext (inv_mul_cancel _)
@[simp] lemma trans_symm : σ.trans σ.symm = refl E := Iso.ext (mul_inv_cancel _)
@[simp] lemma symm_symm : σ.symm.symm = σ := Iso.ext (inv_inv _)
@[simp] lemma refl_symm : (refl E).symm = refl E := Iso.ext inv_one
lemma trans_assoc {H} (τ : F.Iso G) (υ : G.Iso H) :
    (σ.trans τ).trans υ = σ.trans (τ.trans υ) :=
  Iso.ext (mul_assoc ..)
lemma symm_of_trans (τ : F.Iso G) :
    (σ.trans τ).symm = τ.symm.trans σ.symm :=
  Iso.ext (mul_inv_rev ..)


lemma map_id : σ.map (RingHom.id R) = σ := rfl
lemma map_map (i : R →+* S) (k : S →+* T) :
    (σ.map i).map k = σ.map (k.comp i) := rfl

lemma map_injective {i : R →+* S} (hi : Function.Injective i) :
    Function.Injective (fun s : E.Iso F => s.map i) :=
  fun _ _ h => Iso.ext (VariableChange.map_injective hi (congrArg c h))

@[simp] lemma map_refl (i : R →+* S) : (refl E).map i = refl _ :=
  Iso.ext (map_one (VariableChange.mapHom i))
@[simp] lemma map_symm (i : R →+* S) : σ.symm.map i = (σ.map i).symm :=
  Iso.ext (map_inv (VariableChange.mapHom i) _)
@[simp] lemma map_trans (τ : F.Iso G) (i : R →+* S) :
    (σ.trans τ).map i = (σ.map i).trans (τ.map i) :=
  Iso.ext (map_mul (VariableChange.mapHom i) ..)

/-! ## Coordinate change -/

open Projective

def vec (v : Fin 3 → R) : Fin 3 → R :=
  ![σ.c.u^2 * v 0 + σ.c.r * v 2,
    σ.c.u^3 * v 1 + σ.c.s * σ.c.u^2 * v 0 + σ.c.t * v 2,
    v 2]

lemma vec_map (i : R →+* S) (v) :
    (σ.map i).vec (i ∘ v) = i ∘ σ.vec v := by
  simp [vec,comp_fin3]

lemma vec_unit (u : Rˣ) (v) :
    σ.vec (u • v) = u • σ.vec v := by
  ext l
  fin_cases l <;> simp [vec,Units.smul_def] <;> ring


lemma refl_vec (E : EC R) (v) : (refl E).vec v = v := by
  simp [vec,VariableChange.one_def,fin3_def]

lemma trans_vec (τ : F.Iso G) (v) :
    (σ.trans τ).vec v = τ.vec (σ.vec v) := by
  ext l
  fin_cases l <;> simp [vec,VariableChange.mul_def] <;> ring

lemma inv_vec (v) : σ.symm.vec (σ.vec v) = v := by
  rw [← trans_vec,trans_symm,refl_vec]

open PSpace


lemma span_vec_le (v) :
    Ideal.span (Set.range (σ.vec v)) ≤ Ideal.span (Set.range v) := by
  let I := Ideal.span (Set.range v)
  have hv (i) : v i ∈ I := Ideal.subset_span ⟨_,rfl⟩
  rw [Ideal.span_le]
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact I.add_mem (I.mul_mem_left _ (hv 0)) (I.mul_mem_left _ (hv 2))
  · exact I.add_mem (I.add_mem (I.mul_mem_left _ (hv 1)) (I.mul_mem_left _ (hv 0)))
      (I.mul_mem_left _ (hv 2))
  · exact hv _

lemma unimod_vec {v} (h : Unimod v) : Unimod (σ.vec v) :=
  top_le_iff.mp (by rw [← h]; simpa only [inv_vec] using σ.symm.span_vec_le (σ.vec v))


set_option maxHeartbeats 600000 in
lemma eqn_vec (v) :
    F.eqn (σ.vec v) = σ.c.u ^ 6 * E.eqn v := by
  obtain ⟨c,rfl⟩ := σ
  simp [eqn,eval_polynomial,vec,toProjective,variableChange_def]
  have h := c.u.mul_inv
  grind only


lemma gives {P : E.Pt} {v} (hv : P.Rep v) : ∃ Q : F.Pt, Q.Rep (σ.vec v) := by
  have hu := σ.unimod_vec hv.plane.unimod
  have he : F.toProjective.Equation (σ.vec v) := by
    rw [equation_eqn,eqn_vec,(E.equation_eqn v).mp hv.eqn,mul_zero]
  exact ⟨F.mkPt _ hu he, Pt.rep_mkPt _ hu he⟩

lemma gives_zero : (0 : F.Pt).Rep (σ.vec ![0,1,0]) := by
  have : σ.vec ![0,1,0] = σ.c.u ^ 3 • ![0,1,0] := by
    ext i; fin_cases i <;> simp [vec,Units.smul_def]
  rw [this]
  exact Pt.rep_zero.unit_smul _

lemma exists_morph :
    ∃ g : E.scheme ⟶ F.scheme, ∀ {S : Type} [CommRing S] (i : R →+* S) (P v),
      P.Rep v → (mapOn g i P).Rep ((σ.map i).vec v) := by
  obtain ⟨g,hg⟩ := Glue.glue
    (fun i (P : (E.map i).Pt) (Q : (F.map i).Pt) => ∀ v, P.Rep v → Q.Rep ((σ.map i).vec v))
    (fun _ P _ _ h h' => by
      obtain ⟨v,hv⟩ := P.exists_rep
      exact (h v hv).unique (h' v hv))
    (fun a => by
      obtain ⟨Q,hQ⟩ := (σ.map a.i).gives a.rep
      refine ⟨Q, fun f w hw => ?_⟩

      obtain ⟨u,hu⟩ := ((hw.eq_iff (a.rep.map f)).mp rfl)
      change (Q.map f).Rep (((σ.map a.i).map f).vec w)
      rw [← hu,vec_unit,vec_map]
      exact (hQ.map f).unit_smul _)
  refine ⟨g, fun i P v hv => ?_⟩
  obtain ⟨Q,hQ⟩ := (σ.map i).gives hv
  have : mapOn g i P = Q := Pt.ext_local (fun f => by
    rw [← mapOn_map]
    refine (hg _ _ _ (hv.map f)).unique ?_
    change (Q.map f).Rep (((σ.map i).map f).vec _)
    rw [vec_map]
    exact hQ.map f)
  exact this.symm ▸ hQ

lemma exists_hom :
    ∃ g : E.Hom F, ∀ {S : Type} [CommRing S] (i : R →+* S) (P v),
      P.Rep v → (g.act i P).Rep ((σ.map i).vec v) := by
  obtain ⟨g,hg⟩ := σ.exists_morph
  exact ⟨Hom.ofPointed g ((hg _ _ _ Pt.rep_zero).unique σ.gives_zero), hg⟩

def hom := σ.exists_hom.choose

lemma rep_act (i : R →+* S) {P : (E.map i).Pt} {v} (hv : P.Rep v) :
    (σ.hom.act i P).Rep ((σ.map i).vec v) :=
  σ.exists_hom.choose_spec _ _ _ hv


@[simp] lemma map_hom (i : R →+* S) : (σ.map i).hom = σ.hom.map i := by
  apply Hom.ext_local
  intro _ _ _ j P
  rw [Hom.map_act]
  obtain ⟨v,hv⟩ := P.exists_rep
  exact ((σ.map i).rep_act j hv).unique (σ.rep_act (j.comp i) hv)

@[simp] lemma refl_hom : (refl E).hom = 1 := by
  apply Hom.ext_local
  intro _ _ _ i P
  rw [Hom.one_act]
  obtain ⟨v,hv⟩ := P.exists_rep
  exact ((refl E).rep_act i hv).unique (by rwa [map_refl,refl_vec])

@[simp] lemma trans_hom (τ : F.Iso G) :
    (σ.trans τ).hom = τ.hom.comp σ.hom := by
  apply Hom.ext_local
  intro _ _ _ i P
  obtain ⟨v,hv⟩ := P.exists_rep
  refine ((σ.trans τ).rep_act i hv).unique ?_
  rw [map_trans,trans_vec,Hom.comp_act]
  exact τ.rep_act _ (σ.rep_act i hv)

@[simp] lemma symm_comp : σ.symm.hom.comp σ.hom = 1 := by rw [← trans_hom,trans_symm,refl_hom]
@[simp] lemma comp_symm : σ.hom.comp σ.symm.hom = 1 := by rw [← trans_hom,symm_trans,refl_hom]

def pt : E.Pt ≃+ F.Pt where
  __ := σ.hom.pt
  invFun := σ.symm.hom.pt
  left_inv P := (Hom.comp_pt ..).symm.trans (by rw [symm_comp,Hom.one_pt])
  right_inv P := (Hom.comp_pt ..).symm.trans (by rw [comp_symm,Hom.one_pt])


lemma hom_pt (P) : σ.hom.pt P = σ.pt P := rfl

lemma hom_act (i : R →+* S) (P) :
    σ.hom.act i P = (σ.map i).pt P := by rw [← hom_pt,map_hom,Hom.pt_map]

lemma map_pt (i : R →+* S) (P) :
    (σ.pt P).map i = (σ.map i).pt (P.map i) := by rw [← hom_pt,Hom.map_pt,hom_act]

@[simp] lemma refl_pt (P) : (refl E).pt P = P := by rw [← hom_pt,refl_hom,Hom.one_pt]
lemma symm_pt (P) : σ.symm.pt P = σ.pt.symm P := rfl

@[simp] lemma trans_pt (τ : F.Iso G) (P) :
    (σ.trans τ).pt P = τ.pt (σ.pt P) := by rw [← hom_pt,trans_hom,Hom.comp_pt,hom_pt,hom_pt]

@[simp] lemma symm_apply_apply (P) : σ.symm.pt (σ.pt P) = P := σ.pt.left_inv P
@[simp] lemma apply_symm_apply (P) : σ.pt (σ.symm.pt P) = P := σ.pt.right_inv P

lemma rep {P : E.Pt} {v} (hv : P.Rep v) : (σ.pt P).Rep (σ.vec v) :=
  σ.rep_act (RingHom.id _) hv

lemma rep_aff {P : E.Pt} (h : P.IsAff) :
    (σ.pt P).Rep ![σ.c.u^2 * P.x + σ.c.r,
      σ.c.u^3 * P.y + σ.c.s * σ.c.u^2 * P.x + σ.c.t, 1] := by
  simpa [vec] using σ.rep h.rep

lemma isAff {P : E.Pt} (h : P.IsAff) : (σ.pt P).IsAff :=
  (Pt.rep_aff.mp (σ.rep_aff h)).1


@[simp] lemma isAff_iff (P) : (σ.pt P).IsAff ↔ P.IsAff :=
  ⟨fun h => by simpa using σ.symm.isAff h, σ.isAff⟩

lemma x_pt {P : E.Pt} (h : P.IsAff) :
    (σ.pt P).x = σ.c.u^2 * P.x + σ.c.r :=
  (Pt.rep_aff.mp (σ.rep_aff h)).2.1

lemma y_pt {P : E.Pt} (h : P.IsAff) :
    (σ.pt P).y = σ.c.u^3 * P.y + σ.c.s * σ.c.u^2 * P.x + σ.c.t :=
  (Pt.rep_aff.mp (σ.rep_aff h)).2.2

def schemeIso : E.scheme ≅ F.scheme where
  hom := σ.hom.mor
  inv := σ.symm.hom.mor
  hom_inv_id := congrArg Hom.mor σ.symm_comp
  inv_hom_id := congrArg Hom.mor σ.comp_symm

instance : IsIso σ.hom.mor := inferInstanceAs (IsIso σ.schemeIso.hom)


/-! ## Faithfulness -/

open Chart

lemma linear_inj {a b c a' b' c' : R}
    (h : inc E a * y E + inc E b * x E + inc E c =
      inc E a' * y E + inc E b' * x E + inc E c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have h' :
      a • basis E (0,1) + b • basis E (1,0) + c • basis E (0,0) =
      a' • basis E (0,1) + b' • basis E (1,0) + c' • basis E (0,0) := by
    simpa [Algebra.smul_def] using h
  replace h' := congrArg (basis E).repr h'
  simp only [map_add,map_smul,Module.Basis.repr_self] at h'
  refine ⟨?_,?_,?_⟩
  · simpa using DFunLike.congr_fun h' (0,1)
  · simpa using DFunLike.congr_fun h' (1,0)
  · simpa using DFunLike.congr_fun h' (0,0)

lemma x_generic :
    (σ.hom.act _ (point E)).x = inc E (σ.c.u^2) * x E + inc E σ.c.r := by
  rw [hom_act,x_pt _ (Chart.aff E),px]
  simp

lemma y_generic :
    (σ.hom.act _ (point E)).y =
      inc E (σ.c.u^3) * y E + inc E (σ.c.s * σ.c.u^2) * x E + inc E σ.c.t := by
  rw [hom_act,y_pt _ (Chart.aff E),px,py]
  simp


theorem hom_injective : Function.Injective (hom : E.Iso F → _) := by
  intro σ τ e
  have hx := congrArg (fun h : E.Hom F => (h.act _ (point E)).x) e
  have hy := congrArg (fun h : E.Hom F => (h.act _ (point E)).y) e
  simp only [x_generic] at hx
  simp only [y_generic] at hy
  obtain ⟨h3,hs,ht⟩ := linear_inj hy
  replace hx := congrArg (inc E 0 * y E + ·) hx
  rw [← add_assoc, ← add_assoc (inc E 0 * y E)] at hx
  obtain ⟨_,h2,hr⟩ := linear_inj hx
  rw [pow_succ,pow_succ τ.c.u.val 2,h2] at h3
  rw [h2] at hs
  have hu := τ.c.u.isUnit.pow 2
  exact Iso.ext (VariableChange.ext (Units.ext (hu.mul_right_inj.mp h3))
    hr (hu.mul_left_inj.mp hs) ht)


end Iso

/-- Negation as a change of variables. -/
def negIso (E : EC R) : E.Iso E where
  c := ⟨-1,0,-E.a₁,-E.a₃⟩
  eq := coe_injective (by
    rw [change_coe, variableChange_def]
    ext <;> simp <;> ring)

@[simp] lemma negIso_c (E : EC R) :
    E.negIso.c = ⟨-1,0,-E.a₁,-E.a₃⟩ := rfl

open Projective

lemma negIso_vec (E : EC R) (v) : E.negIso.vec v = E.toProjective.neg v := by
  rw [Iso.vec,negIso_c,neg,negY]
  ext l; fin_cases l <;> simp [toProjective]
  ring

@[simp] lemma map_negIso (E : EC R) (i : R →+* S) :
    E.negIso.map i = (E.map i).negIso := by
  ext <;> simp

lemma negIso_hom_field {K : Type} [Field K] [IsAlgClosed K] (E : EC K) :
    E.negIso.hom = -1 := by
  apply Hom.ext_pt
  intro P
  obtain ⟨v,hv⟩ := P.exists_rep
  rw [Iso.hom_pt,Hom.neg_pt,Hom.one_pt]
  exact (E.negIso.rep hv).unique (by rw [negIso_vec]; exact hv.neg_proj (Pt.proj_neg _))


open Universal in
@[simp] lemma negIso_hom (E : EC R) : E.negIso.hom = -1 := by
  have h : family.negIso.hom = -1 := by
    let i := (algebraMap (FractionRing A) (AlgebraicClosure (FractionRing A))).comp
      (algebraMap A (FractionRing A))
    have hi : Function.Injective i :=
      (algebraMap (FractionRing A) _).injective.comp (IsFractionRing.injective ..)
    apply Hom.map_injective hi
    dsimp only
    rw [← Iso.map_hom,map_negIso,negIso_hom_field,Hom.map_neg,Hom.map_one]
  rw [← map_specialize E, ← map_negIso, Iso.map_hom, h, Hom.map_neg, Hom.map_one]

@[simp] lemma negIso_pt (E : EC R) (P) : E.negIso.pt P = -P := by
  rw [← Iso.hom_pt,negIso_hom,Hom.neg_pt,Hom.one_pt]

lemma Pt.Rep.neg {P : E.Pt} {v} (h : P.Rep v) :
    (-P).Rep (E.toProjective.neg v) := by
  rw [← negIso_pt,← negIso_vec]
  exact E.negIso.rep h

lemma Pt.IsAff.neg {P : E.Pt} (h : P.IsAff) : (-P).IsAff :=
  negIso_pt E P ▸ E.negIso.isAff h

lemma Pt.IsAff.x_neg {P : E.Pt} (h : P.IsAff) : (-P).x = P.x := by
  rw [← negIso_pt,Iso.x_pt _ h]; simp

lemma Pt.IsAff.y_neg {P : E.Pt} (h : P.IsAff) :
    (-P).y = E.toAffine.negY P.x P.y := by
  rw [← negIso_pt,Iso.y_pt _ h]
  simp [Affine.negY,WeierstrassCurve.toAffine]
  ring


namespace Iso

variable (σ : E.Iso F) (i : R →+* S)

def cast {E' F'} (hE : E = E') (hF : F = F') : E'.Iso F' :=
  ⟨σ.c, by rw [← hE, ← hF]; exact σ.eq⟩

variable {E' F' : EC S} (hE : E.map i = E') (hF : F.map i = F')

def mapTo : E'.Iso F' :=
  (σ.map i).cast hE hF

lemma mapTo_refl : σ.mapTo i rfl rfl = σ.map i := rfl

@[simp] lemma mapTo_c : (σ.mapTo i hE hF).c = σ.c.map i := rfl

@[simp] lemma mapTo_hom : (σ.mapTo i hE hF).hom = σ.hom.mapTo i hE hF := by
  subst E' F'; exact map_hom ..

lemma mapTo_pt (P) :
    (σ.pt P).mapTo i hF = (σ.mapTo i hE hF).pt (P.mapTo i hE) := by
  subst E' F'; exact map_pt ..

@[simp] lemma refl_mapTo : (refl E).mapTo i hE hE = refl _ := by
  subst E'; exact map_refl ..

@[simp] lemma mapTo_symm : σ.symm.mapTo i hF hE = (σ.mapTo i hE hF).symm := by
  subst E' F'; exact map_symm ..

lemma mapTo_trans {G'} (hG : G.map i = G') (τ : F.Iso G) :
    (σ.trans τ).mapTo i hE hG = (σ.mapTo i hE hF).trans (τ.mapTo i hF hG) := by
  subst E' F' G'; exact map_trans ..

end Iso

end OAI.NumberTheory.Transcendence.Modularity.EC
