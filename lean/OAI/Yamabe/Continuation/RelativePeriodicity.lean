module

public import OAI.Yamabe.Cohomology.LocalConstancy
public import OAI.Yamabe.Cohomology.DegreeShift
public import OAI.Yamabe.Cohomology.CochainSheaf
public import OAI.Yamabe.Cohomology.HomotopyInvariance

namespace OAI

/-!
For a continuous map E → X, compare Alexander–Spanier complexes on
X and E, locally on X. We give an application of detection on windows:
if E is contractible and X has cohomology of a point (resp. polynomial
on a degree-2 generator), and there is a neighbourhood basis of
contractible windows such that the cohomology of their preimages is
constant, then these preimages have no cohomology above degree 0
(resp. degree 1).

In the polynomial case, compare the complex on X (shifted) with the
relative cone for E → X by multiplication against a relative lift of
the degree-2 generator. By hypothesis this gives an isomorphism on
cohomology globally; thus by detection it does so also on windows.
This determines relative cohomology on windows, giving the result via
the cone sequence.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Yamabe.Continuation.RationalCohomology.Hirsch

open Yamabe.Cohomology.AlexanderSpanier TopologicalSpace Function

/-- No cohomology above d. -/
def VanishesAbove (X : Type) [TopologicalSpace X] (d : ℤ) : Prop :=
  ∀ n : ℤ, d < n → (cochainComplex X).Vanishes n

/-- Periodicity by multiplication by a class of degree two. -/
def PolynomialGenerator (X : Type) [TopologicalSpace X] : Prop :=
  ∃ u : H X, (cochainComplex X).ClassHasDegree 2 u ∧ ∀ k : ℤ,
    (∀ y, (cochainComplex X).ClassHasDegree k y → u*y = 0 → y = 0) ∧
    (1 ≤ k + 2 → ∀ z, (cochainComplex X).ClassHasDegree (k+2) z → ∃ y, (cochainComplex X).ClassHasDegree k y ∧ u*y = z)

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E]

theorem pull_injective (p : C(E,X)) (s : C(X,E))
    (h : (p.comp s).Homotopic (.id X)) : Injective (H.pull p) :=
  fun {a b} e => by
    rw [← H.pull_id a,← H.pull_id b,← H.pull_homotopic h,← H.pull_homotopic h,
      H.pull_comp,H.pull_comp,e]

theorem pull_bijective (p : C(E,X)) (s : C(X,E))
    (h : (p.comp s).Homotopic (.id X))
    (h' : (s.comp p).Homotopic (.id E)) : Bijective (H.pull p) :=
  ⟨pull_injective p s h,fun b => ⟨H.pull s b,by rw [← H.pull_comp,H.pull_homotopic h',H.pull_id]⟩⟩

theorem pull_homeo (e : E ≃ₜ X) : Bijective (H.pull (e : C(E,X))) := by
  apply pull_bijective _ (e.symm : C(X,E))
  · rw [show ContinuousMap.comp (e : C(E,X)) e.symm = .id X from
      ContinuousMap.ext fun _ => e.apply_symm_apply _]
  · rw [show ContinuousMap.comp (e.symm : C(X,E)) e = .id E from
      ContinuousMap.ext fun _ => e.symm_apply_apply _]

theorem VanishesAbove.pull {d} (h : VanishesAbove X d) (p : C(E,X)) (hp : Surjective (H.pull p)) :
    VanishesAbove E d := by
  intro n hn b hb
  obtain ⟨a,rfl⟩ := hp b
  rw [← hb.eq,H.π_pull,h n hn _ ((cochainComplex X).classHasDegree_π _ _),map_zero]

theorem VanishesAbove.homeo {d} (h : VanishesAbove X d) (e : E ≃ₜ X) : VanishesAbove E d :=
  h.pull _ (pull_homeo e).2

theorem PolynomialGenerator.homeo (h : PolynomialGenerator X) (e : E ≃ₜ X) :
    PolynomialGenerator E := by
  obtain ⟨u,hu,hu'⟩ := h
  let p : C(E,X) := e
  obtain ⟨hi,hs⟩ : Bijective (H.pull p) := pull_homeo e
  have refl {n a} (h : (cochainComplex E).ClassHasDegree n (H.pull p a)) : (cochainComplex X).ClassHasDegree n a :=
    hi ((H.π_pull _ _ _).symm.trans h.eq)
  refine ⟨_,hu.H_pull p,fun k => ⟨?_,?_⟩⟩
  · intro b hb hz
    obtain ⟨a,rfl⟩ := hs b
    rw [(hu' k).1 a (refl hb) (hi (by rw [map_mul,map_zero,hz])),map_zero]
  · intro hk c hc
    obtain ⟨a,rfl⟩ := hs c
    obtain ⟨b,hb,rfl⟩ := (hu' k).2 hk a (refl hc)
    exact ⟨_,hb.H_pull p,(map_mul ..).symm⟩

theorem z_contractible [ContractibleSpace X] (n : ℤ) (hn : n ≠ 0) :
    (cochainComplex X).Vanishes n := by
  intro a ha
  have h0 : (cochainComplex X).ClassHasDegree 0 a := by
    rw [H.eq_smul_point_of_contractible a (Classical.arbitrary X)]
    exact H.on_one.smul _
  simpa only [h0.eq,ha.eq,ite_eq_right hn] using (cochainComplex X).ππ n 0 a

theorem pull_surjective (p : C(E,X)) [ContractibleSpace E] : Surjective (H.pull p) := by
  intro a
  refine ⟨H.point a (Classical.arbitrary E) • 1, ?_⟩
  rw [map_smul,map_one]
  exact (H.eq_smul_point_of_contractible ..).symm

theorem pull_injective_low (p : C(E,X)) (hp : Surjective p) (n : ℤ) (hn : n ≤ 0) :
    (cochainComplex.pullbackHom p).InjectiveAt n := by
  intro a ha h
  obtain hn | rfl := hn.lt_or_eq
  · exact H.Z_negative n hn a ha
  change H.pull p a = 0 at h
  have hz : H.point a = 0 := by
    ext x
    obtain ⟨y,rfl⟩ := hp x
    change (H.point a ∘ p) y = 0
    rw [← H.point_pull,h,map_zero]
    rfl
  rw [← ha.eq,H.π_zero,hz,map_zero,map_zero]

theorem pull_surj' (p : C(E,X)) [ContractibleSpace E] (n : ℤ) :
    (cochainComplex.pullbackHom p).SurjectiveAt n :=
  RationalComplex.Hom.surjective_of_exists (fun b _ => pull_surjective p b)

theorem pull_iso (p : C(E,X)) (hp : Surjective p) [ContractibleSpace E] (hx : VanishesAbove X 0) :
    (cochainComplex.pullbackHom p).QuasiIso := by
  intro n
  refine ⟨?_,pull_surj' p n⟩
  rcases le_or_gt n 0 with hn | hn
  · exact pull_injective_low p hp n hn
  · exact fun a ha _ => hx n hn a ha

section Period

variable (p : C(E,X))
abbrev relativeComplex := (cochainComplex.pullbackHom p).cone

/-- Left multiplication by a relative cocycle of degree two. -/
def period (z : relativeComplex p) (hz : (relativeComplex p).HasDegree 2 z)
    (dz : (relativeComplex p).d z = 0) :
    ((cochainComplex X).shift 2).Hom (relativeComplex p) where
  f :=
    { toFun := fun a => (z.1 * (show (cochainComplex X).carrier from a),z.2 * cochainComplex.pull p a)
      map_add' := by
        intro a b
        exact Prod.ext (mul_add ..) (by
          change z.2 * cochainComplex.pull p (a+b) = _ + _
          rw [map_add,mul_add])
      map_smul' := by
        intro c a
        apply Prod.ext
        · exact mul_smul_comm ..
        · change z.2 * cochainComplex.pull p (c • a) = c • _
          rw [map_smul,mul_smul_comm] }
  d a := by
    obtain ⟨h₂,h₁⟩ := ((cochainComplex.pullbackHom p).cone_hasDegree ..).mp hz
    change (cochainComplex E).HasDegree 1 z.2 at h₁
    obtain ⟨d₂,d₁⟩ := ((cochainComplex.pullbackHom p).cone_cocycle _).mp dz
    change (cochainComplex E).d z.2 = cochainComplex.pull p z.1 at d₁
    apply Prod.ext
    · change (cochainComplex X).d (z.1 * (show (cochainComplex X).carrier from a)) = z.1 * (cochainComplex X).d a
      rw [cochainComplex.d_mul,d₂,h₂.σ_eq]
      norm_num
    · change cochainComplex.pull p (z.1 * (show (cochainComplex X).carrier from a)) - (cochainComplex E).d (z.2 * cochainComplex.pull p a) =
        z.2 * cochainComplex.pull p ((cochainComplex X).d a)
      rw [map_mul,cochainComplex.d_mul,d₁,cochainComplex.d_pull,h₁.σ_eq]
      simp
  p n a := by
    obtain ⟨h₂,h₁⟩ := ((cochainComplex.pullbackHom p).cone_hasDegree ..).mp hz
    change (cochainComplex E).HasDegree 1 z.2 at h₁
    apply Prod.ext
    · change (cochainComplex X).p n (z.1 * (show (cochainComplex X).carrier from a)) = z.1 * (cochainComplex X).p (n-2) a
      simpa only [h₂.eq,show 2+(n-2)=n by omega] using cochainComplex.p_p_mul 2 (n-2) z.1 a
    · change (cochainComplex E).p (n-1) (z.2 * cochainComplex.pull p a) = z.2 * cochainComplex.pull p ((cochainComplex X).p (n-2) a)
      simpa only [h₁.eq,cochainComplex.p_pull,show 1+(n-2)=n-1 by omega] using
        cochainComplex.p_p_mul 1 (n-2) z.2 (cochainComplex.pull p a)

theorem period_apply (z hz dz a) :
    period p z hz dz a = (z.1 * (show (cochainComplex X).carrier from a),z.2 * cochainComplex.pull p a) := rfl

theorem period_h (z hz dz a) :
    (cochainComplex.pullbackHom p).fst.onCohomology ((period p z hz dz).onCohomology a) =
      (cochainComplex X).cl z.1 * ((cochainComplex X).unshift 2 a) := by
  obtain ⟨x,dx,rfl⟩ := ((cochainComplex X).shift 2).cl_surjective a
  rw [(period p z hz dz).h_cl dx,
    (cochainComplex.pullbackHom p).fst.h_cl ((period p z hz dz).dx dx),
    (cochainComplex X).unshift_cl 2 dx]
  exact cochainComplex.cl_mul (((cochainComplex.pullbackHom p).cone_cocycle _).mp dz).1 dx

/-- A relative generator giving a quasi-isomorphism. -/
theorem period_exists [ContractibleSpace E] (hp : Surjective p) (hx : PolynomialGenerator X) :
    ∃ z hz dz, (period p z hz dz).QuasiIso := by
  obtain ⟨u,hu,up⟩ := hx
  obtain ⟨r,hr,rfl⟩ := ((cochainComplex.pullbackHom p).atX_classHasDegree hu).mp
    (z_contractible 2 (by decide) _ ((cochainComplex.pullbackHom p).maps_classHasDegree hu))
  obtain ⟨z,hz,dz,rfl⟩ := hr.rep
  rw [(cochainComplex.pullbackHom p).fst.h_cl dz,RationalComplex.Hom.fst_apply] at up
  refine ⟨z,hz,dz,fun n => ⟨?_,?_⟩⟩
  · intro a ha h0
    apply ((cochainComplex X).unshift 2).injective
    rw [map_zero]
    apply (up (n-2)).1 _ (((cochainComplex X).shift_classHasDegree ..).mp ha)
    rw [← period_h p z hz dz,h0,map_zero]
  · intro c hc
    rcases le_or_gt n 0 with hn | hn
    · have cz := ((cochainComplex.pullbackHom p).cone_vanishes_iff.mpr
        ⟨pull_injective_low p hp n hn,pull_surj' p _⟩) c hc
      exact ⟨0,RationalComplex.classHasDegree_zero ..,(map_zero _).trans cz.symm⟩
    · have s := (up (n-2)).2 (by omega)
      rw [sub_add_cancel] at s
      obtain ⟨a,ha,eq⟩ := s _ ((cochainComplex.pullbackHom p).fst.maps_classHasDegree hc)
      obtain ⟨b,rfl⟩ := ((cochainComplex X).unshift 2).surjective a
      have hb := ((cochainComplex X).shift_classHasDegree 2 n b).mpr ha
      refine ⟨b,hb,((cochainComplex.pullbackHom p).fst_injective (pull_surj' p _)).eq
        ((period p z hz dz).maps_classHasDegree hb) hc ?_⟩
      rw [period_h,eq]

end Period

/-- Discrete copy. -/
structure DiscreteCopy (X : Type) where
  val : X

instance (Z : Type) : TopologicalSpace (DiscreteCopy Z) := ⊥
instance (Z : Type) : DiscreteTopology (DiscreteCopy Z) := ⟨rfl⟩

def coarse (X : Type) [TopologicalSpace X] : C(DiscreteCopy X,X) :=
  ⟨DiscreteCopy.val,continuous_of_discreteTopology⟩

variable (p : C(E,X)) {U V : Opens (DiscreteCopy X)}

def piece (U : Opens (DiscreteCopy X)) : Set E := {x | DiscreteCopy.mk (p x) ∈ U}
abbrev baseSet (U : Opens (DiscreteCopy X)) : Set X := piece (.id X) U

def incl (e : V ≤ U) : C(piece p V,piece p U) :=
  ⟨fun x => ⟨x,e x.property⟩,continuous_subtype_val.subtype_mk _⟩

def restrict (U : Opens (DiscreteCopy X)) : C(piece p U,baseSet U) :=
  ⟨fun x => ⟨p x,x.property⟩,(p.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem restrict_surjective (hp : Surjective p) (U) : Surjective (restrict p U) := by
  rintro ⟨x,hx⟩
  obtain ⟨y,rfl⟩ := hp x
  exact ⟨⟨y,hx⟩,rfl⟩

def topHomeo : (piece p ⊤) ≃ₜ E where
  toFun := Subtype.val
  invFun y := ⟨y,trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

@[implicit_reducible] def blocks : Presheaf (DiscreteCopy X) where
  sections U := cochainComplex (piece p U)
  res e := cochainComplex.pullbackHom (incl p e)
  self _ a := cochainComplex.pull_id a
  trans _ _ a := (cochainComplex.pull_comp _ _ a).symm

theorem blocks_flabb [MetrizableSpace E] :
    ((blocks p).push (coarse X)).Flabby :=
  (cochainComplex.presheaf_flabby E).push p

theorem blocks_safe : ((blocks p).push (coarse X)).BoundedBelow :=
  (cochainComplex.presheaf_safe E).push p

abbrev base (X : Type) [TopologicalSpace X] := blocks (.id X)

theorem natural (e : V ≤ U) (a) :
    cochainComplex.pull (incl p e) (cochainComplex.pull (restrict p U) a) =
    cochainComplex.pull (restrict p V) (cochainComplex.pull (incl (.id X) e) a) :=
  (cochainComplex.pull_comp _ _ _).symm.trans (cochainComplex.pull_comp (incl (.id X) e) (restrict p V) a)

@[implicit_reducible] def restriction : (base X).Map (blocks p) where
  onSections U := cochainComplex.pullbackHom (restrict p U)
  comm := natural p

abbrev relBlocks := (restriction p).cone

theorem rel_res (e : V ≤ U) (z) :
    (relBlocks p).res e z =
      (cochainComplex.pull (incl (.id X) e) z.1,cochainComplex.pull (incl p e) z.2) := rfl

theorem period_natural (e : V ≤ U) (z : relativeComplex (restrict p U)) (hz dz) (z' hz' dz')
    (h : (relBlocks p).res e z = z') (a : cochainComplex (baseSet U)) :
    (relBlocks p).res e (period (restrict p U) z hz dz a) =
    period (restrict p V) z' hz' dz' (cochainComplex.pull (incl (.id X) e) a) := by
  rw [period_apply,period_apply,← h,rel_res,rel_res]
  apply Prod.ext
  · exact map_mul ..
  · change cochainComplex.pull (incl p e) (z.2 * cochainComplex.pull (restrict p U) a) =
      cochainComplex.pull (incl p e) z.2 * cochainComplex.pull (restrict p V) (cochainComplex.pull (incl (.id X) e) a)
    rw [map_mul,natural]

def periodic (z : relBlocks p ⊤) (hz : (relBlocks p ⊤).HasDegree 2 z)
    (dz : (relBlocks p ⊤).d z = 0) :
    ((base X).shift 2).Map (relBlocks p) where
  onSections W := period (restrict p W) ((relBlocks p).res le_top z)
    (((relBlocks p).res le_top).maps_hasDegree hz)
    (((relBlocks p).res le_top).dx dz)
  comm e a := period_natural p e _ _ _ _ _ _ ((relBlocks p).trans le_top e z) a

theorem periodic_top (z hz dz) :
    periodic p z hz dz ⊤ = period (restrict p ⊤) z hz dz := by
  apply RationalComplex.Hom.ext
  intro a
  simp only [periodic]
  rw [period_apply,period_apply,Presheaf.self]

theorem periodic_exists [ContractibleSpace E] (hp : Surjective p) (hx : PolynomialGenerator X) :
    ∃ f : ((base X).shift 2).Map (relBlocks p), (f ⊤).QuasiIso := by
  let : ContractibleSpace (piece p ⊤) := (topHomeo p).contractibleSpace_iff.mpr inferInstance
  obtain ⟨z,hz,dz,hi⟩ := period_exists (restrict p ⊤) (restrict_surjective p hp _)
    (hx.homeo (topHomeo (.id X)))
  exact ⟨periodic p z hz dz,by rw [periodic_top]; exact hi⟩

theorem pull_from_small (r : C(E,X)) [ContractibleSpace X] [Nonempty E] (n) :
    (cochainComplex.pullbackHom r).InjectiveAt n := by
  intro a _ h
  let y := Classical.arbitrary E
  rw [H.eq_smul_point_of_contractible a (r y)]
  change (H.point a ∘ r) y • _ = _
  change H.pull r a = 0 at h
  rw [← H.point_pull,h,map_zero,Pi.zero_apply,zero_smul]

/-- Constancy of cohomology over windows with contractible bases. -/
structure LocallyStable (B : Presheaf.LocalBasis (coarse X)) : Prop where
  surj : Surjective p
  small : ∀ W : B.Index, ContractibleSpace (baseSet W.val)
  stable : (blocks p).LocalDescent B

namespace LocallyStable
variable [MetrizableSpace X]
variable {p} {B : Presheaf.LocalBasis (coarse X)} (h : LocallyStable p B)
include h

omit [MetrizableSpace X] in
theorem base_top (W : B.Index) (n) :
    ((base X).res (le_top (a := W.val))).SurjectiveAt n := by
  let := h.small W
  exact pull_surj' (incl (.id X) le_top) n

theorem base_stable : (base X).LocalDescent B where
  flabby := blocks_flabb _
  bounded_below := blocks_safe _
  spreads := Presheaf.spreads_of_top h.base_top
  separating W V e n := by
    let := h.small W
    let := h.small V
    exact pull_from_small (incl (.id X) e) n

theorem shift_stable (k : ℤ) : ((base X).shift k).LocalDescent B where
  flabby := h.base_stable.flabby.shift k
  bounded_below := h.base_stable.bounded_below.shift k
  spreads := Presheaf.spreads_of_top (fun W n =>
    (((base X).res le_top).shift_surjective k n).mpr (h.base_top W _))
  separating W V e n :=
    (((base X).res e).shift_injective k n).mpr (h.base_stable.separating W V e _)

theorem rel_stable : (relBlocks p).LocalDescent B := by
  refine (restriction p).cone_stable h.base_stable h.stable (fun W n => ?_)
  let := h.small W
  let : Nonempty (piece p W.val) :=
    let ⟨y,_⟩ := restrict_surjective p h.surj W.val (Classical.arbitrary _)
    ⟨y⟩
  exact pull_from_small (restrict p W.val) n

variable [PreconnectedSpace X] [ContractibleSpace E]

theorem bound_window (hx : VanishesAbove X 0) (W : B.Index) : VanishesAbove (piece p W.val) 0 := by
  let : ContractibleSpace (piece p ⊤) := (topHomeo p).contractibleSpace_iff.mpr inferInstance
  have ht : (restriction p ⊤).QuasiIso :=
    pull_iso (restrict p ⊤) (restrict_surjective p h.surj _) (hx.homeo (topHomeo (.id X)))
  have hw := (restriction p).iso_localBasis h.base_stable h.stable ht W
  let := h.small W
  intro n hn b hb
  obtain ⟨a,ha,eq⟩ := hw.surj n b hb
  have az : a = 0 := z_contractible (X := baseSet W.val) n hn.ne' a ha
  exact eq.symm.trans (by rw [az]; exact map_zero _)

theorem poly_window (hx : PolynomialGenerator X) (W : B.Index) : VanishesAbove (piece p W.val) 1 := by
  obtain ⟨f,hf⟩ := periodic_exists p h.surj hx
  have hw := f.iso_localBasis (h.shift_stable 2) h.rel_stable hf W
  let := h.small W
  intro n hn b hb
  let g := restriction p W.val
  -- The relative cohomology vanishes in degree n+1 by periodicity.
  have hz : g.cone.Vanishes (n+1) := by
    intro c hc
    obtain ⟨a,ha,eq⟩ := hw.surj (n+1) c hc
    have z := z_contractible (X := baseSet W.val) (n+1-2) (by omega)
    have az : a = 0 := ((cochainComplex _).shift_vanishes 2 (n+1)).mpr z a ha
    exact eq.symm.trans (by rw [az]; exact map_zero _)
  obtain ⟨a,ha,eq⟩ := (g.atY_classHasDegree hb).mp (hz _ (g.classHasDegree_send hb))
  have az : a = 0 := z_contractible (X := baseSet W.val) n (by omega) a ha
  exact eq.symm.trans (by rw [az]; exact map_zero _)

end LocallyStable
end Yamabe.Continuation.RationalCohomology.Hirsch

end

end

end OAI
