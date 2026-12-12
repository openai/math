module

public import OAI.NumberTheory.Transcendence.Geo.SA.EffBaseDefs
public import OAI.NumberTheory.Transcendence.Geo.SA.EffEnum
public import OAI.NumberTheory.Transcendence.Geo.SA.Scheme
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.RegAPI

/-! # Effective semialgebraic geometry of schemes

Interface `AnSA`. See also
`MumfordTate.EffAG` (`AG` algorithms on schemes),
`EffScheme` (meaning of `esa` with values in complex points),
`EffBaseDefs` (`EBASE R s`: point `s : (Sp R).pt ℂ` with
`baseExact s` via `exactC` on ring elements; `baseFamily` for varying
base point), and `EffEnum`, `EffBasic`, `Eff.Tactic`
(semialgebraic algorithms; tactics `eff`, `esa_eff`).

Use with `[AnSA] [AG]`.

* `spaceData` of complex points. At a base point, or over a probe
  with `baseFamily`.
* Describe a map into points by equations on names, and conversely.
* Test membership in open sets, evaluate sections.
* Functoriality for `fullMapData`. In particular morphisms and products
  in `SchFT`.
* Base point families in coordinates or as points.
* Exact maps in from algebraic points.

`AnCore` and `AnSpace` are the basic nodes; `AnSA` bundles these with
`ESATheory`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence.Effective
open Geo AGFrame


class AnCore : Prop where
  fromExact : Can (ALL z : ℂ, exactC z ⟶ₑ esaC z)
  toExact : Can (ALL z : ℂ, esaC z ⟶ₑ exactC z)

  -- Descriptions on names
  name : Can (ERING R, ESCH R X,
    esa (fun z : X.X.pt ℂ × (Vars X → ℂ) => names z.2 z.1))
  proj : Can (ERING R, ESCH R X, INPUT r,
    esa (fun x : X.X.pt ℂ => (X.π.pt x).toRingHom r))
  ofName : Can (ERING R, ESCH R X, ECODE T, ALL x : T → X.X.pt ℂ,
    baseFamily (fun t => X.π.pt (x t)) ⟶ₑ
    esa (fun z : T × (Vars X → ℂ) => names z.2 (x z.1)) ⟶ₑ esa x)

  -- Algebraic geometry
  openMem : Can (ERING R, ESCH R X, INPUT U : X.X.Opens,
    esa (fun x : X.X.pt ℂ => x.support ∈ U))
  setMem : Can (ERING R, ESCH R X, ALL s, setData X s ⟶ₑ
    esa (fun x : X.X.pt ℂ => x.support ∈ s))
  rawEval : Can (ERING R, ESCH R X, ECODE T, SAINPUT x : T → X.X.pt ℂ,
    ALL (U : X.X.Opens) (_ : ∀ t, (x t).support ∈ U) (r : X.X.Raw), regData X U r ⟶ₑ
      esa (fun t => (x t).eval r))
  pt : Can (ERING R S, ESCH R X, ESCH S Y,
    ALL f, fullMapData X Y f ⟶ₑ esa (f.pt : X.X.pt ℂ → Y.X.pt ℂ))

attribute [effect] AnCore.name AnCore.proj AnCore.openMem AnCore.setMem AnCore.pt

/-- Total space over a probe, in the order used in `anProbe`. -/
abbrev AnProbe {R T : Type} [CommRing R] (X : SchFT R) (s : T → (Sp R).pt ℂ) :=
  {z : X.X.pt ℂ × T // X.π.pt z.1 = s z.2}

class AnSpace : Prop where
  probe : Can (ERING R, ESCH R X, ESPACE T,
    ALL s : C(T, (Sp R).pt ℂ), baseFamily s ⟶ₑ spaceData (AnProbe X s))

attribute [effect] AnSpace.probe

class AnSA : Prop extends AnCore, AnSpace, ESATheory

theorem AnSA.assemblyStep [AnCore] [AnSpace] [ESATheory] : AnSA := {}

namespace AnSA

/-! ### Base points -/

@[effect] lemma sp :
    Can (ERING R, ALL σ : R →+* ℂ, (INPUT r, exactC (σ r)) ⟶ₑ baseExact (Sp.pt σ)) := by
  eff_intro' R σ r
  rw [Sp.toRingHom_pt]
  eff

@[effect] lemma map_base :
    Can (ERING R S, EBASE R s, INPUT u : Sp R ⟶ Sp S, baseExact (u.pt s)) := by
  eff_intro' R S s u r
  rw [← Sp.map_pre u, Sp.map_pt, Sp.toRingHom_pt, RingHom.comp_apply]
  eff

@[effect] lemma map_family :
    Can (ERING R S, ECODE T, ALL s : T → (Sp R).pt ℂ, baseFamily s ⟶ₑ
      INPUT u : Sp R ⟶ Sp S, baseFamily (fun t => u.pt (s t))) := by
  eff_intro' R S T s u r
  rw [← Sp.map_pre u]
  simp only [Sp.map_pt, Sp.toRingHom_pt, RingHom.comp_apply]
  eff

@[effect] lemma sp_family :
    Can (ERING R, ECODE T, ALL σ : T → R →+* ℂ,
      (INPUT r, esa (fun t => σ t r)) ⟶ₑ baseFamily (fun t => Sp.pt (σ t))) := by
  eff_intro' R T σ r
  simp only [Sp.toRingHom_pt]
  eff


section
variable [AnCore]

@[effect] lemma base_esa :
    Can (ERING R, EBASE R s, INPUT r, esaC (s.toRingHom r)) := by
  eff_intro' R s r; eff_apply AnCore.fromExact; eff

variable [ESABase]

@[effect] lemma const_family :
    Can (ERING R, EBASE R s, ECODE T, baseFamily (fun _ : T => s)) := by
  esa_eff

lemma eval_family :
    Can (ERING R, ECODE T, ALL s : T → (Sp R).pt ℂ, baseFamily s ⟶ₑ
      ALL t, esaC t ⟶ₑ baseExact (s t)) := by
  eff_intro' R T s t r
  eff_apply AnCore.toExact
  esa_eff


omit [AnCore] in
lemma sa_family {R T : Type} [CommRing R] [IsNoetherianRing R] [ERep R] [SACoord T] [SACode T]
    (ht : Can (saData T)) {s : T → (Sp R).pt ℂ}
    (hr : Can (enumerate R)) (hs : Can (baseFamily s)) : SA ∅ s := by
  rw [SA.affine_iff]
  intro r
  have := Can.of_enumerate hr r
  esa_sa

omit [AnCore] [ESABase] in
lemma const_base {R : Type} [CommRing R] [ERep R]
    (hr : Can (enumerate R)) {s : (Sp R).pt ℂ} (hs : Can (baseExact s)) : SA.Const ∅ s := by
  rw [SA.const_sp_iff]
  intro r
  have := Can.of_enumerate hr r
  have : Can (exactC (s.toRingHom r)) := by eff
  obtain ⟨z,hz,_⟩ := can_eFind_iff.mp this
  rw [← hz]
  exact SA.complex_alg (mem_algebraicClosure_iff.mp (decodeComplex z).property)

/-- Type-specialized wrapper for points of the base object. -/
@[implicit_reducible] def asPt {R : Type} [CommRing R] (s : (Sp R).pt ℂ) :
    (base (Sp R)).X.pt ℂ := s


variable [SchAPI]

@[effect] lemma asPt_esa :
    Can (ERING R, ECODE T, ALL s : T → (Sp R).pt ℂ, baseFamily s ⟶ₑ
      esa (fun t => asPt (s t))) := by
  eff_intro' R T s
  eff_apply AnCore.ofName
  · eff
  · eff
  · esa_via s
    · eff
    · exact funext fun t => (Scheme.pt.pt_id (s t)).symm
  · eff_change esa (fun _ => True)
    esa_eff

@[effect] lemma esa_basePt :
    Can (ERING R, EBASE R s, esaC (basePt s)) := by
  eff_intro' R s
  eff_change esaC (asPt s)
  esa_eff

omit [ESABase] in
lemma base_toRingHom :
    Can (ERING R, INPUT r, esa (fun x : (base (Sp R)).X.pt ℂ => x.toRingHom r)) := by
  eff_intro' R r
  let X := base (Sp R)
  esa_via fun x => (X.π.pt x).toRingHom r
  · unfold X; esa_eff
  · exact funext fun x => congrArg (fun x : (Sp R).pt ℂ => x.toRingHom r)
      (Scheme.pt.pt_id x)
end

/-! ### Operations -/

variable [AnCore] [ESABase]

@[effect] lemma raw_top :
    Can (ERING R, ESCH R X, ALL r, regData X ⊤ r ⟶ₑ
      esa (fun x : X.X.pt ℂ => x.eval r)) := by
  eff_intro' R X r
  eff_apply AnCore.rawEval R X _ (fun x => x) ⊤ (fun _ => trivial)
  all_goals esa_eff

@[effect 1100] lemma section_eval :
    Can (ERING R, ESCH R X, INPUT (U : X.X.Opens) (s : Γ(X.X, U)),
      esa (fun x : X.X.pt ℂ => x.eval (X.X.rawOf U s))) := by
  classical
  eff_intro' R X U s
  esa_via fun x => if _ : x.support ∈ U then x.eval (X.X.rawOf U s) else 0
  · eff_apply esa.dif
    · esa_eff
    · eff_apply AnCore.rawEval R X _ Subtype.val U (fun x => x.property) <;> esa_eff
    · esa_eff
  · funext x
    split
    · rfl
    · rename_i h
      rw [Scheme.pt.eval_def, SA.rawOf_neg _ h, map_zero]

@[effect] lemma anOf :
    Can (ERING R S, ESCH R X, ESCH S Y,
      ALL (s : (Sp R).pt ℂ) (s' : (Sp S).pt ℂ) (f : X.X ⟶ Y.X),
        fullMapData X Y f ⟶ₑ ALL h, esa (f.anOf h : X.pt s → Y.pt s')) := by
  eff_intro' R S X Y s s' f h
  eff_change esa (fun x : X.pt s => f.pt x.val)
  esa_eff

@[effect] lemma sft_pt [FullMapAPI] :
    Can (ERING R, ESCH R X Y, ALL s : (Sp R).pt ℂ,
      INPUT f : X ⟶ Y, esa (f.pt : X.pt s → Y.pt s)) := by
  eff_intro' R X Y s f
  eff_change esa (fun x : X.pt s => f.hom.pt x.val)
  esa_eff

@[effect] lemma cart_pt [FullMapAPI] :
    Can (ERING R S, ESCH R X, ESCH S Y,
      INPUT (u : Sp R ⟶ Sp S) (a : Cart u X Y),
        ALL s : (Sp R).pt ℂ, esa (a.pt : X.pt s → Y.pt (u.pt s))) := by
  eff_intro' R S X Y u a s
  eff_change esa (fun x : X.pt s => a.hom.pt x.val)
  esa_eff


lemma fiber_ofName :
    Can (ERING R, ESCH R X, EBASE R s, ECODE T, ALL x : T → X.pt s,
      esa (fun z : T × (Vars X → ℂ) => names z.2 (x z.1).val) ⟶ₑ esa x) := by
  eff_intro' R X s T x
  eff_change esa (fun t => (x t).val)
  eff_apply AnCore.ofName
  · eff
  · eff
  · esa_via fun _ => s
    · esa_eff
    · exact funext fun t => (x t).property.symm
  · eff


/-! ### Algebraic points -/

@[effect] lemma map_family_point [SchAPI] [PointAPI] :
    Can (ERING R A, ESCH R X,
      ALL x : X.X.pt A, pointData X x ⟶ₑ
        ECODE T, ALL σ : T → A →+* ℂ, (INPUT a, esa (fun t => σ t a)) ⟶ₑ
          esa (fun t => x.map (σ t))) := by
  eff_intro' R A X x T σ
  eff_have : esa (fun s : (base (Sp A)).X.pt ℂ => x.hom.pt s)
  · esa_eff
  eff_change esa (fun t => x.hom.pt (asPt (Sp.pt (σ t))))
  esa_eff

@[effect 1100] lemma map_point [SchAPI] [PointAPI] :
    Can (ERING R A, ESCH R X, ALL (σ : A →+* ℂ) (x : X.X.pt A),
      (INPUT a, exactC (σ a)) ⟶ₑ pointData X x ⟶ₑ esaC (x.map σ)) := by
  eff_intro' R A X σ x
  eff_apply map_family_point
  · eff
  · eff
  · eff
  · eff
  · eff_intro' a; eff_apply AnCore.fromExact; eff

@[effect] lemma map_sft_point [SchAPI] [PointAPI] :
    Can (ERING R A, ESCH R X, ALL (s : (Sp R).pt A) (σ : A →+* ℂ),
      getE s.hom ⟶ₑ (INPUT a, exactC (σ a)) ⟶ₑ
        INPUT x : X.pt s, esaC (x.map σ)) := by
  eff_intro' R A X s σ x
  eff_change esaC (x.val.map σ)
  esa_eff

omit [AnCore] [ESABase] in
@[effect] lemma base_map :
    Can (ERING R A, ALL (s : (Sp R).pt A) (σ : A →+* ℂ),
      getE s.hom ⟶ₑ (INPUT a, exactC (σ a)) ⟶ₑ baseExact (s.map σ)) := by
  eff_intro' R A s σ
  eff_change baseExact (s.hom.pt (Sp.pt σ))
  eff


/-! ### Spaces -/

variable [AnSpace]

@[effect] lemma fiber :
    Can (ERING R, ESCH R X, EBASE R s, spaceData (X.pt s)) := by
  eff_intro' R X s
  let c := ContinuousMap.const Unit s
  let e : X.pt s ≃ₜ AnProbe X c :=
    { toFun x := ⟨(x.val, ()), x.property⟩
      invFun y := ⟨y.val.1,y.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
      continuous_invFun := continuous_subtype_val.fst.subtype_mk _ }
  eff_have : baseFamily c
  · eff_change baseFamily (fun _ : Unit => s)
    esa_eff
  eff_apply spaceData.of_homeomorph _ _ e
  · exact SA.subtype_iff.mpr (by
      change SA ∅ (fun x : X.pt s => (x.val,()))
      sadef)
  · exact SA.subtype_iff.mpr (by
      change SA ∅ (fun x : AnProbe X c => x.val.1)
      sadef)
  · esa_eff
  · eff_change esa (fun x : X.pt s => (x.val, ()))
    esa_eff
  · eff_change esa (fun x : AnProbe X c => x.val.1)
    esa_eff


section
variable [SchAPI] [FullMapAPI]

@[effect] lemma prod :
    Can (ERING R, ESCH R X Y, EBASE R s,
      esa (prodPtEquiv X Y s) ∧ₑ esa (prodPtEquiv X Y s).symm) := by
  eff_intro' R X Y s
  eff_have : esa (prodPtEquiv X Y s)
  · eff_change esa (fun x : (X.prod Y).pt s => ((X.fst Y).pt x, (X.snd Y).pt x))
    esa_eff
  eff_split
  · eff
  · eff_apply esa.equiv_symm <;> esa_eff

omit [SchAPI] in
@[effect] lemma cart :
    Can (ERING R S, ESCH R X, ESCH S Y,
      INPUT (u : Sp R ⟶ Sp S) (a : Cart u X Y), EBASE R s,
        esa (a.ptEquiv s) ∧ₑ esa (a.ptEquiv s).symm) := by
  eff_intro' R S X Y u a s
  eff_have : esa (a.ptEquiv s)
  · eff_change esa (fun x : X.pt s => a.pt x)
    esa_eff
  eff_split
  · eff
  · eff_apply esa.equiv_symm <;> esa_eff

end
end AnSA

namespace AnSA

/-! ### The standard embeddings of ℚ and number fields -/

@[effect 1100] lemma incl_exact :
    Can (ALL K : IntermediateField ℚ ℂ,
      INPUT x : K, exactC (algebraMap K ℂ x)) := by
  eff_intro' K x
  eff_change getE x
  eff

@[effect 1100] lemma rat_exact [AnCore] [ESABase] :
    Can (INPUT x : ℚ, exactC (algebraMap ℚ ℂ x)) := by
  eff_intro' x
  eff_apply AnCore.toExact
  simp only [eq_ratCast]
  esa_eff


/-! ### Finding algebraic points -/

lemma exists_point [SA.QE] {R : Type} [CommRing R] {X : SchFT R} {s : (Sp R).pt qbar}
    (x : X.pt (s.map (algebraMap qbar ℂ))) (hx : SA.Const ∅ x) :
    ∃ y : X.pt s, y.map (algebraMap qbar ℂ) = x := by
  obtain ⟨y,hy⟩ := (SA.pt_const_iff x.val).mp hx.val
  have hp := x.property
  rw [← hy, Scheme.pt.pt_map] at hp
  have h := congrArg Scheme.pt.toRingHom hp
  rw [Sp.toRingHom_map, Sp.toRingHom_map] at h
  exact ⟨⟨y, Sp.ptEquiv.injective <| RingHom.ext fun r =>
    (algebraMap qbar ℂ).injective (DFunLike.congr_fun h r)⟩, Subtype.ext hy⟩


lemma find_point [AnSA] [SchAPI] [PointAPI] :
    Can (enumField qbar ⟶ₑ
      ERING R, ESCH R X,
        ALL s : (Sp R).pt qbar, getE s.hom ⟶ₑ
        ALL x : X.pt (s.map (algebraMap qbar ℂ)), esaC x ⟶ₑ
        FIND y : X.pt s, y.map (algebraMap qbar ℂ) = x) := by
  eff_intro' R X s x
  eff_search
  · exact exists_point x (by esa_sa)
  · eff
  · eff_intro' y
    eff_apply can_semi_of_decide
    eff_apply esa.decide
    esa_eff
end AnSA

/-! ### Examples -/

example [AnSA] : Can (ERING R, ESCH R X, EBASE R s, enumerate (SAPoint (X.pt s))) := by
  esa_eff

example [AnSA] [SchAPI] [FullMapAPI] :
    Can (ERING R, ESCH R X Y, EBASE R s, INPUT f : X ⟶ Y,
      getE (Function.Bijective (f.pt : X.pt s → Y.pt s))) := by
  eff_intro' R X Y s f
  eff_apply esa.decide
  unfold Function.Bijective Function.Injective Function.Surjective
  esa_eff

end OAI.NumberTheory.Transcendence.Effective
