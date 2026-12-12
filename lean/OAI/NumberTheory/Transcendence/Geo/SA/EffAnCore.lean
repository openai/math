module

public import OAI.NumberTheory.Transcendence.Geo.SA.EffAn
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.AffineAPI
import OAI.NumberTheory.Transcendence.Eff.Exact

/-! # Effective semialgebraicity on complex points

Description of the core procedures for the analytification interface.

* Maps **out** of points: can describe on names (final structure).
  Examples: coordinates over the base, chart stamps.
* Maps **in**: can give the base and the relation on names.
* The relation (point, name) has a description too, via stamps.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Effective.AnProcedure
open Geo AGFrame

section
variable [ESABase]

lemma holds :
    Can (ERING R, ECODE T,
      ALL (ι : Type) [ERep ι] (σ : T → R →+* ℂ),
        (INPUT r, esa (fun t => σ t r)) ⟶ₑ
        SAINPUT a : T → ι → ℂ, INPUT p,
          esa (fun t => PP.holds p (σ t) (a t))) := by
  unfold PP.holds PP.clauseHolds
  esa_eff

lemma predicate :
    Can (ERING R, ECODE T,
      ALL (ι : Type) [ERep ι] (p : PP.Pred R ι) (σ : T → R →+* ℂ),
        epp p ⟶ₑ (INPUT r, esa (fun t => σ t r)) ⟶ₑ
        SAINPUT a : T → ι → ℂ,
          esa (fun t => p (σ t) (a t))) := by
  eff_intro' R T ι p σ +k a
  eff_obtain d hd := k
  esa_via fun t => PP.holds d (σ t) (a t)
  · eff_apply holds <;> eff
  · ext; exact hd _ _

-- Coordinate maps on CName by initiality: the paired map is effective
-- just as the identity, since the domain and codomain share query type.
@[local effect] lemma cn :
    Can (ERING R, ESCH R X,
      esa (fun u : CName X => u.name) ∧ₑ
      (INPUT r, esa (fun u : CName X => u.base r))) := by
  eff_intro' R X
  eff_have : esa (fun u : CName X => ((u.base : R → ℂ), u.name))
  · eff_change esa (fun u : CName X => u)
    eff
  eff_split
  · eff_apply esa.snd _ (R → ℂ) _ (fun u : CName X => ((u.base : R → ℂ), u.name))
    eff
  · eff_have : esa (fun u : CName X => (u.base : R → ℂ))
    · eff_apply esa.fst _ _ _ (fun u : CName X => ((u.base : R → ℂ), u.name))
      eff
    esa_eff

/-- Finality: a description on names suffices. -/
lemma desc :
    Can (ERING R, ESCH R X, ECODE Y, ALL f : X.X.pt ℂ → Y,
      esa (fun u : CName X => f u.pt) ⟶ₑ esa f) := by
  eff_intro' R X Y f
  eff_apply esa.of_eval
  eff_intro q
  let v : SACode.vars (X.X.pt ℂ) :=
    SACode.PushVar.mk (fun x => SACode.eval (f x) q)
  eff_change esa (fun x => SACode.eval x v)
  eff_apply esa.query _ _ (fun x => x) v
  · eff
  · eff_change esa (fun u : CName X => SACode.eval (f u.pt) q)
    esa_eff

@[local effect] lemma proj :
    Can (ERING R, ESCH R X, INPUT r,
      esa (fun x : X.X.pt ℂ => (X.π.pt x).toRingHom r)) := by
  eff_intro' R X r
  eff_apply desc
  · eff
  · eff
  · eff_change esa (fun u : CName X => u.base r)
    esa_eff

lemma ofName :
    Can (ERING R, ESCH R X, ECODE T, ALL x : T → X.X.pt ℂ,
      baseFamily (fun t => X.π.pt (x t)) ⟶ₑ
      esa (fun z : T × (Vars X → ℂ) => names z.2 (x z.1)) ⟶ₑ esa x) := by
  eff_intro' R X T x
  eff_apply esa.of_eval
  eff_intro (q,k)
  eff_change esa (fun u : CName X => SACode.eval u.pt q) at k
  let S := {z : T × (Vars X → ℂ) // names z.2 (x z.1)}
  let u (z : S) : CName X := ⟨x z.val.1, z.val.2, z.property⟩
  eff_have : esa u
  · eff_change esa (fun z : S =>
      (((X.π.pt (x z.val.1)).toRingHom : R → ℂ), z.val.2))
    eff_apply esa.pair
    · eff_apply esa.pi
      esa_eff
    · esa_eff
  let f (w : CName X) := SACode.eval w.pt q
  eff_change esa f at k
  eff_apply esa.real_graph
  esa_via fun z => ∃ b, ∃ h : names b (x z.1), f (u ⟨(z.1,b),h⟩) = z.2
  · esa_eff
  · ext z
    obtain ⟨b,h⟩ := exists_name (x z.1)
    exact ⟨fun ⟨_,_,e⟩ => e, fun e => ⟨b,h,e⟩⟩

/-! ## Affine chart stamps -/

section
omit [ESABase]

public section

variable {R : Type} [CommRing R] {X : SchFT R} (c : AGChart X)

/-- Encoding a chart's coordinates and membership at once. -/
@[expose] def stamp : X.X.pt ℂ → ℝ × (Fin c.P.n → ℂ) :=
  SA.Affine.stamp c.f.hom c.P.eqns.gen

lemma stamp_apply (y : c.P.obj.X.pt ℂ) :
    stamp c (c.f.hom.pt y) = Stamp.compress (c.P.atPt y) :=
  SA.Affine.stamp_apply c.f.hom c.P.eqns.gen y

lemma outside (x : X.X.pt ℂ) (h : x ∉ Set.range c.f.hom.pt) :
    stamp c x = 0 := by
  rw [Scheme.pt.mem_range_pt_iff] at h
  rw [stamp, SA.Affine.stamp, dite_eq_right h]

lemma decode {n : ℕ} (z : Fin n → ℂ) :
    (Stamp.compress z).1⁻¹ • (Stamp.compress z).2 = z :=
  inv_smul_smul₀ (Stamp.fst_ne z) z

lemma inj_stamp (x : X.X.pt ℂ) (y : c.P.obj.X.pt ℂ)
    (hb : c.P.obj.π.pt y = X.π.pt x)
    (h : stamp c x = Stamp.compress (c.P.atPt y)) : x = c.f.hom.pt y := by
  by_cases hx : x ∈ Set.range c.f.hom.pt
  · obtain ⟨z,rfl⟩ := hx
    rw [stamp_apply] at h
    rw [← Scheme.pt.pt_comp, c.f.over] at hb
    congr 1
    apply c.P.pt_ext hb.symm
    rw [← decode (c.P.atPt z), h, decode]
  · rw [outside c x hx] at h
    exact (Stamp.fst_ne _ (congrArg Prod.fst h.symm)).elim
end

variable {R : Type} [CommRing R] {X : SchFT R} [AGFrame X] (c : AGChart X)

/-- Chart graph: tuple a gives coordinates in this chart,
tuple b names the point. -/
def chart (σ : R →+* ℂ) (a : Fin c.P.n → ℂ) (b : Vars X → ℂ) : Prop :=
  graph c.f σ (Sum.elim a b)

lemma chart_iff (x : X.X.pt ℂ) (a) (b) :
    chart c (X.π.pt x).toRingHom a b ↔
      ∃ y : c.P.obj.X.pt ℂ, c.P.obj.π.pt y = X.π.pt x ∧
        a = c.P.atPt y ∧ names b (c.f.hom.pt y) := by
  unfold chart AGFrame.graph
  rw [Sp.pt_toRingHom]
  rfl

lemma stamp_of_chart (u : CName X) (a) (h : chart c u.base a u.name) :
    stamp c u.pt = Stamp.compress a := by
  obtain ⟨y,hb,rfl,hn⟩ := (chart_iff c u.pt ..).mp h
  have t : u.pt = c.f.hom.pt y :=
    AGFrame.unique (by rw [← Scheme.pt.pt_comp, c.f.over, hb]) u.names hn
  rw [t, stamp_apply]

lemma stamp_none (u : CName X) (h : ¬∃ a, chart c u.base a u.name) :
    stamp c u.pt = 0 := by
  apply outside
  rintro ⟨y,t⟩
  exact h ⟨_, (chart_iff c u.pt ..).mpr
    ⟨y, by rw [← t, ← Scheme.pt.pt_comp, c.f.over], rfl, by rw [t]; exact u.names⟩⟩
end

@[local effect] lemma compress :
    Can (INPUT n : ℕ, esa (Stamp.compress (E := Fin n → ℂ))) := by
  unfold Stamp.compress
  esa_eff

@[local effect] lemma chart_can :
    Can (ERING R, ESCH R X, INPUT c : AGChart X, ECODE T,
      ALL σ : T → R →+* ℂ, (INPUT r, esa (fun t => σ t r)) ⟶ₑ
      SAINPUT a : T → Fin c.P.n → ℂ, SAINPUT b : T → Vars X → ℂ,
        esa (fun t => chart c (σ t) (a t) (b t))) := by
  eff_intro' R X c T σ a b
  eff_apply predicate R T _ (graph c.f) σ (fun t => Sum.elim (a t) (b t))
  · eff
  · eff_change getE c.f
    eff
  · eff
  · esa_eff

public lemma stamp_can :
    Can (ERING R, ESCH R X, INPUT c : AGChart X, esa (stamp c)) := by
  eff_intro' R X c
  eff_apply desc
  · eff
  · eff
  eff_apply esa.of_graph
  · eff
  esa_via fun z =>
    (∀ a, chart c z.1.base a z.1.name → Stamp.compress a = z.2) ∧
    ((¬ ∃ a, chart c z.1.base a z.1.name) → 0 = z.2)
  · esa_eff
  · ext ⟨u,p⟩
    dsimp
    constructor
    · rintro ⟨h,h'⟩
      by_cases t : ∃ a, chart c u.base a u.name
      · obtain ⟨a,t⟩ := t
        exact (stamp_of_chart _ _ _ t).trans (h a t)
      · exact (stamp_none _ _ t).trans (h' t)
    · rintro rfl
      exact ⟨fun _ t => (stamp_of_chart _ _ _ t).symm, fun t => (stamp_none _ _ t).symm⟩

attribute [local effect] stamp_can

variable [AffineAPI]

@[local effect] lemma name :
    Can (ERING R, ESCH R X,
      esa (fun z : X.X.pt ℂ × (Vars X → ℂ) => names z.2 z.1)) := by
  eff_intro' R X
  eff_obtain d := can_element (AGAtlas X) inferInstance
  · eff
  esa_via fun z => ∃ i a,
    stamp (d.chart i) z.1 = Stamp.compress a ∧
    chart (d.chart i) (X.π.pt z.1).toRingHom a z.2
  · esa_eff
  · ext ⟨x,b⟩
    dsimp
    constructor
    · rintro ⟨i,a,h,k⟩
      obtain ⟨y,hb,rfl,hn⟩ := (chart_iff _ x ..).mp k
      rwa [inj_stamp _ x y hb h]
    · intro hn
      obtain ⟨i,y,rfl⟩ := d.cover_pt x
      exact ⟨i, _, stamp_apply _ y, (chart_iff ..).mpr
        ⟨y, by rw [← Scheme.pt.pt_comp, (d.chart i).f.over], rfl, hn⟩⟩

/-- Recognize any predicate on points by its pullback to names. -/
lemma byNames :
    Can (ERING R, ESCH R X, ECODE T, SAINPUT x : T → X.X.pt ℂ,
      ALL p : T → X.X.pt ℂ → Prop,
        esa (fun z : T × (Vars X → ℂ) => ∃ y : X.X.pt ℂ,
          X.π.pt y = Sp.pt (X.π.pt (x z.1)).toRingHom ∧
          names z.2 y ∧ p z.1 y) ⟶ₑ esa (fun t => p t (x t))) := by
  eff_intro' R X T x p +h
  let q (t : T) a := ∃ y : X.X.pt ℂ,
    X.π.pt y = Sp.pt (X.π.pt (x t)).toRingHom ∧ names a y ∧ p t y
  eff_change esa (fun z : T × (Vars X → ℂ) => q z.1 z.2) at h
  esa_via fun t => ∃ a, names a (x t) ∧ q t a
  · esa_eff
  · ext t
    simp only [q, Sp.pt_toRingHom]
    constructor
    · rintro ⟨_, h₁, _, e, h₂, h₃⟩
      rwa [← AGFrame.unique e h₂ h₁]
    · obtain ⟨a,h⟩ := exists_name (x t)
      exact fun hp => ⟨a,h,_,rfl,h,hp⟩

lemma openMem :
    Can (ERING R, ESCH R X, INPUT U : X.X.Opens,
      esa (fun x : X.X.pt ℂ => x.support ∈ U)) := by
  eff_intro' R X U
  eff_apply byNames R X _ (fun x => x) (fun _ y => y.support ∈ U)
  · eff
  · eff
  · eff
  eff_apply predicate R (X.X.pt ℂ × (Vars X → ℂ)) _ (onOpen X U)
    (fun z => (X.π.pt z.1).toRingHom) (fun z => z.2)
  · eff
  · eff_change getE U; eff
  · esa_eff
  · esa_eff

lemma setMem :
    Can (ERING R, ESCH R X, ALL s, setData X s ⟶ₑ
      esa (fun x : X.X.pt ℂ => x.support ∈ s)) := by
  eff_intro' R X s +k
  eff_unbox at k
  eff_obtain _ d hd := k
  eff_apply byNames R X _ (fun x => x) (fun _ y => y.support ∈ s)
  · eff
  · eff
  · eff
  esa_via fun z => PP.holds d (X.π.pt z.1).toRingHom z.2
  · eff_apply holds <;> esa_eff
  · ext; exact hd _ _

lemma rawEval :
    Can (ERING R, ESCH R X, ECODE T, SAINPUT x : T → X.X.pt ℂ,
      ALL (U : X.X.Opens) (_ : ∀ t, (x t).support ∈ U) (r : X.X.Raw),
        regData X U r ⟶ₑ esa (fun t => (x t).eval r)) := by
  eff_intro' R X T x U m r
  eff_apply esa.via_graph T ℂ (fun t => (x t).eval r)
    (fun t b => (x t).support ∈ U ∧ (x t).eval r = b) (by simp [m])
  · eff
  eff_apply byNames R X (T × ℂ) (fun z => x z.1)
    (fun z y => y.support ∈ U ∧ y.eval r = z.2)
  · eff
  · eff
  · esa_eff
  eff_apply predicate R ((T × ℂ) × (Vars X → ℂ)) _ (regGraph X U r)
    (fun z => (X.π.pt (x z.1.1)).toRingHom)
    (fun z => Sum.elim z.2 (fun _ => z.1.2))
  · eff
  · eff_change regData X U r; eff
  · esa_eff
  · esa_eff

lemma pt :
    Can (ERING R S, ESCH R X, ESCH S Y,
      ALL f, fullMapData X Y f ⟶ₑ esa (f.pt : X.X.pt ℂ → Y.X.pt ℂ)) := by
  eff_intro' R S X Y f
  eff_apply ofName
  · eff
  · eff
  · eff_intro r
    simp only [← Scheme.pt.pt_comp, ← Scheme.pt.evalΓ_adj,
      ← Scheme.pt.eval_rawOf_top]
    eff_apply rawEval R X _ (fun x => x) ⊤ (fun _ => trivial)
    · eff
    · eff
    · eff
    · eff_change getE (Sp.adj (f ≫ Y.π) r)
      eff
  eff_apply byNames R X (X.X.pt ℂ × (Vars Y → ℂ)) (fun z => z.1)
    (fun z y => names z.2 (f.pt y))
  · eff
  · eff
  · eff
  eff_apply predicate R ((X.X.pt ℂ × (Vars Y → ℂ)) × (Vars X → ℂ)) _
    (mapGraph X Y f)
    (fun z => (X.π.pt z.1.1).toRingHom)
    (fun z => Sum.elim z.2 z.1.2)
  · eff
  · eff_change mapData X Y f; eff
  · esa_eff
  · esa_eff

end

public theorem assemblyStep [ESATheory] [AffineAPI] : AnCore where
  fromExact := can_esa_of_exactC
  toExact := can_exactC_of_esa
  name := name
  proj := proj
  ofName := ofName
  openMem := openMem
  setMem := setMem
  rawEval := rawEval
  pt := pt

end OAI.NumberTheory.Transcendence.Effective.AnProcedure
