module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Costume
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Air
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Recast
import OAI.NumberTheory.Langlands.AG.Sturdy

/-!
# Recasting on the same underlying space
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

namespace Crewed

section
variable {X : Space R.k} {l : ℕ∞} {p q : X ⟶ S.inputs}

lemma act_unique {A : Reframe l p} {B : Reframe l q}
    (h : A.Equivariant B (𝟙 X)) :
    p = q ∧ A ≍ B := by
  have e : q = p := hom_ext fun _ => h.inputs
  subst q
  refine ⟨rfl, heq_of_eq ?_⟩
  obtain ⟨a,_⟩ := A
  obtain ⟨b,_⟩ := B
  have : @a = @b := by funext _ _ _ _; exact h.act ..
  subst b
  rfl

end

lemma model_unique [AirAPI S] {X Y : Model O T}
    (x : X.Valid) (y : Y.Valid) (e : X.jobLift = Y.jobLift) :
    X = Y := by
  obtain ⟨U,f,p,A,_⟩ := X
  obtain ⟨V,g,q,B,_⟩ := Y
  cases e
  obtain ⟨h,-⟩ := x.exists_map y (f := .refl _) (g := 𝟙 U) rfl rfl
  obtain ⟨rfl,h⟩ := act_unique h
  cases eq_of_heq h
  rfl


variable [ClimateAPI S]

section
variable {X : Model O T} (x : X.farm.Climate)

include x

lemma yielding_bare (d : VDivR X.farm.param) :
    X.Yielding d ↔ ∃ n : ℕ, 0 < n ∧ ∃ L : VLine X.farm.job.param,
      n • (-VDivR.bare d) = RealCoeff.of L.div ∧ RelAmple X.map L.line.val := by
  constructor
  · rintro ⟨n,h,L,e,a⟩
    have g := congrArg VDivR.bare e
    erw [map_nsmul,map_neg, VDivR.bare_of,VDiv.bare,VDiv.barePull,VDiv.pull_div] at g
    exact ⟨n,h,_,g,a⟩
  · rintro ⟨n,h,L,e,a⟩
    obtain ⟨V,hv,b⟩ := x.vertical L
    refine ⟨n,h,V,x.bareR.1 ?_,hv.symm ▸ a⟩
    rw [map_nsmul,map_neg,VDivR.bare_of,b]
    exact e

lemma rational_bare {d : VDivR X.farm.param} :
    RealCoeff.Rational (VDivR.bare d) ↔ RealCoeff.Rational d := by
  refine ⟨?_, fun h => h.map _⟩
  rintro ⟨n,h,z,e⟩
  obtain ⟨a,rfl⟩ := x.bare.2 z
  exact ⟨n,h,a,x.bareR.1 (by rw [map_nsmul,e,VDivR.bare_of])⟩

lemma eff_bare {d : VDivR X.farm.param} :
    VDivR.Eff (VDivR.bare d) ↔ VDivR.Eff d :=
  ⟨fun h => (VDivR.eff_bare ((rational_bare x).mp h.rational)).mp h,
    fun h => (VDivR.eff_bare h.rational).mpr h⟩

lemma supp_bare {d : VDivR X.farm.param} (h : VDivR.Eff d) :
    VDivR.supp (VDivR.bare d) = VDivR.supp d := by
  erw [VDivR.bare,VDivR.barePull,h.supp_pull x.good.toRegular]
  · ext; rw [Set.mem_preimage,ptMap_id]
  exact ⟨x.good.reduced,x.good.dense⟩

end

section
variable {k : Type} [CommRing k] {W : Space k} {G : GD W} {t : Parameter G}

lemma scalar_bare :
    VDivR.bare (VDivR.scalar t) = VDivR.scalar _ := by
  erw [VDivR.bare,VDivR.barePull, VDivR.pull_scalar _ _ 1,one_smul]
  intro A x; rw [pow_one]; rfl

lemma eval_bare (A : ValEnv k) (z : W A.R) (hz : t.val z ≠ 0) (d : VDivR t) :
    VDivR.eval (t := t.bare) A z hz (VDivR.bare d) = VDivR.eval A z hz d :=
  VDivR.eval_pull ..

end

namespace Program

variable [LiftAPI R.toGround] {Y : O.job.Lift} {m : ℕ} (p : Program T N Y m)
  (h : ∀ u, (p.play u).farm.Climate) (u v : Tag T N)

abbrev strip : VDivR (p.play u).farm.param →ₗ[ℝ] VDivR Y.job.param := VDivR.bare

def cost : VDivR (p.play u).farm.param →ₗ[ℝ] VDivR (p.play v).farm.param :=
  (LinearEquiv.ofBijective (p.strip v) (h v).bareR).symm.toLinearMap.comp (p.strip u)

lemma strip_cost (d) :
    p.strip v (p.cost h u v d) = p.strip u d :=
  (LinearEquiv.ofBijective (p.strip v) (h v).bareR).apply_symm_apply _

lemma cost_rat {d} (r : RealCoeff.Rational d) :
    RealCoeff.Rational (p.cost h u v d) := by
  refine (rational_bare (h v)).mp ?_
  change RealCoeff.Rational (p.strip v _)
  rw [strip_cost]
  exact (rational_bare (h u)).mpr r

lemma cost_eff {d} (r : VDivR.Eff d) :
    VDivR.Eff (p.cost h u v d) := by
  refine (eff_bare (h v)).mp ?_
  change VDivR.Eff (p.strip v _)
  rw [strip_cost]
  exact (eff_bare (h u)).mpr r

omit [ClimateAPI S] in
lemma strip_scalar : p.strip u (VDivR.scalar _) = VDivR.scalar _ := scalar_bare

lemma cost_scalar :
    p.cost h u v (VDivR.scalar _) = VDivR.scalar _ := by
  apply (h v).bareR.1
  change p.strip v _ = p.strip v _
  rw [strip_cost, strip_scalar, strip_scalar]

lemma cost_eval (A : ValEnv R.k) (z : Y.space A.R) (hz : Y.job.param.val z ≠ 0) (d) :
    VDivR.eval (t := (p.play v).farm.param) A z hz (p.cost h u v d) =
      VDivR.eval (t := (p.play u).farm.param) A z hz d :=
  (eval_bare (t := (p.play v).farm.param) A z hz _).symm.trans
    ((congrArg (VDivR.eval A z hz) (p.strip_cost h u v d)).trans
      (eval_bare (t := (p.play u).farm.param) A z hz _))

lemma cost_yielding {d} (y : (p.play u).Yielding d) :
    (p.play v).Yielding (p.cost h u v d) := by
  obtain ⟨n,hn,L,e,a⟩ := (yielding_bare (h u) d).mp y
  refine (yielding_bare (h v) _).mpr ⟨n,hn,L,?_,a⟩
  exact (congrArg (fun z : VDivR Y.job.param => n • -z)
    (p.strip_cost h u v d)).trans e

abbrev locus (d : VDivR Y.job.param) : Set (set Y).Pt :=
  ptMap (pb.fst ..) ⁻¹' VDivR.supp d

include h in
lemma locus_strip {d} (r : VDivR.Eff d) :
    locus (p.strip u d) = (p.play u).farm.supp d :=
  congrArg (ptMap (pb.fst ..) ⁻¹' ·) (supp_bare (h u) r)

lemma cost_supp {d} (r : VDivR.Eff d) :
    (p.play v).farm.supp (p.cost h u v d) =
      ptMap (p.swap v u).map ⁻¹' (p.play u).farm.supp d := by
  rw [← p.locus_strip h u r, ← p.locus_strip h v (p.cost_eff h u v r)]
  change locus _ = ptMap (𝟙 (set Y)) ⁻¹' locus (p.strip u d)
  rw [strip_cost]
  symm; ext; rw [Set.mem_preimage,ptMap_id]

variable [ChartDimAPI R.k]

section
variable {L : VLine Y.job.param} (c : Costume p.link L)

def price : VDivR (p.play u).farm.param :=
  RealCoeff.of (p.clothed c u h).div

omit [ClimateAPI S] in
lemma strip_price :
    p.strip u (p.price h u c) = RealCoeff.of L.div :=
  (VDivR.bare_of _).trans (congrArg RealCoeff.of (p.bare_clothed c u h))

lemma cost_price :
    p.cost h u v (p.price h u c) = p.price h v c := by
  refine (h v).bareR.1 <| (p.strip_cost h u v _).trans ?_
  exact (p.strip_price h u c).trans (p.strip_price h v c).symm

set_option backward.isDefEq.respectTransparency.types false in
omit [ClimateAPI S] in
lemma cl_price :
    (p.play u).farm.cl (p.price h u c) =
      EPicR.cls ((p.clothed c u h).line.pull (p.play u).gdSp) := by
  rw [price, Farm.cl, LinearMap.comp_apply, VDivR.cls_of, ← EPicR.pull_cls]
  rfl

end

variable [LinkAPI R.toGround] (j : p.link.Joint)
include j

lemma as_price (a : VDiv (p.play u).farm.param) :
    ∃ L, ∃ c : Costume p.link L, RealCoeff.of a = p.price h u c := by
  have e : ∃ L : VLine Y.job.param, VDiv.bare a = L.div := by
    generalize VDiv.bare a = b
    induction b using VDiv.inductionOn with
    | div L => exact ⟨_,rfl⟩
  obtain ⟨L,e⟩ := e
  obtain ⟨c⟩ := costume p.noble.toClean j L
  refine ⟨L,c,(h u).bareR.1 <|
    (VDivR.bare_of a).trans ((congrArg RealCoeff.of e).trans
      (p.strip_price h u c).symm)⟩

omit j in
abbrev switch : Special.Map (.refl O) (p.play u).farm.special (p.play v).farm.special :=
  p.swap u v

lemma cost_cl (d) :
    (p.play v).farm.cl (p.cost h u v d) =
      EPicR.pull (p.switch v u).gdMap ((p.play u).farm.cl d) := by
  suffices ((p.play v).farm.cl).comp (p.cost h u v) =
      (EPicR.pull (p.switch v u).gdMap).comp ((p.play u).farm.cl)
    from DFunLike.congr_fun this d
  refine RealCoeff.ext fun a => ?_
  obtain ⟨L,c,e⟩ := p.as_price h u j a
  rw [LinearMap.comp_apply,LinearMap.comp_apply,e,cost_price,cl_price,cl_price]
  exact (p.invariant c v u h).symm

include h in
lemma can_recast : Nonempty ((p.play u).Recast (p.play v)) := by
  refine ⟨{
    iso := Iso.refl Y.space
    over := rfl
    special := p.swap v u
    sp := rfl
    fee := p.cost h u v
    eval := fun A z hz _ d => p.cost_eval h u v A z hz d
    scalar := p.cost_scalar h u v
    valid := ?_
    yielding := p.cost_yielding h u v
  }⟩
  exact {
    rational := p.cost_rat h u v
    eff := p.cost_eff h u v
    scalar := ⟨1, one_pos, (p.cost_scalar h u v).trans (one_smul ℚ _).symm⟩
    supp := p.cost_supp h u v
    cl := p.cost_cl h u v j
  }

end Program

variable [LiftAPI R.toGround] [LinkAPI R.toGround]
  [ChartDimAPI R.k] [AirAPI S]

lemma proveRecastAPI
    (theater : ∀ (O : Layer S), O.Valid → ∀ T, TheaterOf O T)
    (good : ∀ (O : Layer S), O.Valid →
      ∀ T (M : Model O T), M.jobLift.Noble → M.Nice) :
    RecastAPI S where
  retag {O T N X} x s U P h₁ h₂ := by
    obtain ⟨m, ⟨r⟩⟩ := s
    let p : Program T N X.jobLift m :=
      ⟨⟨_, r.drift_map⟩, theater O x.layer, x.noble⟩
    have n (u) : (p.play u).Nice := good O x.layer _ _ x.noble
    have h (u) := (n u).climate
    have j : p.link.Joint := x.climate.joint (x.test r)
    let u := Tag.refl T N
    have e : X = p.play u := model_unique x.toValid (n u).toValid rfl
    rw [e]
    choose a ha using h₁
    choose b hb using h₂
    let v : Tag T N := ⟨U,P,a,b,ha,hb⟩
    exact ⟨_, n v, p.loose _, p.can_recast h _ _ j⟩

end Crewed
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
