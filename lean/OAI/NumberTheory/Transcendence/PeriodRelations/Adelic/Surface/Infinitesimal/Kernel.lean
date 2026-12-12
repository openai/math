module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Infinitesimal.SingleClass
public import OAI.NumberTheory.Transcendence.MumfordTate.H.CITorelliFamily
public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIBranches
public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSLineTest
public import OAI.NumberTheory.Transcendence.MumfordTate.H.IVHSNode
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchProjective
public import OAI.NumberTheory.Transcendence.Geo.Kahler.HodgePolar


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Infinitesimal

open AlgebraicGeometry MumfordTate H CI Function

class LocalKit : Prop where
  mix : Geo.Mixed
  arch : ArchTheory
  polar : HodgePolar
  disk : LogFam.DiskTheorem
  eval : LogFam.EvalFacts
  line : IVHS.LineTheorem.{0}
  jac : JacSpec
  cohom : CICohom
  family : FamilySpec
  stiff : Betti.StiffGeometry

theorem LocalKit.of_hypotheses :
    Geo.Mixed → ArchTheory → HodgePolar → LogFam.DiskTheorem → LogFam.EvalFacts →
    IVHS.LineTheorem.{0} → JacSpec → CICohom → FamilySpec → Betti.StiffGeometry →
    LocalKit := LocalKit.mk

attribute [scoped instance low] LocalKit.mix LocalKit.arch LocalKit.polar LocalKit.disk
  LocalKit.eval LocalKit.jac LocalKit.cohom LocalKit.family LocalKit.stiff

open Groups Cell Filter Topology

variable [LocalKit]

-- As in CI.InputProof.
def arch : ArchInput where
  rule := archRule ⊤
  natural := archRule_natural ⊤
  bounds := by
    intro Y _ _ m n _ _ r
    refine ⟨r.arch_pure ⊤, ?_, ?_⟩
    · change (r.arch ⊤).F id 0 = ⊤
      rw [Frames.arch_F, Frames.F, F_eq_top _ _ _ le_rfl, Submodule.comap_top]
    · change (r.arch ⊤).F id (m+1) = ⊥
      rw [Frames.arch_F, Frames.F, F_eq_bot_of_lt _ _ _ (fun _ => by simp)]
      exact LinearMap.ker_eq_bot.mpr r.bijective_B.injective
  polarizes := fun s => HodgePolar.polarizes s
  fil := fun Y m => (single Y).F (.id ℂ) m
  mem := fun r p v => by
    change v ∈ (r.arch ⊤).F id p ↔ _
    rw [Frames.arch_F]
    rfl
  variation := LocalKit.line

structure Patch (n : Deg) (f : Form n) (ι : Type) [Fintype ι] [DecidableEq ι] where
  W : ArchWindow n.fmt
  nb : W.U ∈ 𝓝 f
  b : Matrix ι ι ℚ
  M : Branch arch b W

variable {n : Deg} {f : Form n} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem patch (hf : f.Good) : ∃ m, Nonempty (Patch n f (Fin m)) := by
  obtain ⟨W,h⟩ := exists_window hf
  obtain ⟨m,b,⟨i⟩⟩ := Mark.exists_mark arch (.id _) hf
  exact ⟨m, ⟨W,h,b,(exists_branch (mem_of_mem_nhds h) i).some⟩⟩

namespace Patch

variable (p : Patch n f ι)

lemma self : f ∈ p.W.U := mem_of_mem_nhds p.nb

abbrev here := p.M.mark f p.self
include p in lemma good : f.Good := p.here.good
abbrev flag := p.M.flag

lemma flag_here : p.flag f = p.here.flag := p.M.flag_of_mem p.self

open VHS

/-- The local flag is holomorphic by the line test. -/
lemma lineTests :
    ∀ᶠ g in 𝓝 f, LineTest p.here.regular.model p.flag g := by
  filter_upwards [eventually_eventually_nhds.mpr p.nb] with g nb
  have h := mem_of_mem_nhds nb
  constructor
  · rw [flag, p.M.flag_of_mem h]; exact (p.M.mark g h).hodge.flag _
  intro v
  obtain ⟨Q,hg⟩ := FamilySpec.line (p.W.good h) v
  obtain ⟨D,hd,-⟩ := exists_fits nb hg hg
  exact (arch.variation.test hd.good.smooth inferInstance D.nb D.good (p.M.line hd)
    (fun z => p.M.flag (g + z • v)) ((g.line v Q).cart _ (g.line_zero v Q))
    (by rw [zero_smul, add_zero]; exact p.M.marked hd _ _ h)
    (Eventually.of_forall (fun z hz => ⟨_,_,
      p.M.marked hd hz (g.line_eval v Q z (D.good _ hz)) (hd.mem z hz)⟩))).1

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]

structure Equations (L : Form n → (ι → ℂ) →L[ℂ] U) : Prop where
  holo : AnalyticAt ℂ L f
  ker : ∀ᶠ g in 𝓝 f, ∀ v, L g v = 0 ↔ v ∈ p.flag g 1

lemma equations (L₀ : (ι → ℂ) →L[ℂ] U)
    (ker : ∀ v, L₀ v = 0 ↔ v ∈ p.here.flag 1) :
    ∃ L, p.Equations L ∧ L f = L₀ := by
  obtain ⟨F,hF,-⟩ := LineTest.flagify (W := ⊤) p.lineTests (fun _ _ => trivial)
  rw [← p.flag_here, hF.self_of_nhds.1] at ker
  have hor := hF.self_of_nhds.2
  let G g := (F f).graph (F g) 1
  refine ⟨fun g => L₀.comp (1 - G g), ⟨?_, ?_⟩, ?_⟩
  · exact ((ContinuousLinearMap.compL ℂ _ _ _ L₀).analyticAt _).comp
      (analyticAt_const.sub (hor.analyticAt_graph (F f).mem_hood _))
  · filter_upwards [hF, hor.continuousAt.eventually (F f).hood_mem_nhds] with g hg hd v
    change L₀ (v - (F f).graph (F g) 1 v) = 0 ↔ _
    rw [hg.1]
    refine ⟨fun h => ?_, fun h => by rw [Flag.graph_eq hd h, sub_self, map_zero]⟩
    have e := (F f).P_eq ((ker _).mp h)
    rw [map_sub, Flag.P_graph hd, sub_self] at e
    rw [sub_eq_zero.mp e.symm]
    exact Flag.graph_mem ..
  · refine ContinuousLinearMap.ext fun v => ?_
    change L₀ (v - G f v) = _
    rw [map_sub, (ker _).mpr (Flag.graph_mem ..), sub_zero]

/-! ## Leading term in the marking -/

lemma here_mem (k v) :
    v ∈ p.here.flag k ↔ p.here.r.B v ∈ Line.φ f.scheme 2 k := by
  have := p.good.smooth
  exact arch.mem p.here.r k v

def cf (k) : p.here.flag k ≃ₗ[ℂ] Line.φ f.scheme 2 k :=
  let e := LinearEquiv.ofBijective _ p.here.r.bijective_B
  let g := e.ofSubmodule' (Line.φ f.scheme 2 k)
  (LinearEquiv.ofEq _ _ (SetLike.ext (p.here_mem k))).trans g

open Torelli ModSh
open scoped Infinitesimal.Cone

omit [LocalKit] in
def onH {A B : ModSh f.scheme.X.𝒪} (e : A.Equiv B) (k) :
    A.H k ≃ₗ[ℂ] B.H k :=
  LinearEquiv.ofBijective (e.toHom.HLinear (Infinitesimal.Cone.α f) k)
    (e.toHom.bijective_H (fun x => (e x).bijective) k)

section
variable {D : Type*} [AddCommGroup D] [Module ℂ D] {k : ℤ}
    (e : (IVHS.forms f.scheme k).H (2-k) ≃ₗ[ℂ] D)

def leading : p.here.flag k →ₗ[ℂ] D :=
  e.toLinearMap ∘ₗ Line.edge _ p.good.smooth inferInstance k 2 ∘ₗ (p.cf k).toLinearMap

lemma leading_surj : Surjective (p.leading e) :=
  e.surjective.comp ((Line.surjective_edge _ p.good.smooth inferInstance k 2).comp (p.cf k).surjective)

lemma leading_zero (x) : p.leading e x = 0 ↔ x.val ∈ p.here.flag (k+1) := by
  change e (Line.edge _ _ _ k 2 (p.cf k x)) = _ ↔ _
  rw [map_eq_zero_iff _ e.injective, Line.edge_zero]
  exact (p.here_mem _ _).symm

end

def piece0 (f : Form n) : (IVHS.forms f.scheme 0).H 2 ≃ₗ[ℂ] (Cone.O f).H 2 :=
  (onH (exteriorBasis _ 0).symm 2).trans (onH (ΩForm f).exteriorZero 2)

def piece1 (f : Form n) : (IVHS.forms f.scheme 1).H 1 ≃ₗ[ℂ] Cone.one f :=
  (onH (exteriorBasis _ 1).symm 1).trans (onH (ΩForm f).exteriorOne 1)

def lambda : p.here.flag 1 →ₗ[ℂ] weights n f :=
  Cone.weight f p.good ∘ₗ p.leading (piece1 f)

/-! ## Kernel rule -/
attribute [local irreducible] Hom.H

omit [LocalKit] in
lemma straighten {S : Site} {R : RingSh S} {A B : ModSh R} (g : A.Hom B) (x) :
    g.H 1 (A.exteriorOne.toHom.H 1 x) =
      B.exteriorOne.toHom.H 1 ((g.exterior 1).H 1 x) := by
  refine Hom.H_square_of_stalk (fun a w => ?_) _
  obtain ⟨v,rfl⟩ := (Wedge.oneEquiv (R a) (A a)).symm.surjective w
  change g a (Wedge.oneEquiv _ _ _) =
    Wedge.oneEquiv _ _ (Wedge.map 1 (g a) _)
  rw [LinearEquiv.apply_symm_apply, Wedge.map_oneEquiv_symm,
    LinearEquiv.apply_symm_apply]

omit [LocalKit] in
lemma liftRestrict {Y : SchFT ℂ} {J : Y.X.Line}
    (i : Quiver.Hom f.scheme Y)
    (h : i.hom.lineMap J = f.O1)
    (x : (IVHS.forms f.scheme 1).H 1)
    (hx : x ∈ Set.range ((IVHS.restrict i 1).H 1)) :
    (Cone.incl f).H 1 (piece1 f x) ∈ Set.range ((restriction i h).H 1) := by
  obtain ⟨y,rfl⟩ := hx
  change (Cone.incl f).H 1 ((ΩForm f).exteriorOne.toHom.H 1
    ((exteriorBasis _ 1).symm.toHom.H 1 _)) ∈ _
  refine ⟨(exteriorOne _).toHom.H 1 ((liftForms i J 1).H 1 y), ?_⟩
  rw [straighten, straighten]
  refine congrArg ((CForm f).exteriorOne.toHom.H 1) ?_
  rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, lift_square, Hom.comp_H, Hom.comp_H]
  rfl

lemma liftFamily (Q : IVHS.Param) (v : Form n) (hg : (f.line v Q).Good)
    (x : p.here.flag 1)
    (hx : Line.edge _ p.good.smooth inferInstance 1 2 (p.cf _ x) ∈
      Set.range ((IVHS.restrict (Torelli.incl Q f v) 1).H 1)) :
    pair n (p.lambda x) (equation n v) = 0 := by
  let z := (Cone.incl f).H 1 (p.leading (piece1 f) x)
  have hz : z ∈ Set.range ((familyP Q f v).H 1) :=
    liftRestrict _ (line_eq Q f v) _ hx
  have ses := family_ses Q f v p.good hg
  have eq := (Cone.ses f p.good).conn_natural ses _ _ (Hom.id _)
    (family_relation Q f v) (by rw [Hom.id_comp, familyP_V]) (i := 1) (j := 2) rfl z
  have zero : (changeMap f v).H 2 (Cone.boundary f p.good z) = 0 := eq.symm.trans (by
    rw [Hom.id_H, AddMonoidHom.id_apply]
    exact (ses.les.right rfl z).mpr hz)
  exact (Cone.weight_pair f p.good v (p.leading (piece1 f) x)).symm.trans
    ((congrArg (Cone.dualO f p.good) zero).trans (map_zero _))

variable {p}

attribute [local irreducible] Line.edge

/-- If the first-order obstruction vanishes, so does the weight pairing. -/
theorem Equations.kernel_rule
    {L : Form n → (ι → ℂ) →L[ℂ] U} (h : p.Equations L)
    (x : p.here.flag 1) (v : Form n) (zero : fderiv ℂ L f v x = 0) :
    pair n (p.lambda x) (equation n v) = 0 := by
  let g (z : ℂ) := f + z • v
  have d : HasDerivAt g v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add f
  have eq : g 0 = f := by simp [g]
  have d' := HasFDerivAt.comp_hasDerivAt 0
    (eq.symm ▸ h.holo.differentiableAt.hasFDerivAt : HasFDerivAt L (fderiv ℂ L (g 0)) (g 0)) d
  rw [eq] at d'
  obtain ⟨Q,hg⟩ := FamilySpec.line p.good v
  obtain ⟨D,hd,-⟩ := exists_fits p.nb hg hg
  refine p.liftFamily Q v hg x ?_
  refine Line.test (b := p.M.line hd) (F := p.M.flag ∘ g) D.nb (c := cart Q f v)
    ?_ ?_ hd.good.smooth inferInstance _ _ 1 d' ?_ _ x.val ?_ zero
  · rw [comp_apply, eq]; exact p.M.marked hd _ _ p.self
  · exact Eventually.of_forall (fun z hz =>
      ⟨_,_,p.M.marked hd hz (f.line_eval ..) (hd.mem z hz)⟩)
  · exact d.continuousAt.eventually (by rw [eq]; exact h.ker)
  · exact p.M.eval_line hd D.zero_mem (f.line_zero v Q) p.self x

/-! ## Static Hodge data and dimensions -/

variable (p)

abbrev sys := arch.rule.obj p.here.r
abbrev torus := p.sys.T
abbrev piece := p.sys.hodgePiece id
abbrev H02 := p.piece (0,2)
abbrev H11 := p.piece (1,1)
abbrev H20 := p.piece (2,0)
abbrev F1 := p.here.flag 1

lemma mhs : p.sys.IsMHS id := (p.here.r.arch_hasMHS .top).isMHS
lemma pure : p.sys.PureWeight id 2 := p.here.hodge.weight

lemma conj_piece (i) : conjSub (p.piece i) = p.piece i.swap :=
  p.pure.conjSub_hodgePiece p.mhs i

lemma zero_piece {i : ℤ × ℤ} (h : ¬ (i.1 + i.2 = 2 ∧ 0 ≤ i.1 ∧ 0 ≤ i.2)) :
    p.piece i = ⊥ := by
  have := p.good.smooth
  exact p.here.r.arch_piece_zero ⊤ h

lemma h11_le : p.H11 ≤ p.F1 := p.sys.hodgePiece_le_F id _

lemma flag0 : p.here.flag 0 = ⊤ := p.here.hodge.top

lemma flag2 : p.here.flag 2 = p.H20 := by
  refine le_antisymm (iSup₂_le ?_) (p.sys.hodgePiece_le_F id _)
  rintro ⟨i,j⟩ (hi : 2 ≤ i)
  by_cases e : i=2 ∧ j=0
  · rcases e with ⟨rfl,rfl⟩; exact le_rfl
  exact (p.zero_piece (by dsimp; omega)).le.trans bot_le

lemma step (k : ℤ) :
    Disjoint (p.piece (k,2-k)) (p.here.flag (k+1)) ∧
    p.piece (k,2-k) ⊔ p.here.flag (k+1) = p.here.flag k := by
  have ind : iSupIndep p.piece := iSupIndep_hodgeSpace p.torus
  constructor
  · refine (ind _).mono_right (iSup₂_le (fun i hi => ?_))
    exact le_iSup₂_of_le i (by rintro rfl; exact (show ¬ k+1 ≤ k by omega) hi) le_rfl
  refine le_antisymm (sup_le (p.sys.hodgePiece_le_F id _) (p.sys.anti_F id (by omega)))
    (iSup₂_le ?_)
  rintro ⟨i,j⟩ (hi : k ≤ i)
  rcases hi.eq_or_lt with rfl|hi
  · by_cases e : j = 2-k
    · subst j; exact le_sup_left
    exact (p.zero_piece (by dsimp; omega)).le.trans bot_le
  exact (le_iSup₂_of_le (i,j) (Int.add_one_le_iff.mpr hi) le_rfl :
    p.piece (i,j) ≤ p.here.flag (k+1)).trans le_sup_right

lemma compl : IsCompl p.H02 p.F1 :=
  ⟨(p.step 0).1, codisjoint_iff.mpr ((p.step 0).2.trans p.flag0)⟩

lemma flag1 : p.H11 ⊔ p.H20 = p.F1 := by rw [← p.flag2]; exact (p.step 1).2

lemma stack_ker : p.F1 ⊓ conjSub p.F1 = p.H11 := by
  have h : conjSub p.F1 = p.H02 ⊔ p.H11 := by
    rw [← p.flag1, OrderIso.map_sup, p.conj_piece, p.conj_piece, sup_comm]
    rfl
  rw [h, ← inf_sup_assoc_of_le _ p.h11_le, p.compl.symm.inf_eq_bot, bot_sup_eq]

open Module

omit [LocalKit] [Fintype ι] [DecidableEq ι] in
lemma finrank_conjSub (W : Submodule ℂ (ι → ℂ)) :
    finrank ℂ (conjSub W) = finrank ℂ W := by
  let e : (ι → ℂ) ≃ₗ[ℝ] (ι → ℂ) := starLinearEquiv ℝ
  let e' : conjSub W ≃ₗ[ℝ] W := e.ofSubmodule' (W.restrictScalars ℝ)
  have := e'.finrank_eq
  rw [← finrank_mul_finrank ℝ ℂ, ← finrank_mul_finrank ℝ ℂ W, Complex.finrank_real_complex] at this
  omega

section
variable {D : Type*} [AddCommGroup D] [Module ℂ D] {k : ℤ}
    (e : (IVHS.forms f.scheme k).H (2-k) ≃ₗ[ℂ] D)

def onPiece : p.piece (k,2-k) ≃ₗ[ℂ] D :=
  LinearEquiv.ofBijective (p.leading e ∘ₗ Submodule.inclusion (p.sys.hodgePiece_le_F id (k,2-k))) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have hx' : x.val ∈ p.here.flag (k+1) := (p.leading_zero e _).mp hx
      exact Subtype.ext (Submodule.disjoint_def.mp (p.step k).1 _ x.prop hx')
    · intro y
      obtain ⟨x,rfl⟩ := p.leading_surj e y
      obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp ((p.step k).2.ge x.prop)
      refine ⟨⟨u,hu⟩, Eq.symm ?_⟩
      rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub, p.leading_zero]
      change x.val - u ∈ _
      rwa [← eq, add_sub_cancel_left])

end

lemma dim02 : finrank ℂ p.H02 = n.p := by
  have e : p.H02 ≃ₗ[ℂ] canDual n :=
    (p.onPiece (piece0 f)).trans (Cone.dualO f p.good)
  rw [e.finrank_eq, Subspace.dual_finrank_eq, finrank_can]

lemma dim20 : finrank ℂ p.H20 = n.p := by
  rw [← show conjSub p.H02 = p.H20 from p.conj_piece _, finrank_conjSub, p.dim02]

lemma dim11 : finrank ℂ p.H11 = finrank ℂ (weights n f) + 1 :=
  (p.onPiece (piece1 f)).finrank_eq.trans (Cone.dim_one f p.good)

def lam : p.H11 →ₗ[ℂ] weights n f :=
  p.lambda ∘ₗ Submodule.inclusion p.h11_le

theorem surjective_lam : Surjective p.lam :=
  (Cone.surjective_weight f p.good).comp (p.onPiece (piece1 f)).surjective

lemma ker_lam : finrank ℂ (LinearMap.ker p.lam) = 1 := by
  have h := p.lam.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr p.surjective_lam, finrank_top, p.dim11] at h
  omega

lemma dim_sum : finrank ℂ (ι → ℂ) = 2 * n.p + finrank ℂ p.H11 := by
  have d := (p.step 1).1
  rw [show (1:ℤ)+1=2 from rfl, p.flag2] at d
  have h := p.H11.finrank_sup_add_finrank_inf_eq p.H20
  rw [p.flag1, (show Disjoint p.H11 p.H20 from d).eq_bot, finrank_bot, p.dim20, add_zero] at h
  have h' := p.H02.finrank_sup_add_finrank_inf_eq p.F1
  rw [p.compl.sup_eq_top, p.compl.inf_eq_bot, finrank_top, finrank_bot, h, p.dim02] at h'
  omega

include p in
lemma dim_rich (h : Rich n f) : Fintype.card ι = n.b + 1 := by
  have := p.dim_sum
  rw [finrank_fintype_fun_eq_card, p.dim11, ← Nat.add_assoc, h.dim] at this
  exact this

lemma dim_quot : finrank ℂ (_ ⧸ p.F1) = n.p :=
  (p.F1.quotientEquivOfIsCompl _ p.compl.symm).finrank_eq.trans p.dim02

/-- Recenter nearby. Keeps the window, markings and polarization. -/
def atForm (g : Form n) (h : p.W.U ∈ 𝓝 g) : Patch n g ι :=
  ⟨p.W, h, p.b, p.M⟩

lemma atForm_flag (g : Form n) (h) :
    p.flag g 1 = (p.atForm g h).F1 :=
  congrFun (p.M.flag_of_mem (p.atForm g h).self) 1

/-! ## From kernel rule to rigidity -/

variable {p} {L : Form n → (ι → ℂ) →L[ℂ] U}

lemma Equations.ker_here (h : p.Equations L) (x) : L f x = 0 ↔ x ∈ p.F1 := by
  rw [h.ker.self_of_nhds, p.flag_here]

def dAt (f : Form n) (L : Form n → (ι → ℂ) →L[ℂ] U) (x : ι → ℂ) : Form n →ₗ[ℂ] U :=
  ((ContinuousLinearMap.apply ℂ U x).comp (fderiv ℂ L f)).toLinearMap

omit [LocalKit] in
lemma factor {V W X : Type*}
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup X]
    [Module ℂ V] [Module ℂ W] [Module ℂ X]
    (g : V →ₗ[ℂ] W) (h : V →ₗ[ℂ] X) (e : LinearMap.ker g ≤ LinearMap.ker h) :
    ∃ a : W →ₗ[ℂ] X, ∀ v, a (g v) = h v := by
  let q := (LinearMap.ker g).liftQ h e
  obtain ⟨a,ha⟩ := (q ∘ₗ g.quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨a, fun v => ?_⟩
  have := LinearMap.congr_fun ha (g.quotKerEquivRange (Submodule.Quotient.mk v))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at this
  exact this

namespace Equations

variable (h : p.Equations L)
include h

lemma factor_at (x : p.H11) :
    ∃ a : U →ₗ[ℂ] canDual n,
      ∀ v, a (fderiv ℂ L f v x) = pair n (p.lam x) (equation n v) :=
  factor (dAt f L x) (pair n (p.lam x) ∘ₗ (equation n).toLinearMap)
    (fun v => h.kernel_rule (Submodule.inclusion p.h11_le x) v)

lemma lam_zero (x : p.H11) (z : ∀ v, fderiv ℂ L f v x = 0) : p.lam x = 0 := by
  apply Subtype.ext
  change (p.lam x).val = 0
  apply pair_injective
  rw [map_zero]
  refine LinearMap.ext fun w => ?_
  obtain ⟨v,rfl⟩ := (equation n).surjective w
  exact h.kernel_rule (Submodule.inclusion p.h11_le x) v (z v)

variable [FiniteDimensional ℂ U] (dim : finrank ℂ U = n.p)
include dim

lemma rich_compare (x : p.H11) (rich : RichFunctional n (p.lam x)) :
    ∃ e : U ≃ₗ[ℂ] canDual n,
      ∀ v, e (fderiv ℂ L f v x) = pair n (p.lam x) (equation n v) := by
  obtain ⟨a,ha⟩ := h.factor_at x
  have s : Surjective a := by
    intro y
    obtain ⟨v,rfl⟩ := (rich.surj.comp (equation n).surjective) y
    exact ⟨_,ha v⟩
  exact ⟨LinearEquiv.ofBijective a
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [dim, Subspace.dual_finrank_eq, finrank_can])).mpr s, s⟩, ha⟩

theorem rich_surj (x : p.H11) (rich : RichFunctional n (p.lam x)) :
    Surjective (fun v => fderiv ℂ L f v x) := by
  obtain ⟨e,he⟩ := h.rich_compare dim x rich
  intro y
  obtain ⟨v,hv⟩ := (rich.surj.comp (equation n).surjective) (e y)
  exact ⟨v,e.injective ((he v).trans hv)⟩

lemma singular (x y : p.H11) (rich : RichFunctional n (p.lam x))
    (q : End ℂ U) (s : ¬ Injective q)
    (comm : ∀ v, q (fderiv ℂ L f v x) = fderiv ℂ L f v y) :
    p.lam y = 0 := by
  obtain ⟨e,he⟩ := h.rich_compare dim x rich
  obtain ⟨a,ha⟩ := h.factor_at y
  let r := a ∘ₗ q ∘ₗ e.symm.toLinearMap
  have hr (v) : r (pair n (p.lam x) v) = pair n (p.lam y) v := by
    obtain ⟨v,rfl⟩ := (equation n).surjective v
    simp [r, ← he, comm, ha]
  obtain ⟨c,hc⟩ := rich.scalar (p.lam y) r hr
  have cz : c = 0 := by
    by_contra ne
    apply s
    rw [injective_iff_map_eq_zero]
    intro u hu
    have eq : c • e u = 0 := by rw [← hc]; simp [r, hu]
    exact e.injective (by rwa [map_zero, ← smul_eq_zero_iff_right ne])
  subst c
  apply Subtype.ext
  change (p.lam y).val = 0
  apply pair_injective
  exact LinearMap.ext fun v => by rw [← hr, hc, map_zero, zero_smul, LinearMap.zero_apply]

end Equations

lemma rich_lift (p : Patch n f ι) (rich : Rich n f) :
    ∃ x : p.H11, RichFunctional n (p.lam x) ∧ p.lam x ≠ 0 := by
  obtain ⟨ψ,hψ,r⟩ := rich.exists_functional
  have ne : ψ ≠ 0 := by
    obtain ⟨a,ha⟩ := nonzero_S (n.d-2)
    rintro rfl
    exact ha (congrArg Subtype.val (r a fun _ => rfl))
  obtain ⟨x,hx⟩ := p.surjective_lam ⟨ψ,hψ⟩
  refine ⟨x,?_⟩
  rw [hx]
  exact ⟨r,fun h => ne (congrArg Subtype.val h)⟩

/-- IVHS rigidity for quotient projectors. -/
theorem Equations.projector [FiniteDimensional ℂ U] (h : p.Equations L)
    (dim : finrank ℂ U = n.p)
    (rich : Rich n f) (q : End ℂ U) (idem : ∀ u, q (q u) = q u)
    (comm : ∀ x : p.H11, ∃ y : p.H11, ∀ v,
      q (fderiv ℂ L f v x) = fderiv ℂ L f v y) :
    q = 0 ∨ q = 1 := by
  by_cases i : Injective q
  · exact Or.inr (LinearMap.ext fun u => i (idem u))
  by_cases j : Injective (1 - q : End ℂ U)
  · left
    exact LinearMap.ext fun u => j (by simp [idem])

  obtain ⟨x,r,nz⟩ := p.rich_lift rich
  obtain ⟨y,hy⟩ := comm x
  have a := h.singular dim x y r q i hy
  have b := h.singular dim x (x-y) r (1-q) j (fun v => by simp [hy])
  rw [map_sub, a, sub_zero] at b
  contradiction

end Patch

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Infinitesimal
