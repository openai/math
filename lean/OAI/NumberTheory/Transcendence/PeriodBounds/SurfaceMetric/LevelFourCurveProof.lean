module

public import OAI.NumberTheory.Transcendence.Curves.Paths.BasisSpec
public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Deck
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelFourCurve
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelThreeCurve
import OAI.NumberTheory.Transcendence.Curves.Localization.Schottky
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Axes
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.CoveringMap
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SphereDegree
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Slash
import Mathlib.GroupTheory.Schreier
import Mathlib.Topology.Homotopy.Lifting

/-!
# The modular curve of full level four

ElRet gives a signed level-two uniformization λ of a punctured line.
Take square roots X, Y of λ, λ−1. Then X+Y gives another punctured
line. We check that this has level four: the two sign characters
have the same joint kernel as reduction modulo four. Indeed both
maps have 4-element image and each factors through the maximal
elementary-2 quotient (of order four since the group is free of rank
two; use paths infrastructure).
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
open OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
namespace Level

open Set Metric Topology CongruenceSubgroup
open scoped UpperHalfPlane MatrixGroups

variable {l : ℍ → ℂ}

-- First, the elementary 2 quotient.

lemma four_bound [Curves.FreeLine] (h : Lambda l)
    {G : Type} [CommGroup G] [Finite G] (f : Deck →* G)
    (e : ∀ g, f g ^ 2 = 1) : Nat.card f.range ≤ 4 := by
  classical
  let A : Finset ℂ := {0,1}
  obtain ⟨b⟩ := Curves.FreeLine.basis_U A
  have q := h.qcov (Curves.U A) (by simp [Curves.U, A])
  let u : FreeGroup A ≃* Deck :=
    ((b.loops _).symm.trans (q.fundamentalGroupEquiv ⟨UpperHalfPlane.I,rfl⟩)).trans
      (MulEquiv.inv' Deck).symm
  have m := Group.rank_le_of_surjective (f.rangeRestrict.comp u.toMonoidHom)
    (f.rangeRestrict_surjective.comp u.surjective)
  have n : Group.rank (FreeGroup A) ≤ 2 :=
    (Group.rank_le (S := Finset.univ.image FreeGroup.of) (by simp [FreeGroup.closure_range_of])).trans
      (Finset.card_image_le.trans (by rw [Finset.card_univ,Fintype.card_coe]; simp [A]))
  apply le_trans _ (show 2 ^ Group.rank f.range ≤ 4 from pow_le_pow_right₀ (by decide) (m.trans n))
  refine Nat.le_of_dvd (by positivity) (card_dvd_exponent_pow_rank' _ ?_)
  rintro ⟨-,g,rfl⟩
  exact Subtype.ext (e g)

lemma contains [Curves.FreeLine] (h : Lambda l)
    {G H : Type} [CommGroup G] [Finite G] [CommGroup H] [Finite H]
    (f : Deck →* G) (ef : ∀ g, f g ^ 2 = 1) (cf : 4 ≤ Nat.card f.range)
    (d : Deck →* H) (ed : ∀ g, d g ^ 2 = 1) : f.ker ≤ d.ker := by
  suffices (f.prod d).ker = f.ker by rw [← this, MonoidHom.ker_prod]; exact inf_le_right
  by_contra ne
  have lt : (f.prod d).ker < f.ker :=
    lt_of_le_of_ne (by rw [MonoidHom.ker_prod]; exact inf_le_left) ne
  have b := Subgroup.index_strictAnti lt
  rw [Subgroup.index_ker, Subgroup.index_ker] at b
  exact b.not_ge ((four_bound h _ (fun g => Prod.ext (ef g) (ed g))).trans cf)

abbrev Pair := Multiplicative (ZMod 4) × Multiplicative (ZMod 4)

open Multiplicative in
def off : Deck →* Pair where
  toFun g := (ofAdd (g.val 0 1 : ZMod 4), ofAdd (g.val 1 0 : ZMod 4))
  map_one' := by simp
  map_mul' g h := by
    simp only [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, Int.cast_add, Int.cast_mul, (mem_deck _ |>.mp g.property).2,
      deck_entry11 g.property, (mem_deck _ |>.mp h.property).2, deck_entry11 h.property,
      one_mul, mul_one, ofAdd_add]
    rw [mul_comm (ofAdd (h.val 0 1 : ZMod 4))]
    rfl

lemma off_sq (g : Deck) : off g ^ 2 = 1 := by
  obtain ⟨_,h,h',_⟩ := Gamma_mem.mp (mem_deck _ |>.mp g.property).1
  have dbl {a : ℤ} (ha : (a : ZMod 2) = 0) :
      Multiplicative.ofAdd (a : ZMod 4) ^ 2 = 1 := by
    obtain ⟨x,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ha
    rw [sq, ← ofAdd_add, ← Int.cast_add, ofAdd_eq_one,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨x, by push_cast; ring⟩
  exact Prod.ext (dbl h) (dbl h')

lemma off_ker (g : Deck) : g ∈ off.ker ↔ g.val ∈ Γ(4) := by
  rw [Gamma_mem, MonoidHom.mem_ker]
  simp [Prod.ext_iff, off, (mem_deck _ |>.mp g.property).2, deck_entry11 g.property]

public lemma subDeck : Γ(4) ≤ Deck := fun g hg => (mem_deck g).mpr
  ⟨OAI.NumberTheory.Transcendence.MixedTate.Modular.gamma_le (by decide) hg, (Gamma_mem.mp hg).1⟩

lemma off_card : 4 ≤ Nat.card off.range := by
  have mt : M.val.transpose ∈ Deck := by
    obtain ⟨h,e⟩ := (mem_deck _).mp M.property
    obtain ⟨a,b,c,d⟩ := Gamma_mem.mp h
    exact (mem_deck _).mpr ⟨Gamma_mem.mpr ⟨a,c,b,d⟩,e⟩
  let s := Multiplicative.ofAdd (2 : ZMod 4)
  have p : (s,1) ∈ off.range :=
    ⟨M, by norm_num [off,M,s,pow_two,Matrix.mul_apply,Fin.sum_univ_two]⟩
  have q : (1,s) ∈ off.range :=
    ⟨⟨_,mt⟩, by norm_num [off,M,s,pow_two,Matrix.mul_apply,Fin.sum_univ_two]⟩
  have pq : (s,s) ∈ off.range := by simpa using off.range.mul_mem p q
  let F : Finset Pair := {1,(s,1),(1,s),(s,s)}
  have eq : F.card = 4 := by
    have ne : s ≠ 1 := by unfold s; decide
    simp [F, Prod.ext_iff, ne, ne.symm]
  apply le_trans (show 4 ≤ Nat.card F by rw [Nat.card_eq_fintype_card, Fintype.card_coe, eq])
  exact Nat.card_le_card_of_injective (Set.inclusion
    (show (↑F : Set Pair) ⊆ off.range by
      intro x hx
      simp only [F, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl
      · exact off.range.one_mem
      · exact p
      · exact q
      · exact pq))
    (inclusion_injective _)

-- Square roots

lemma root (f : ℍ → ℂ) (hf : Hol f) (hn : ∀ u, f u ≠ 0) :
    ∃ X : ℍ → ℂ, Hol X ∧ ∀ u, X u ^ 2 = f u := by
  obtain ⟨c,cs,ct,_⟩ := Axis.centered UpperHalfPlane.I
  have h0 := mem_ball_self (x := (0 : ℂ)) zero_lt_one
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (f (c 0)) (show 0 < (2:ℕ) by decide)
  obtain ⟨g,hg,e,_⟩ := Curves.Kernel.Disc.exists_based_sqrt (f := f ∘ c)
    (fun z hz => (holAt_iff_analyticAt.mp ((hf _).comp z (c.hol (cs.symm ▸ hz)))
      ).differentiableAt.differentiableWithinAt)
    (fun _ _ => hn _) h0 hw
  rw [← cs] at hg e
  have m u : u ∈ c.target := ct.symm ▸ mem_univ u
  refine ⟨g ∘ c.symm, fun u => (holAt_iff_analyticAt.mpr
    (hg.analyticOnNhd c.open_source _ (c.map_target (m u)))).comp u (c.hol_symm (m u)), fun u => ?_⟩
  rw [Function.comp_apply, e _ (c.map_target (m u)), Function.comp_apply, c.right_inv (m u)]

abbrev Sign := rootsOfUnity 2 ℂ

abbrev unit (σ : Sign) : ℂ := σ.val

lemma unit_sq (σ : Sign) : unit σ ^ 2 = 1 :=
  Units.ext_iff.mp σ.property

lemma unique {A : Type} [TopologicalSpace A] [PreconnectedSpace A]
    {f g : A → ℂ} (hf : Continuous f) (hg : Continuous g) (hn : ∀ t, f t ≠ 0)
    (e : ∀ t, f t ^ 2 = g t ^ 2) (a : A) (ha : f a = g a) (b : A) :
    f b = g b := by
  have ng t : g t ≠ 0 := by simpa using ((e t).symm.trans_ne (pow_ne_zero _ (hn t)))
  exact Subtype.mk.inj (congrFun ((isCoveringMap_npow 2 (show (↑(2:ℕ) : ℂ) ≠ 0 by norm_num)).eq_of_comp_eq
    (hf.subtype_mk hn) (hg.subtype_mk ng) (funext fun t => Subtype.ext (e t)) a (Subtype.ext ha)) b)

lemma character (X : ℍ → ℂ) (hc : Continuous X) (hn : ∀ t, X t ≠ 0)
    (e : ∀ (g : Deck) t, X (g • t) ^ 2 = X t ^ 2) :
    ∃ χ : Deck →* Sign, ∀ g t, X (g • t) = unit (χ g) * X t := by
  let a := UpperHalfPlane.I
  let v (g : Deck) : Sign := rootsOfUnity.mkOfPowEq (X (g • a) / X a)
    (by rw [div_pow, e, div_self (pow_ne_zero _ (hn _))])
  have eq g t : X (g • t) = unit (v g) * X t :=
    unique (f := fun z => X (g • z)) (g := fun z => unit (v g) * X z)
      (hc.comp (continuous_const_smul (g.val : SL(2,ℝ)))) (continuous_const.mul hc)
      (fun _ => hn _) (fun _ => by rw [e, mul_pow, unit_sq, one_mul])
      a ((div_mul_cancel₀ _ (hn _)).symm) t
  refine ⟨⟨⟨v, rootsOfUnity.coe_injective ?_⟩, fun g k => rootsOfUnity.coe_injective ?_⟩, eq⟩
  · apply mul_right_cancel₀ (hn a)
    simpa using (eq 1 a).symm
  · apply mul_right_cancel₀ (hn a)
    change unit (v (g*k)) * _ = unit (v g) * unit (v k) * _
    rw [← eq, mul_smul, mul_assoc, ← eq, ← eq]

-- Parametrize x² - y² = 1, both coordinates nonzero, by z=x+y.

def holes : Finset ℂ := insert 0 (Polynomial.nthRootsFinset 4 (1 : ℂ))

lemma holes_card : holes.card = 5 := by
  rw [holes, Finset.card_insert_of_notMem,
    (Complex.isPrimitiveRoot_exp 4 (by decide)).card_nthRootsFinset]
  simp [Polynomial.mem_nthRootsFinset]

def D : TopologicalSpace.Opens ℂ :=
  ⟨(holes : Set ℂ)ᶜ, holes.finite_toSet.isClosed.isOpen_compl⟩

def a (z : ℂ) := (z + z⁻¹) / 2
def b (z : ℂ) := (z - z⁻¹) / 2

lemma memD (z : ℂ) : z ∈ D ↔ z ≠ 0 ∧ a z ≠ 0 ∧ b z ≠ 0 := by
  change z ∉ holes ↔ _
  simp only [holes, Finset.mem_insert, Polynomial.mem_nthRootsFinset (by decide : 0 < 4), not_or]
  refine and_congr_right fun hz => ?_
  change z^4 ≠ 1 ↔ _
  rw [← sub_ne_zero, show z^4-1 = (4 * z^2) * (a z * b z) by unfold a b; field_simp; ring]
  simp [hz]

lemma pair (z : D) : a z ≠ 0 ∧ b z ≠ 0 ∧ a z ^ 2 - b z ^ 2 = 1 := by
  obtain ⟨nz,h,h'⟩ := (memD _).mp z.property
  exact ⟨h,h',by unfold a b; field_simp; ring⟩

lemma param {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x^2 - y^2 = 1) :
    x+y ∈ D ∧ a (x+y) = x ∧ b (x+y) = y := by
  have i : (x + y) * (x - y) = 1 := by linear_combination h
  have ha : a (x+y) = x := by rw [a, inv_eq_of_mul_eq_one_right i]; ring
  have hb : b (x+y) = y := by rw [b, inv_eq_of_mul_eq_one_right i]; ring
  exact ⟨(memD _).mpr ⟨left_ne_zero_of_mul_eq_one i, by rwa [ha], by rwa [hb]⟩, ha, hb⟩

lemma surj (h : Lambda l) {X Y : ℍ → ℂ}
    (cx : Continuous X) (cy : Continuous Y)
    (sqx : ∀ t, X t ^ 2 = l t) (sqy : ∀ t, Y t ^ 2 = l t - 1)
    (Xn : ∀ t, X t ≠ 0) (Yn : ∀ t, Y t ≠ 0)
    (w : D) : ∃ t, X t = a w ∧ Y t = b w := by
  have : PathConnectedSpace D :=
    isPathConnected_iff_pathConnectedSpace.mp
      (holes.finite_toSet.countable.isPathConnected_compl_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; norm_num))
  let u := UpperHalfPlane.I
  obtain ⟨hm,ha,hb⟩ := param (Xn u) (Yn u) (by rw [sqx, sqy]; ring)
  let P := PathConnectedSpace.somePath (⟨_,hm⟩ : D) w
  have inv : Continuous (fun z : D => (z:ℂ)⁻¹) :=
    continuous_subtype_val.inv₀ (fun z => ((memD _).mp z.property).1)
  have ca : Continuous (fun z : D => a z) := (continuous_subtype_val.add inv).div_const _
  have cb : Continuous (fun z : D => b z) := (continuous_subtype_val.sub inv).div_const _
  let U := {z : ℂ | z ≠ 0 ∧ z ≠ 1}
  let q (z : D) : U := ⟨a z ^ 2, pow_ne_zero _ (pair z).1, fun he =>
    pow_ne_zero 2 (pair z).2.1 (by linear_combination he - (pair z).2.2)⟩
  let path := P.map (show Continuous q from (ca.pow 2).subtype_mk _)
  have k := (h.qcov U (fun _ => Iff.rfl)).isCoveringMap
  let f (t) : U := ⟨l t, h.ne_zero _, h.ne_one _⟩
  have e : path 0 = f u := by
    rw [path.source]
    exact Subtype.ext ((congrArg (· ^ 2) ha).trans (sqx u))
  let r := k.liftPath path u e
  have s : r 0 = u := k.liftPath_zero ..
  have rel (j) : l (r j) = a (P j) ^ 2 :=
    congrArg Subtype.val (congrFun (k.liftPath_lifts path u e) j)
  rw [← P.target]
  refine ⟨r 1,
    unique (cx.comp r.continuous) (ca.comp P.continuous) (fun _ => Xn _)
      (fun j => (sqx _).trans (rel j)) 0 ?_ 1,
    unique (cy.comp r.continuous) (cb.comp P.continuous) (fun _ => Yn _) ?_ 0 ?_ 1⟩
  · simpa only [Function.comp_apply, P.source, s] using ha.symm
  · intro j
    simp only [Function.comp_apply, sqy, rel]
    linear_combination (pair (P j)).2.2
  · simpa only [Function.comp_apply, P.source, s] using hb.symm

lemma kernel [Curves.FreeLine] (h : Lambda l) {X Y : ℍ → ℂ}
    (cx : Continuous X) (cy : Continuous Y)
    (sqx : ∀ t, X t ^ 2 = l t) (sqy : ∀ t, Y t ^ 2 = l t - 1)
    (Xn : ∀ t, X t ≠ 0) (Yn : ∀ t, Y t ≠ 0)
    (g : Deck) (t : ℍ) :
    g.val ∈ Γ(4) ↔ X (g • t) = X t ∧ Y (g • t) = Y t := by
  obtain ⟨f,fx⟩ := character X cx Xn fun k u => by rw [sqx, sqx, h.invar]
  obtain ⟨d,dy⟩ := character Y cy Yn fun k u => by rw [sqy, sqy, h.invar]
  let F := f.prod d
  have onto : Function.Surjective F := by
    rintro ⟨v,w⟩
    have sq : (unit v * X t)^2 = l t := by rw [mul_pow, unit_sq, one_mul, sqx]
    have eq : (unit v * X t)^2 - (unit w * Y t)^2 = 1 := by
      rw [sq, mul_pow, unit_sq, one_mul, sqy]
      ring
    obtain ⟨mem,aa,bb⟩ := param (mul_ne_zero v.val.ne_zero (Xn t))
      (mul_ne_zero w.val.ne_zero (Yn t)) eq
    obtain ⟨u,hu,hu'⟩ := surj h cx cy sqx sqy Xn Yn ⟨_,mem⟩
    replace hu := hu.trans aa
    replace hu' := hu'.trans bb
    obtain ⟨k,rfl⟩ := (h.fiber t u).mp (by rw [← sq, ← hu, sqx])
    rw [fx] at hu
    rw [dy] at hu'
    exact ⟨k, Prod.ext (rootsOfUnity.coe_injective (mul_right_cancel₀ (Xn _) hu))
      (rootsOfUnity.coe_injective (mul_right_cancel₀ (Yn _) hu'))⟩
  have card : 4 ≤ Nat.card F.range := by
    rw [F.range_eq_top_of_surjective onto, Subgroup.card_top, Nat.card_prod,
      show Nat.card Sign = 2 from Complex.card_rootsOfUnity 2]
  have sq k : F k ^ 2 = 1 := Prod.ext (Subtype.ext (f k).property) (Subtype.ext (d k).property)
  have e : off.ker = F.ker := le_antisymm (contains h _ off_sq off_card F sq)
    (contains h F sq card off off_sq)
  rw [← off_ker, e, MonoidHom.mem_ker, Prod.ext_iff, fx, dy]
  simp [mul_eq_right₀, Xn, Yn, unit, F]

lemma model [Curves.FreeLine] [Ballast] (h : Lambda l) : Nonempty LevelFourModel := by
  have hl : Hol l := fun t => UpperHalfPlane.contMDiffAt_iff.mpr
    (h.hol.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet _ t.im_pos).contDiffAt
  obtain ⟨X,hx,sx⟩ := root l hl h.ne_zero
  obtain ⟨Y,hy,sy⟩ := root (fun t => l t - 1) (hl.sub contMDiff_const)
    (fun t => sub_ne_zero.mpr (h.ne_one t))
  have Xn t : X t ≠ 0 := fun e => h.ne_zero t (by simp [← sx t, e])
  have Yn t : Y t ≠ 0 := fun e => sub_ne_zero.mpr (h.ne_one t) (by simp [← sy t, e])
  have z t := param (Xn t) (Yn t) (by rw [sx, sy]; ring)
  let p t : D := ⟨X t + Y t, (z t).1⟩
  have hp : Hol p := by
    have : Nonempty D := ⟨p UpperHalfPlane.I⟩
    have r := hx.add hy
    intro t
    exact ((openTile D).holAt_target (r.continuous.subtype_mk _).continuousAt (by simp)).mpr (r t)
  have onto : Function.Surjective p := by
    intro w
    obtain ⟨t,e,f⟩ := surj h hx.continuous hy.continuous sx sy Xn Yn w
    exact ⟨t,Subtype.ext (show X t + Y t = (w:ℂ) by rw [e,f,a,b]; ring)⟩
  have k := kernel h hx.continuous hy.continuous sx sy Xn Yn
  have fiber t u : p t = p u ↔ ∃ g : Γ(4), g.val • t = u := by
    constructor
    · intro E
      have hx : X t = X u :=
        (z t).2.1.symm.trans ((congrArg (a ∘ Subtype.val) E).trans (z u).2.1)
      have hy : Y t = Y u :=
        (z t).2.2.symm.trans ((congrArg (b ∘ Subtype.val) E).trans (z u).2.2)
      obtain ⟨g,rfl⟩ := (h.fiber t u).mp (by rw [← sx, hx, sx])
      exact ⟨⟨_, (k g t).mpr ⟨hx.symm,hy.symm⟩⟩,rfl⟩
    · rintro ⟨g,rfl⟩
      obtain ⟨ex,ey⟩ := (k ⟨_,subDeck g.property⟩ t).mp g.property
      exact Subtype.ext (congrArg₂ (· + ·) ex.symm ey.symm)
  obtain ⟨m,d,act⟩ := Ballast.model (by decide : 3 ≤ 4) hp onto fiber
  have eq : ((D:Set ℂ)ᶜ) = holes := compl_compl _
  have fin := eq.symm ▸ holes.finite_toSet
  refine ⟨⟨D,fin, by rw [eq, ncard_coe_finset, holes_card], p,
    ⟨m, ⟨Sail.cap _ fin⟩, by nofun⟩, d, act, fiber, ?_⟩⟩
  have T := ModularGroup_T_pow_mem_Gamma 4 4 (by decide)
  refine ⟨d.symm ⟨_,T⟩, ?_⟩
  rw [d.apply_symm_apply]; rfl

end Level

public theorem Rudder.of_prerequisites (h : ExistsLambda) [Curves.FreeLine] [Ballast] : Rudder := by
  obtain ⟨_,l⟩ := h
  exact ⟨Level.model l⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
