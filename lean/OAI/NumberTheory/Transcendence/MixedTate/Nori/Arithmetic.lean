module

public import OAI.NumberTheory.Transcendence.Geo.Gauge.Restriction
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.NSys
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Reader
public import OAI.NumberTheory.Transcendence.Groups.RSys.FullOn
public import OAI.NumberTheory.Transcendence.Groups.RSys.Joint
public import OAI.NumberTheory.Transcendence.Groups.RSys.Hom
import OAI.NumberTheory.Transcendence.Groups.BotTwist
import OAI.NumberTheory.Transcendence.MixedTate.Nori.Fiber

/-! # Arithmetic Nori systems

The category of gauge systems with periods over the base field.
This extends `NSys` (`qbar`) to other fields, notably ℚ.
We give a base change API; later we will establish how gauges behave,
giving full faithfulness after passing to the algebraic closure but
retaining jumps over ℚ.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence
open Groups MumfordTate Cell

variable {k l : Type} [Field k] [Field l]
  {s : k →+* ℂ} {t : l →+* ℂ} {u : k →+* l}
  {K L : IntermediateField ℚ ℂ}
  {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

namespace MixedTate


abbrev ASys (s : k →+* ℂ) (K : IntermediateField ℚ ℂ) := RSys K (Gauge s)

def _root_.OAI.NumberTheory.Transcendence.Cell.Frames.aSys {X : Cell (SchFT k)} {i : ℤ}
    (r : X.Frames s i n) (K : IntermediateField ℚ ℂ) : ASys s K n where
  P := r.period
  T := (X.gsys s i r.b).T

variable (s K)

def ASys.cells : RSys.Pred K (Gauge s) :=
  fun {n} _ _ X =>
    ∃ (Y : Cell (SchFT k)) (i : ℤ) (r : Y.Frames s i n), r.aSys K = X

abbrev IsArNori : RSys.Pred K (Gauge s) := (ASys.cells s K).Generate

lemma tensorClosed_isArNori : (IsArNori s K).TensorClosed :=
  (ASys.cells s K).tensorClosed_generate

def aTate : ASys s K Unit where
  P := hTate.P
  T := (GSys.tate s).T

variable {s K}

lemma isArNori_qbar : IsArNori qbarMap qbar = IsNoriSys := rfl
lemma aTate_qbar : aTate qbarMap qbar = nTate := rfl

lemma _root_.OAI.NumberTheory.Transcendence.Cell.Frames.aSys_qbar {X : Cell (SchFT qbar)} {i : ℤ}
    (r : X.Frames qbarMap i n) : r.aSys qbar = r.nsys := rfl

abbrev ASys.bc (X : ASys s K n) (u : k →+* l) (hu : t.comp u = s)
    (L : IntermediateField ℚ ℂ) : ASys t L n :=
  X.restrict L (Gauge.res u hu)

abbrev ASys.forget (X : ASys s K n) : GSys s n := X.restrict ⊤ id

abbrev ratInC := algebraMap ℚ ℂ
abbrev resQ : Gauge qbarMap →* Gauge ratInC :=
  Gauge.res (algebraMap ℚ qbar) (Subsingleton.elim ..)

abbrev ASys.geom (X : ASys ratInC ⊥ n) : NSys n := X.restrict qbar resQ

/-- Gauge factorization over ℚ. -/
class ArithmeticFactor : Prop where
  factor (g : Gauge ratInC) :
    ∃ (σ : GalC) (h : Gauge qbarMap), g = jumpGauge ratInC σ * resQ h

class ArithmeticData : Prop where
  jump {k : Type} [Field k] {s : k →+* ℂ} {K : IntermediateField ℚ ℂ}
    (hs : LandsIn s K) {X : Cell (SchFT k)} {i : ℤ}
    {n : Type} [DecidableEq n] [Fintype n] (r : X.Frames s i n)
    {σ : GalC} (hσ : Fixes σ K) :
    (r.aSys K).T (jumpGauge s σ) = (r.aSys K).jump σ
  along {k l : Type} [Field k] [Field l] {s : k →+* ℂ} {t : l →+* ℂ}
    {K : IntermediateField ℚ ℂ} (ht : LandsIn t K)
    {u : k →+* l} (hu : t.comp u = s)
    {X : Cell (SchFT k)} {Y : Cell (SchFT l)} (f : Along Y X (Sp.map u))
    {i : ℤ} {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    (a : X.Frames s i n) (b : Y.Frames t i m) :
    ((a.aSys K).bc u hu K).IsHom (b.aSys K) (f.pullMat hu a.b b.b)
  tate : ∃ r : (single (Gm ℚ)).Frames ratInC 1 Unit, (r.aSys ⊥).dual = aTate ratInC ⊥

variable {A : ASys s K n} {B : ASys s K m}

abbrev arithmeticReader (s : k →+* ℂ) (K : IntermediateField ℚ ℂ) :
    RSys.Gen K (Gauge s) → Gauge s :=
  Sum.elim id (fun σ => jumpGauge s σ.val)

namespace IsArNori

lemma forget (ha : IsArNori s K A) : IsNori s A.forget := by
  apply ha.restrict le_top id
  rintro _ _ _ _ ⟨_,_,r,rfl⟩
  exact (isNori_gsys s r.b).of_T_eq rfl

lemma T_mul (ha : IsArNori s K A) (g h) :
    A.T (g*h) = A.T g * A.T h := ha.forget.T_mul g h

variable [ArithmeticData] (ha : IsArNori s K A) (hb : IsArNori s K B)
  (hs : LandsIn s K)
include ha hs

lemma T_jumpGauge {σ : GalC} (hσ : Fixes σ K) :
    A.T (jumpGauge s σ) = A.jump σ := by
  refine ha.gen_eq (i := .inl _) (j := .inr ⟨_,hσ⟩) ?_
  rintro _ _ _ _ ⟨_,_,r,rfl⟩
  exact ArithmeticData.jump hs r hσ

lemma reads : RSys.Reads (arithmeticReader s K) A.forget A where
  read
    | .inl _ => rfl
    | .inr σ => ha.T_jumpGauge hs σ.prop

lemma group_eq : A.group = A.forget.group :=
  le_antisymm (ha.reads hs).group_le
    (A.forget.group_top_le A.zClosed_group A.definedOver_group A.T_mem_group)

lemma isSub_iff {U} :
    A.IsSub U ↔ DefinedOver ℚ (SetLike.coe U) ∧ ∀ g, MatStable (A.T g).val U :=
  (RSys.isSub_congr (ha.group_eq hs)).trans GSys.isSub_iff

include hb

lemma joint_eq : A.joint B = A.forget.joint B.forget :=
  let h := group_eq (.sum ha hb) hs
  le_antisymm (RSys.joint_le_iff_sum.mpr h.le) (RSys.joint_le_iff_sum.mpr h.ge)

lemma isHom_forget {f} : A.IsHom B f ↔ A.forget.IsHom B.forget f := by
  simp only [RSys.isHom_iff_joint, ha.joint_eq hb hs]

lemma isHom_iff {f} :
    A.IsHom B f ↔ IsRationalPoint ℚ f ∧ ∀ g, f * (A.T g).val = (B.T g).val * f :=
  (ha.isHom_forget hb hs).trans GSys.isHom_iff

lemma subquotient_forget : A.Subquotient B ↔ A.forget.Subquotient B.forget :=
  ⟨fun h => h.of_joint_le (ha.joint_eq hb hs).ge, fun h => h.of_joint_le (ha.joint_eq hb hs).le⟩

end IsArNori
end MixedTate

namespace Cell.Frames

open MixedTate

variable {X : Cell (SchFT k)} {i : ℤ} (r : X.Frames s i n) (K)

lemma aSys_T (g : Gauge s) : (r.aSys K).T g = g.gl X i r.b := rfl
lemma aSys_P : (r.aSys K).P = r.period := rfl

lemma isArNori_aSys : IsArNori s K (r.aSys K) :=
  .of ⟨_,_,r,rfl⟩

variable [ArithmeticData] {K}

lemma isHom_bc_aSys (ht : LandsIn t L) (hu : t.comp u = s)
    {Y : Cell (SchFT l)} (f : Along Y X (Sp.map u)) (q : Y.Frames t i m) :
    ((r.aSys K).bc u hu L).IsHom (q.aSys L) (f.pullMat hu r.b q.b) :=
  ArithmeticData.along ht hu f r q

lemma isomorphic_bc_aSys (ht : LandsIn t L) (hu : t.comp u = s)
    {Y : Cell (SchFT l)} {f : Along Y X (Sp.map u)} (hf : f.IsCart) (q : Y.Frames t i m) :
    ((r.aSys K).bc u hu L).Isomorphic (q.aSys L) :=
  ⟨_, r.isHom_bc_aSys ht hu f q,
    (LinearMap.bijective_toMatrixOver_mulVec ..).mpr (hf.bijective_pullB ..)⟩

lemma isHom_aSys_pull (hs : LandsIn s K) {Y : Cell (SchFT k)}
    (f : Y ⟶ X) (q : Y.Frames s i m) :
    (r.aSys K).IsHom (q.aSys K) (pullMat s f r.b q.b) :=
  ((r.isArNori_aSys K).isHom_iff (q.isArNori_aSys K) hs).mpr <|
    GSys.isHom_iff.mp (isHom_gsys_pull s f r.b q.b)

lemma isomorphic_aSys (hs : LandsIn s K) (q : X.Frames s i m) :
    (r.aSys K).Isomorphic (q.aSys K) :=
  ⟨_, r.isHom_aSys_pull hs (𝟙 _) q,
    (LinearMap.bijective_toMatrixOver_mulVec ..).mpr (by
      unfold pullB; rw [pullS_id]; exact Function.bijective_id)⟩

end Cell.Frames

namespace MixedTate

lemma bc_aTate (hu : t.comp u = s) :
    (aTate s K).bc u hu L = aTate t L := by
  refine RSys.ext rfl (funext fun g => ?_)
  apply gl1.injective
  change gl1 ((GSys.tate s).T (Gauge.res u hu g)) = gl1 ((GSys.tate t).T g)
  apply Units.ext
  rw [GSys.tate_gl1, GSys.tate_gl1, Gauge.res_chi]

variable [ArithmeticData] [Frames.Existence]

lemma isNori_iff_arithmetic (hs : LandsIn s K) {Y : GSys s n} :
    IsNori s Y ↔ ∃ X : ASys s K n, IsArNori s K X ∧ X.T = Y.T := by
  constructor
  · intro h
    have inc : IsNori s ≤ (IsArNori s K).Reading (arithmeticReader s K) := by
      refine RSys.Pred.generate_le ?_ ((tensorClosed_isArNori s K).reading _ _)
      rintro _ _ _ _ ⟨_,_,b,rfl⟩
      have hn := (Frames.ofB b).isArNori_aSys K
      exact ⟨_, ⟨(hn.reads hs).read⟩, hn⟩
    obtain ⟨X,hr,hX⟩ := inc _ _ _ _ h
    exact ⟨X,hX,(funext hr.inl).symm⟩
  · rintro ⟨X,hX,e⟩
    exact hX.forget.of_T_eq e

lemma IsArNori.bc {A : ASys s K n} (ha : IsArNori s K A)
    (ht : LandsIn t L) (hu : t.comp u = s) (hle : K ≤ L) :
    IsArNori t L (A.bc u hu L) := by
  apply ha.restrict hle (Gauge.res u hu)
  rintro _ _ _ _ ⟨Y,i,r,rfl⟩
  let q := (Y.bch (Sp.map u)).frames t i
  exact (tensorClosed_isArNori t L).iso (q.isArNori_aSys L)
    (r.isomorphic_bc_aSys ht hu (Y.isCart_bc _) q).symm

lemma IsArNori.geom {X : ASys ratInC ⊥ n} (h : IsArNori ratInC ⊥ X) :
    IsNoriSys X.geom :=
  h.bc .val (Subsingleton.elim ..) bot_le

omit [Frames.Existence] in
lemma isArNori_rat_tate : IsArNori ratInC ⊥ (aTate ratInC ⊥) := by
  obtain ⟨r,hr⟩ := ArithmeticData.tate
  rw [← hr]
  exact .dual (r.isArNori_aSys _)

lemma isArNori_aTate (hs : LandsIn s K) :
    IsArNori s K (aTate s K) := by
  have : CharZero k := s.charZero
  have hu : s.comp (algebraMap ℚ k) = ratInC := Subsingleton.elim ..
  rw [← bc_aTate (K := ⊥) hu]
  exact isArNori_rat_tate.bc hs hu bot_le

omit [Frames.Existence] in
lemma fullOn_resQ [ArithmeticFactor] : (IsArNori ratInC ⊥).FullOn resQ := by
  intro n _ _ X hX
  rw [RSys.fullOn_iff]
  intro g
  obtain ⟨σ,h,rfl⟩ := ArithmeticFactor.factor g
  rw [hX.T_mul, hX.T_jumpGauge .rat (Fixes.bot _)]
  exact mul_mem ((X.restrict ⊥ resQ).jump_mem_group (Fixes.bot σ))
    ((X.restrict ⊥ resQ).T_mem_group h)

end MixedTate

namespace MumfordTate.FrameRule

open Cell MixedTate

variable {I : Type*} (R : FrameRule K I) (s : k →+* ℂ)

/-- Map of slots, giving realization to R. -/
def gauges (a : I) : Gauge s := (R.slot a).gauge s

variable [Frames.Existence] {R s}

lemma Natural.restrict_aSys (h : R.Natural) (hs : LandsIn s K)
    {Y : Cell (SchFT k)} {i : ℤ} (r : Y.Frames s i n) :
    (r.aSys K).restrict K (R.gauges s) = R.obj r :=
  RSys.ext rfl (funext fun a => h.slot hs a r)

lemma Natural.geom_restrict (h : R.Natural) {X : ASys ratInC ⊥ n}
    (hX : IsArNori ratInC ⊥ X) :
    R.Geometric (X.restrict K (R.gauges ratInC)) := by
  apply hX.restrict bot_le (R.gauges ratInC)
  rintro _ _ _ _ ⟨Y,i,r,rfl⟩
  change R.Geometric ((r.aSys K).restrict _ _)
  rw [h.restrict_aSys .rat]
  exact R.geometric_rat r

end MumfordTate.FrameRule
end OAI.NumberTheory.Transcendence
