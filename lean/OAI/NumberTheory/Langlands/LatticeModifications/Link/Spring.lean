module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Trill
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Till
public import OAI.NumberTheory.Langlands.AG.HeightBasic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AxleEsplanade
import OAI.NumberTheory.Langlands.AG.Ops
import OAI.NumberTheory.Langlands.AG.QC.Sec.Functions
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import OAI.NumberTheory.Langlands.AG.ValEnv.Extend

@[expose] public noncomputable section

/-!
## Green — Positive economics in normalized units

Build Verdant heights by pricing normalized touches. `Green` propagates
through rational concave increasing operations and through charging a
scalar order up to a Green cap.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open _root_.CategoryTheory AG Space Wall Till

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}

def zoom (A : ValEnv k) (s : ℝ) (p : 0 < s) : ValEnv k where
  R := A.R
  K := A.K
  ι := A.ι
  field := A.field
  inj := A.inj
  val x := A.val x / s
  val_mul a b := by rw [A.val_mul a b,add_div]
  mem a := by rw [le_div_iff₀ p,zero_mul,A.mem a]

variable {t : Parameter G}

def reduceTo (A : ValEnv k) (x : X A.R) (ne : t.val x ≠ 0)
    (s : ℝ) (p : 0 < s) (e : A.val (A.ι (t.val x)) = s) : t.Touch where
  A := zoom A s p
  x := x
  hx := ne
  norm := (div_eq_one_iff_eq p.ne').mpr e

/-- The pair of a height and normalized price. -/
structure Cast (h : VHeight t) (f : t.Touch → ℝ) : Prop where
  green : h.Verdant
  zoom (A x ne s p e) :
    h A ⟨x,ne⟩ = s * f (reduceTo A x ne s p e)
  top : ∃ M, ∀ a, f a ≤ M
  normalized (a : t.Touch) : h a.A ⟨a.x,a.hx⟩ = f a

def Green (f : t.Touch → ℝ) := ∃ h, Cast h f

namespace Green
open VHeight

variable {f g : t.Touch → ℝ} {r : ℝ}

private lemma scale {h : VHeight t} (a : h.Verdant) (c : Cash r) (p : 0 ≤ r) :
    (r • h).Verdant := by
  obtain ⟨q,rfl⟩ := c
  rw [Rat.cast_smul_eq_qsmul]
  exact a.smul_rat (by exact_mod_cast p)

lemma const (c : Cash r) : Green (t := t) (fun _ => r) := by
  refine ⟨r • scalar t, ?_,fun A x ne s p e => ?_,⟨_,fun _ => le_rfl⟩,fun a => ?_⟩
  · rcases le_total 0 r with h|h
    · exact scale (verdant_scalar t) c h
    · simpa using scale (verdant_neg_scalar t) c.neg (neg_nonneg.mpr h)
  · exact e ▸ (mul_comm ..)
  · change r * a.A.val _ = r
    rw [a.norm,mul_one]

lemma zero : Green (t := t) (fun _ => 0) := const Cash.zero

lemma add (a : Green f) (b : Green g) : Green (fun x => f x + g x) := by
  obtain ⟨h,ch⟩ := a
  obtain ⟨h',d⟩ := b
  obtain ⟨m,hm⟩ := ch.top
  obtain ⟨n,hn⟩ := d.top
  refine ⟨_,ch.green.add d.green,fun A x ne s p e => ?_,
    ⟨_,fun x => add_le_add (hm x) (hn x)⟩,
    fun x => congrArg₂ (·+·) (ch.normalized x) (d.normalized x)⟩
  rw [mul_add,← ch.zoom,← d.zoom]
  rfl

lemma mul (c : Cash r) (p : 0 ≤ r) (a : Green f) : Green (fun x => r * f x) := by
  obtain ⟨h,ch⟩ := a
  obtain ⟨m,hm⟩ := ch.top
  refine ⟨_,scale ch.green c p,fun A x ne s hp e => ?_,
    ⟨_,fun x => mul_le_mul_of_nonneg_left (hm x) p⟩,
    fun x => congrArg (r * ·) (ch.normalized x)⟩
  rw [mul_left_comm,← ch.zoom]
  rfl

lemma div (a : Green f) (c : Cash r) (p : 0 ≤ r) : Green (fun x => f x / r) := by
  simp only [div_eq_inv_mul]
  exact mul c.inv (inv_nonneg.mpr p) a

lemma clip (a : Green f) (b : Green g) : Green (fun x => min (f x) (g x)) := by
  obtain ⟨h,ch⟩ := a
  obtain ⟨h',d⟩ := b
  obtain ⟨m,hm⟩ := ch.top
  refine ⟨_,ch.green.inf d.green,fun A x ne s p e => ?_,
    ⟨_,fun x => (min_le_left ..).trans (hm x)⟩,
    fun x => congrArg₂ min (ch.normalized x) (d.normalized x)⟩
  rw [mul_min_of_nonneg _ _ p.le,← ch.zoom,← d.zoom]
  rfl

lemma congr (a : Green f) (h : ∀ x, f x = g x) : Green g := (funext h) ▸ a

variable {ι : Type*}

lemma total {s : Finset ι} {f : ι → t.Touch → ℝ} (a : ∀ i, Green (f i)) :
    Green (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (t := t))
  | insert i _ h ih =>
    simp only [Finset.sum_insert h]
    exact add (a i) ih

lemma lowest {s : Finset ι} {n : s.Nonempty} {f : ι → t.Touch → ℝ}
    (a : ∀ i, Green (f i)) :
    Green (fun x => s.inf' n fun i => f i x) := by
  classical
  induction n using Finset.Nonempty.cons_induction with
  | singleton i => simpa using a i
  | cons i s _ hs ih => simpa only [Finset.inf'_cons hs] using clip (a i) ih

private lemma signal {h : VHeight t} (b : ByList h)
    (unit : ∀ {A : ValEnv k} (x : X A.R) (hx), IsUnit (t.val x) → h A ⟨x,hx⟩ = 0) :
    h.Verdant := by
  refine b.listed.verdant ⟨?_,unit⟩
  obtain ⟨ι,_,s,w⟩ := b
  intro A B e x hx hy
  obtain ⟨l,i,hi,eqn⟩ := w A x hx
  obtain ⟨m,j,hj,eqn'⟩ := w B (X.map e.r x) hy
  have map i : B.ι ((s i).eval (X.map e.r x)) = e.j (A.ι ((s i).eval x)) := by
    rw [← e.comm]
    exact congrArg (fun z : B.R => B.ι z) ((s i).naturality (x := x) e.r rfl).symm
  have nz i : ((s i).eval (X.map e.r x) : B.R) ≠ 0 ↔ ((s i).eval x : A.R) ≠ 0 := by
    refine B.ι_eq_zero.not.symm.trans ?_
    rw [map]
    exact ((map_ne_zero e.j.hom).trans A.ι_eq_zero.not)
  apply le_antisymm
  · have n := (nz j).mp hj
    rw [eqn',map,e.val (A.ι_eq_zero.not.mpr n)]
    exact l j n
  · have z := m i ((nz i).mpr hi)
    rw [map,e.val (A.ι_eq_zero.not.mpr hi),← eqn] at z
    exact z

private lemma capByList {h : VHeight t} (b : ByList h) (s : (QC.unit X).Sec) :
    ByList fun A x => trill A 1 (h A x) (s.eval x.1) := by
  obtain ⟨ι,_,u,w⟩ := b
  refine ⟨Option ι,inferInstance,fun i => i.elim s u,fun A x hx => ?_⟩
  obtain ⟨l,i,n,e⟩ := w A x hx
  dsimp only
  constructor
  · rintro (_|j) nz
    · dsimp only [Option.elim_none] at nz ⊢
      rw [trill.ne A nz,one_mul]; exact min_le_right ..
    · exact (trill.cap ..).trans (l j nz)
  rcases eq_or_ne (s.eval x : A.R) 0 with z|nz
  · exact ⟨some i,n, by rw [z,trill.zero,e]; rfl⟩
  rw [trill.ne A nz,one_mul]
  rcases min_choice (h A ⟨x,hx⟩) (A.val (A.ι (s.eval x))) with m|m
  · exact ⟨some i,n,m.trans e⟩
  · exact ⟨none,nz,m⟩

private lemma pitch (s : (QC.unit X).Sec) (n : ℕ) :
    Green (t := t) (fun a => trill a.A 1 n (s.eval a.x)) := by
  have b := capByList ((byList_scalar t).nsmul n) s
  have p (A : ValEnv k) x :
      (n • scalar t) A x = n * A.val (A.ι (t.val x.1)) := (nsmul_eq_mul ..)
  refine ⟨_,signal b (fun {A} x hx u => ?_),?_,
    ⟨_,fun _ => trill.cap ..⟩, fun a => ?_⟩
  · rw [p,A.val_isUnit u,mul_zero]
    exact le_antisymm (trill.cap ..) (trill.nonneg _ zero_le_one le_rfl _)
  · intro A x ne r rp hx
    rw [p,hx]
    change trill A 1 _ (s.eval x) = r * trill (zoom A r rp) 1 n (s.eval x)
    rcases eq_or_ne (s.eval x : A.R) 0 with z|nz
    · erw [z,trill.zero,trill.zero,mul_comm]
    · rw [trill.ne A nz,trill.ne (zoom A r rp) nz,one_mul,one_mul,mul_min_of_nonneg _ _ rp.le]
      change _ = min _ (r * (A.val (A.ι (s.eval x)) / r))
      rw [mul_div_cancel₀ _ rp.ne',mul_comm]
  · rw [p,a.norm,mul_one]

lemma rate (a : Green f) (c : Cash r) (p : 0 < r)
    (coord : {R : CommAlgCat.{0} k} → X R → R)
    (map : ∀ {R T : CommAlgCat.{0} k} (e : R ⟶ T) x, e (coord x) = coord (X.map e x)) :
    Green (fun x => trill x.A r (f x) (coord x.x)) := by
  obtain ⟨M,top⟩ := a.choose_spec.top
  obtain ⟨n,e⟩ := exists_nat_ge (M/r)
  let s : (QC.unit X).Sec := ⟨coord,by rintro _ _ _ _ g rfl; exact map _ _⟩
  refine (clip a (mul c p.le (pitch s n))).congr fun x => ?_
  rw [← trill.scale _ p.le,mul_one]
  exact trill.shorter x.A ((top x).trans ((div_le_iff₀' p).mp e))

end Green
end OAI.NumberTheory.Langlands.LatticeModifications.Link

/-!
## Probe — Nonnegativity and support from algebraically closed normalized touches
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open _root_.CategoryTheory AG Space

lemma Cast.probe {k : Type} [CommRing k] {X Y : Space k} {G : GD X}
    {t : Parameter G} {f : t.Touch → ℝ} {h : VHeight t}
    (c : Cast h f) (F : X ⟶ Y) (P : Y.Pt → Prop)
    (hf : ∀ a : t.Touch, IsAlgClosed a.A.K →
      0 ≤ f a ∧ (f a ≠ 0 → P (a.A.center (F.app a.x)))) (A : ValEnv k) (x : X A.R) (hx) :
    0 ≤ h A ⟨x,hx⟩ ∧ (h A ⟨x,hx⟩ ≠ 0 → P (A.center (F.app x))) := by
  by_cases u : IsUnit (t.val x)
  · rw [c.green.regular.unit x hx u]
    simp
  have pos : 0 < A.val (A.ι (t.val x)) := lt_of_le_of_ne
    (A.val_nonneg (mt A.ι_eq_zero.mp hx))
    (Ne.symm (mt (A.val_eq_zero_iff (mt A.ι_eq_zero.mp hx)).mp u))
  obtain ⟨B,⟨e⟩,alg⟩ := A.extend_algClosed
  have ne : t.val (X.map e.r x) ≠ 0 := by rw [← t.map]; exact e.ne_r hx
  have v : B.val (B.ι (t.val (X.map e.r x))) = A.val (A.ι (t.val x)) := by
    rw [← t.map]; exact e.val_r hx
  rw [c.green.regular.ext e x hx ne, c.zoom B _ ne _ pos v]
  obtain ⟨l,p⟩ := hf (reduceTo B _ ne _ pos v) alg
  refine ⟨mul_nonneg pos.le l,fun z => ?_⟩
  have s : B.center (F.app (X.map e.r x)) = A.center (F.app x) := by
    rw [F.naturality,ValEnv.center,ValEnv.center,point_map]
    congr 1
    apply PrimeSpectrum.ext
    have := e.isLocal_r
    exact IsLocalRing.maximalIdeal_comap e.r.hom.toRingHom
  rw [← s]
  exact p (right_ne_zero_of_mul z)

end OAI.NumberTheory.Langlands.LatticeModifications.Link

/-!
## Spring — Well-supported bills along an axle

Build single bills at a time via `peddle`. The calendar circulation
criterion `Handles` only needs local matching (of Tape prices).
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open AG Space Wall Scene Axle _root_.CategoryTheory MulOpposite
open Wall

variable {R : Roster} {S : Shape R} {D : Setting R}
    {F : FieldOver R.toGround}

/-- The clock and arm of our normalization. -/
structure Spring {G : Ground} (F : FieldOver G) where
  t : unitBall F.K
  v : ℝ
  pos : 0 < v
  ne : t ≠ 0
  value : -Real.log ‖t‖ = v



namespace Spring

section
variable {G : Ground} {F : FieldOver G} (s : Spring F)

lemma small : ‖s.t‖ < 1 :=
  lt_of_not_ge fun h => not_le_of_gt s.pos (s.value ▸ neg_nonpos.mpr (Real.log_nonneg h))

def through := s.v / 4

lemma through_pos : 0 < s.through := div_pos s.pos (by norm_num)

def tick : G.line F.ring :=
  (inv (core.proj G.p F.ring)) (s.t : F.ring)

lemma tick_eq : core.proj G.p F.ring s.tick = (s.t : F.ring) :=
  ConcreteCategory.congr_hom (IsIso.inv_hom_id (core.proj _ _)) _

abbrev env := F.valEnv s.pos

lemma alg : IsAlgClosed s.env.K := IsAlgClosed.of_ringEquiv _ _
  (RingEquiv.refl F.K)

def extender : (zoom F.naturalEnv s.v s.pos).Ext s.env where
  r := 𝟙 F.ring
  j := 𝟙 _
  comm _ := rfl
  val _ := (congrArg (· / s.v) (div_one _)).symm
end

variable (s : Spring F)

lemma measured : F.naturalEnv.val (F.naturalEnv.ι (core.proj R.p F.ring s.tick)) = s.v := by
  rw [s.tick_eq]
  exact (div_one _).trans s.value

def read (S : Shape R) (z : R.meadow S.Rung F.ring) : (clock S).Touch where
  A := s.env
  x := (s.tick,z)
  hx := fun h => s.ne (s.tick_eq.symm.trans h)
  norm := by
    change -Real.log ‖(core.proj R.p F.ring s.tick : unitBall F.K)‖ / s.v = 1
    rw [s.tick_eq,s.value,div_self s.pos.ne']

lemma fires {p : (clock S).Touch → ℝ} {h} (c : Cast h p)
    (z) (u : R.line F.ring) (hu) (hu' : core.proj R.p F.ring u = (s.t : F.ring)) :
    h F.naturalEnv ⟨(u,z),hu⟩ = s.v * p (read s S z) := by
  have := (ConcreteCategory.bijective_of_isIso (core.proj R.p F.ring)).injective
    (hu'.trans s.tick_eq.symm)
  subst u
  rw [c.zoom _ _ hu _ s.pos (s.measured (R:=R)),← c.normalized,← c.normalized (read s S z)]
  exact congrArg (s.v * ·)
    (c.green.regular.map s.extender ((R.line ×ₛ R.meadow S.Rung).map_id _ ) _ _)
end Spring

structure Stand (D : Setting R) (S : Shape R) where
  b : Badge S R.home
  draw : R.meadow S.Rung ⟶ S.atlas ⊤
  U : Set D.D
  r : ℝ

namespace Stand

variable (w : Stand D S) (s : Spring F)

structure Valid : Prop where
  large : w.U ∈ D.plaques.large
  zero : w.draw.app (Axle.zero S) = w.b.data
  isolated : Isolated w.b w.draw
  pos : 0 < w.r
  small : w.r ≤ 1

def axle (h : VHeight (clock S)) : Axle D S :=
  ⟨w.b, w.draw, w.U, h, w.r⟩

abbrev Sees (x : (residual S F).Strings) (d : D.Stone) (z : R.meadow S.Rung F.ring) :=
  (w.axle 0).Visits s.through x d z

abbrev window := D.plaques.extend w.U

/-- Matching transverse samples. -/
structure ReadsLike (z z' : R.meadow S.Rung F.ring) where
  y : (residual S F).Framed
  y' : (residual S F).Framed
  d : D.Stone
  j : R.JAll
  by_y : Deputizes w.b w.draw y z
  by_y' : Deputizes w.b w.draw y' z'
  left : d ∈ w.window
  right : op j⁻¹ • d ∈ w.window
  stab : j ∈ w.b.coast.stab
  parity : Parity w.b.coast w.r s.through (j • y.strings) y'.strings

structure Handles (p : (clock S).Touch → ℝ) : Prop where
  green : Green p
  probe (a) : IsAlgClosed a.A.K →
    0 ≤ p a ∧ (p a ≠ 0 → a.A.center a.x.2 = spot (Axle.zero S))
  like {z z'} : w.ReadsLike s z z' → p (s.read S z) = p (s.read S z')

def tariff (p : (clock S).Touch → ℝ) : Tariff D (residual S F) :=
  (w.axle 0).fare s.through fun z => s.v * p (s.read S z)

variable {w s} {p : (clock S).Touch → ℝ}

lemma tariff_zero {x d} (n : ¬ ∃ z, w.Sees s x d z) :
    w.tariff s p x d = 0 := dite_eq_right n

namespace Handles
variable (g : w.Valid) (g' : w.Handles s p)
include g g'

private lemma match_ (h) :
    (w.axle h).Match s.through fun z => s.v * p (s.read S z) :=
  ⟨g.small, s.through_pos, fun hy hy' _ _ l j r e =>
    congrArg (s.v * ·) (g'.like ⟨_,_,_,_,hy,hy',l,r,j,e⟩)⟩

lemma tariff_eq {x d z} (hz : w.Sees s x d z) :
    w.tariff s p x d = s.v * p (s.read S z) :=
  (match_ g g' 0).fare hz

/-- Produce a working axle. -/
lemma peddle [DeputyLaw S] :
    ∃ h : VHeight (clock S), Cast h p ∧ (w.axle h).Good ∧
      (w.axle h).Weather s.t s.through (w.tariff s p) := by
  obtain ⟨h,c⟩ := g'.green
  have good : (w.axle h).Good :=
    let e := c.probe prod.snd (· = spot (Axle.zero S)) g'.probe
    ⟨g.large,g.zero,g.isolated,g.pos,c.green,
      fun A x => (e A _ x.2).1,
      fun A _ _ ht => (e A _ ht).2⟩
  have le : s.through ≤ -Real.log ‖s.t‖ / 2 := by
    unfold Spring.through
    rw [s.value]
    linarith only [s.pos]
  exact ⟨h,c,good,(match_ g g' h).weather good s.ne s.small le
    fun z u hu e => (s.fires c z u hu e).symm⟩

end Handles
end Stand

end OAI.NumberTheory.Langlands.LatticeModifications.Link
