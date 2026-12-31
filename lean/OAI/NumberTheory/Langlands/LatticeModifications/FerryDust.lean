module

public import OAI.NumberTheory.Langlands.AG.Ideal
public import Mathlib.Topology.NoetherianSpace
public import OAI.NumberTheory.Langlands.AG.DimAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Tape
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Camera
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Corner
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WingRoom
import OAI.NumberTheory.Langlands.AG.SpaceScheme
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Strand

@[expose] public noncomputable section

/-!
## Nerve

Valuation control of coordinates on the plumb draw, via compactness and
a power membership argument. Scheme-side lemma.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link
open AG Space Filter _root_.CategoryTheory Topology

variable {k : Type} [Field k] {X : Space k}

private lemma val_pow_nat (A : ValEnv k) {f : A.R} (hf : f ≠ 0) (n : ℕ) :
    A.val (A.ι (f ^ n)) = n * A.val (A.ι f) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact A.val_isUnit isUnit_one
  | succ n ih =>
    rw [pow_succ,A.ι_mul,A.val_mul (A.ι_eq_zero.not.mpr (pow_ne_zero _ hf))
      (A.ι_eq_zero.not.mpr hf),ih,Nat.cast_succ,add_mul,one_mul]

lemma last_nerve [IsScheme X] {s : Set X.Pt} (hs : IsOpen s) (cs : IsCompact s)
    (I : QIdeal X) (f : ∀ {R}, X R → R)
    (nat : ∀ {R S} (φ : R ⟶ S) (x : X R), f (X.map φ x) = φ (f x))
    (sub : ∀ {R} (x : X R) p, point x p ∈ s → point x p ∈ I.vanishing →
      f x ∈ p.asIdeal) :
    ∀ᶠ N : ℝ in atTop, ∀ (A : ValEnv k) (x : X A.R),
      A.center x ∈ s → f x ≠ 0 → ∃ y ∈ I.val x, y ≠ 0 ∧ A.val (A.ι y) ≤ N * A.val (A.ι (f x)) := by
  refine cs.induction_on (p := fun t =>
    ∀ᶠ N : ℝ in atTop, ∀ (A : ValEnv k) (x : X A.R),
      A.center x ∈ t → f x ≠ 0 → ∃ y ∈ I.val x, y ≠ 0 ∧ A.val (A.ι y) ≤ N * A.val (A.ι (f x))) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ _ _ h => h.elim
  · exact fun _ _ le h => h.mono fun _ e _ _ hx => e _ _ (le hx)
  · intro t u ht hu
    exact (ht.and hu).mono fun _ e A x hx => Or.elim hx (e.1 A x) (e.2 A x)
  intro v hv
  obtain ⟨R,x,hx,hv',inc⟩ := IsScheme.exists_chart_subset hs hv
  refine ⟨_,mem_nhdsWithin_of_mem_nhds (hx.isOpen_range.mem_nhds hv'),?_⟩
  have : f x ∈ (I.val x).radical := by
    rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
    rintro p ⟨le,hp⟩
    exact sub x ⟨p,hp⟩ (inc ⟨_,rfl⟩) ((I.mem_vanishing ..).mpr le)
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp this
  filter_upwards [eventually_ge_atTop (n:ℝ)] with N hN A y hy hf
  have mem : (f y)^n ∈ I.val y := by
    obtain ⟨φ,rfl⟩ := hx.exists_lift_localRing y (by rw [range_ptMap_ofPoint]; exact hy)
    change (f (X.map φ x)) ^ n ∈ I.val (X.map φ x)
    erw [I.naturality,nat]
    have := Ideal.mem_map_of_mem φ.hom hn
    rwa [map_pow] at this
  refine ⟨_,mem,pow_ne_zero _ hf,?_⟩
  rw [val_pow_nat _ hf]
  exact mul_le_mul_of_nonneg_right hN (A.val_nonneg (A.ι_eq_zero.not.mpr hf))

lemma nerve [IsScheme X] {s : Set X.Pt} (hs : IsOpen s) (cs : IsCompact s)
    (I : QIdeal X) (f : ∀ {R}, X R → R)
    (nat : ∀ {R S} (φ : R ⟶ S) (x : X R), f (X.map φ x) = φ (f x))
    (sub : ∀ {R} (x : X R) p, point x p ∈ s → point x p ∈ I.vanishing →
      f x ∈ p.asIdeal) :
    ∀ᶠ N : ℝ in atTop, ∀ (A : ValEnv k) (x : X A.R),
      A.center x ∈ s → f x ≠ 0 → A.vIdeal (I.val x) ≤ N * A.val (A.ι (f x)) := by
  filter_upwards [last_nerve hs cs I (@f) nat sub] with N h A x hx n
  obtain ⟨y,mem,ne,le⟩ := h A x hx n
  exact (A.vIdeal_le mem ne).trans le

end OAI.NumberTheory.Langlands.LatticeModifications.Link

/-!
## Tension — Coordinate modulus via power membership

Nearness measured through a separating system of coordinates controls
any single regular function up to a constant in the depth.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link
open AG Space _root_.CategoryTheory Filter TopologicalSpace

variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {X : Space k}

def haze (A : ValEnv k) (d : ℝ) : Ideal A.R where
  carrier := {x | x ≠ 0 → d ≤ A.val (A.ι x)}
  zero_mem' n := (n rfl).elim
  add_mem' {x y} hx hy n := by
    rcases ValuationRing.dvd_total x y with a|b
    · have dvd : x ∣ x+y := dvd_add (dvd_refl _) a
      exact (hx (ne_zero_of_dvd_ne_zero n dvd)).trans (A.val_le_of_dvd dvd n)
    · have dvd : y ∣ x+y := dvd_add b (dvd_refl _)
      exact (hy (ne_zero_of_dvd_ne_zero n dvd)).trans (A.val_le_of_dvd dvd n)
  smul_mem' c x hx n := by
    have dvd : x ∣ c • x := dvd_mul_left _ _
    exact (hx (ne_zero_of_dvd_ne_zero n dvd)).trans (A.val_le_of_dvd dvd n)

lemma haze_anti (A : ValEnv k) : Antitone (haze A) :=
  fun _ _ le _ h n => le.trans (h n)

lemma tension [ChartDimAPI k] (hx : PerfectQP X) {ι : Type}
    (g : ∀ {R}, X R → ι → R)
    (hg : ∀ {R S} (φ : R ⟶ S) (x : X R) i, g (X.map φ x) i = φ (g x i))
    (sep : ∀ {R : CommAlgCat k} [PerfectRing R p], Function.Injective (@g R))
    (f : ∀ {R}, X R → R)
    (hf : ∀ {R S} (φ : R ⟶ S) (x : X R), f (X.map φ x) = φ (f x)) :
    ∀ᶠ N : ℝ in atTop, ∀ (A : ValEnv k) (x y : X A.R) (d : ℝ),
      (∀ i, g x i - g y i ∈ haze A (N*d)) → f x - f y ∈ haze A d := by
  have := (hx.prod hx).qcSepScheme
  have := (hx.prod hx).charted.noetherian
  let I : QIdeal (X ×ₛ X) := {
    val z := Ideal.span (Set.range fun i => g z.1 i - g z.2 i)
    naturality φ z := by
      rw [Ideal.map_span,← Set.range_comp]
      refine congrArg (fun u => Ideal.span (Set.range u)) (funext fun i => ?_)
      change g (X.map φ _) i - g (X.map φ _) i = φ.hom (_ - _)
      rw [hg,hg,map_sub] }
  let u {R} (z : (X ×ₛ X) R) := f z.1 - f z.2
  have hu {R S} (φ : R ⟶ S) (z : (X ×ₛ X) R) : u ((X ×ₛ X).map φ z) = φ (u z) := by
    change f (X.map φ _) - f (X.map φ _) = φ (_ - _)
    rw [hf,hf,map_sub]
  have sub {R} (z : (X ×ₛ X) R) q (_ : point z q ∈ Set.univ)
      (h : point z q ∈ I.vanishing) : u z ∈ q.asIdeal := by
    obtain ⟨B,_,a,ha⟩ := exists_perfect_homeomorph p (residueAlg q)
    obtain ⟨r,hr⟩ := ha.surjective ⊥
    let b := toResidue q ≫ a
    have e : X.map b z.1 = X.map b z.2 := by
      refine sep (funext fun i => ?_)
      rw [hg,hg]
      have mem : g z.1 i - g z.2 i ∈ q.asIdeal :=
        ((I.mem_vanishing ..).mp h) (Ideal.mem_span_range_self (x:=i))
      rw [← primeMap_toResidue q ⊥] at mem
      change toResidue q _ = 0 at mem
      rw [map_sub,sub_eq_zero] at mem
      exact congrArg a.hom mem
    rw [← primeMap_toResidue q ⊥,← hr]
    change b (u z) ∈ r.asIdeal
    rw [← hu]
    change f (X.map b _) - f (X.map b _) ∈ r.asIdeal
    rw [e,sub_self]
    exact r.asIdeal.zero_mem
  filter_upwards [last_nerve isOpen_univ (NoetherianSpace.isCompact _) I (@u) hu sub,
    eventually_gt_atTop 0] with N bound pos A x y d m n
  obtain ⟨w,h,ne,le⟩ := bound A (x,y) trivial n
  have inc : I.val (x,y) ≤ haze A (N*d) := Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact m i)
  exact (mul_le_mul_iff_right₀ pos).mp ((inc h ne).trans le)

end OAI.NumberTheory.Langlands.LatticeModifications.Link

/-!
## Dust — Playing a grid along an arc

At the standard spring (`tick`), we can read a grid, even off
the draw, from an atlas point and angular directions on the
sail. We need stability of this grid reading up to Through.
Dust expresses stability under small perturbations; later we'll
pair with invariance under the actor.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications

lemma Insertion.Grid.Through.trans {J C : Type} [LinearOrder J] [LinearOrder C]
    [Fintype J] [Fintype C] [Nonempty C] {G H K : Grid J C} {τ : ℝ}
    (p : G.Through H τ) (q : H.Through K τ) :
    G.Through K τ where
  bid j := (p.bid j).trans (q.bid j)
  moves j c := by
    rcases p.moves j c with e|le
    · rw [e,p.bid]
      exact q.moves j c
    right
    rcases q.moves j c with e|lt
    · rwa [← e]
    · exact lt_min (lt_min_iff.mp le).1 ((p.bid j).symm ▸ (lt_min_iff.mp lt).2)

namespace Link
open AG Space Wall Shape _root_.CategoryTheory Insertion

variable {R : Roster} {S : Shape R}
    {F : FieldOver R.toGround} (s : Spring F)
    (O : Layer S) [IsIso O.forget]

abbrev Lens (S : Shape R) (A : R.Alg) := S.atlas ⊤ A

def lensBase (O : Layer S) {A} (x : Lens S A) : S.atlas O.level A :=
  (S.forget le_top).app x

namespace Spring

variable (x : Lens S F.ring)
def plate : O.space F.ring := (inv O.forget).app (s.tick,lensBase O x)

lemma pinpoint {p : O.space F.ring} :
    p = s.plate O x ↔ O.t.app p = s.tick ∧ O.base.app p = lensBase O x := by
  erw [← ((isIso_iff_bijective O.forget).mp inferInstance _).injective.eq_iff,plate,
    ← Space.comp_app,IsIso.inv_hom_id]
  exact Prod.ext_iff

lemma plate_t : O.t.app (s.plate O x) = s.tick :=
  ((pinpoint ..).mp rfl).1

lemma plate_base : O.base.app (s.plate O x) = lensBase O x :=
  ((pinpoint ..).mp rfl).2

variable {O} {f : Fan S} (w : f.Wrap) (h : (1:ℕ∞) ≤ O.level)

def mark (x : Lens S F.ring) (y : S.sailSpace F.ring) :
    (w.sailModel O h).farm.param.Touch where
  A := s.env
  x := (s.plate O x,y)
  hx := by
    change core.proj R.p _ (O.t.app (s.plate O x)) ≠ 0
    rw [plate_t,s.tick_eq]; exact s.ne
  norm := by
    change -Real.log ‖(core.proj R.p _ (O.t.app (s.plate O x)) : unitBall F.K)‖ / s.v = 1
    rw [plate_t,s.tick_eq,s.value,div_self s.pos.ne']

end Spring

variable {O} {f : Fan S} {w : f.Wrap} {h : (1:ℕ∞) ≤ O.level}
    {J C I : Type} [LinearOrder J] [LinearOrder C]
    [Fintype J] [Fintype C] [Nonempty C]
    {D : Dialect J C S.Panel I}

namespace Wax
variable (v : Wax w h D)

abbrev pitch (s : Spring F) (x : Lens S F.ring) (y : S.sailSpace F.ring) :=
  marks v.m v.u (s.mark w h x y)

def grille (s : Spring F) (x : Lens S F.ring) (y : S.sailSpace F.ring) (z : S.Panel → ℝ) :=
  D.grid (D.bias z) (v.pitch s x y)

def Dust (d : ℝ) : Prop :=
  ∀ {F} (s : Spring F) (x x' : Lens S F.ring)
    {y y' : S.sailSpace F.ring} (e : Harness y) (e' : Harness y'),
    (∀ i, S.pixel i (lensBase O x) - S.pixel i (lensBase O x') ∈ haze s.env d) →
    (∀ j i, e.vec j i - e'.vec j i ∈ haze s.env d) →
      ∀ z, (v.grille s x y z).Through (v.grille s x' y' z) D.τ

end Wax
end Link
end OAI.NumberTheory.Langlands.LatticeModifications

/-!
## Drive

The level-one pane transition associated to an actor. Needed:
invariance of the pitch under an actual actor (tags residual);
angular vectors transform through the associated tangent transition.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link
open AG Space Wall Shape _root_.CategoryTheory
open scoped Matrix

variable {R : Roster} {S : Shape R} {O : Layer S}

abbrev cogW {A : R.Alg} (a : S.Actor ⊤ A) (j : S.Panel) :=
  Gauge.map (R.unjet A) ((S.srcLead j.1 j.2).act a)

abbrev cog {A : R.Alg} (a : S.Actor ⊤ A) (j : S.Panel) :=
  Gauge.map WittVector.constantCoeff (cogW a j)

abbrev rotor {A : R.Alg} (a : S.Actor ⊤ A) (j : S.Panel) :=
  ((S.profile j.1).step j.2).rim (cog a j)

variable [IsIso O.forget]
    {f : Fan S} {w : f.Wrap} {h : (1:ℕ∞) ≤ O.level}
    {J C I : Type} {D : Dialect J C S.Panel I}

def Wax.Drive (v : Wax w h D) : Prop :=
  ∀ {F} (s : Spring F) (x : Lens S F.ring) {a} (ha : (a : S.Actor ⊤ F.ring).Fits 0)
    {y : S.sailSpace F.ring} (e : Harness y),
      ∃ y', ∃ e' : Harness y',
        v.pitch s x y = v.pitch s (ha.act x) y' ∧
        ∀ j, e'.vec j = rotor a j *ᵥ e.vec j

end OAI.NumberTheory.Langlands.LatticeModifications.Link

/-!
## Tuned

Modulus for cone polynomials, selected before depth and readings.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link.Tables
open AG Space Wall Shape _root_.CategoryTheory Filter

variable {R : Roster} {S : Shape R} {O : Layer S}

abbrev Board (O : Layer S) := O.space ×ₛ R.meadow S.Rung
abbrev Key (O : Layer S) := Option (S.camera O.level ⊕ S.Rung)

def readKey {A} (x : Board O A) : Key O → A
  | none => core.proj R.p A (O.t.app x.1)
  | some (.inl i) => S.pixel i (O.base.app x.1)
  | some (.inr i) => core.proj R.p A (x.2 i)

lemma readKey_map {A B} (φ : A ⟶ B) (x : Board O A) (i) :
    readKey ((Board O).map φ x) i = φ (readKey x i) := by
  rcases i with _|(i|i)
  · change core.proj R.p B (O.t.app (O.space.map φ x.1)) = _
    rw [O.t.naturality]
    exact congrArg (fun f => f.hom (O.t.app x.1)) (core.map_proj R.p φ)
  · change S.pixel i (O.base.app (O.space.map φ x.1)) = _
    rw [O.base.naturality,S.pixel_map]; rfl
  · exact congrArg (fun f => f.hom (x.2 i)) (core.map_proj R.p φ)

lemma readKey_injective [IsIso O.forget] {A : R.Alg} [PerfectRing A R.p] :
    Function.Injective (readKey (O:=O) (A:=A)) := by
  intro x y eq
  have inj := (ConcreteCategory.bijective_of_isIso (core.proj R.p A)).injective
  refine Prod.ext (((isIso_iff_bijective O.forget).mp inferInstance _).injective
    (Prod.ext (inj (congrFun eq none))
      (S.ext_pixel fun i => congrFun eq (some (.inl i))))) ?_
  exact funext fun i => inj (congrFun eq (some (.inr i)))

variable {B I : Type} (t : Tables O B I)

/-- Through depth d for all keys ensures agreement on signals, to any
nonnegative level u with d at least L u. -/
def Tuned (L : ℝ) : Prop :=
  ∀ b i (A : ValEnv R.k) (x y : Board O A.R) (u : ℝ), 0 ≤ u →
    (∀ j, readKey x j - readKey y j ∈ haze A (L * u)) →
    t.trillAt A u x.1 x.2 b i = t.trillAt A u y.1 y.2 b i

lemma tuned [IsIso O.forget] [NeZero O.level] [Finite B] [Finite I]
    [ChartDimAPI R.k] [MeadowQP R.toGround] (cash : t.Cash) :
    ∀ᶠ L : ℝ in atTop, t.Tuned L := by
  have hl : PerfectQP R.line := PerfectQP.of_iso R.lineMeadow (MeadowQP.pqp _)
  have hx := (PerfectQP.of_iso (asIso O.forget) (hl.prod flightPQP)).prod
    (MeadowQP.pqp (G:=R.toGround) S.Rung)
  unfold Tuned
  refine eventually_all.mpr fun b => eventually_all.mpr fun i => ?_
  let f {A} (x : Board O A) := core.proj R.p _ ((t.polynomial b i).app x)
  have hf {A B} (φ : A ⟶ B) (x : Board O A) : f ((Board O).map φ x) = φ (f x) := by
    unfold f
    rw [(t.polynomial b i).naturality]
    exact congrArg (fun g => g.hom ((t.polynomial b i).app x)) (core.map_proj R.p φ)
  obtain ⟨N,h⟩ := (tension R.p hx (readKey (O:=O)) readKey_map
    (fun {_} _ => readKey_injective) (@f) hf).exists
  have p := cash.pos b i
  filter_upwards [eventually_ge_atTop (N * (t.rate b i)⁻¹)] with L hL A x y u uh m
  symm
  refine trill.eq_of_deep A p.le ?_
  rcases eq_or_ne (f y) (f x) with e|ne
  · exact Or.inl e
  exact Or.inr ((inv_mul_le_iff₀ p).mp (h A x y _
    (fun j => haze_anti A (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hL uh)
      (m j)) (sub_ne_zero.mpr (Ne.symm ne))))

end OAI.NumberTheory.Langlands.LatticeModifications.Link.Tables
