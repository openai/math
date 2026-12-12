module

public import OAI.NumberTheory.Transcendence.Curves.Paths.BarSpec
public import OAI.NumberTheory.Transcendence.Curves.Paths.VanishSpec
public import OAI.NumberTheory.Transcendence.Curves.Paths.GalExists
public import OAI.NumberTheory.Transcendence.Geo.Betti.KunB
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ModTrans
import OAI.NumberTheory.Transcendence.Deep.Artin.IntegralProof

/-!
# Trivializing finite cohomology classes on the path Cell

On powers of a smooth affine curve, we can trivialize positive-degree
finite coefficient classes by finite covers. Thus degree zero classes of
the path Cell become constant (that is, lie in the image from length 0).

Everything here is by pullback. A single cover of the curve works for
all degree zero classes and endpoint lifts, simplifying iteration.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry Module Matrix

namespace OAI.NumberTheory.Transcendence.Curves
open Cell

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

namespace FinEt

@[implicit_reducible] def compose (B : FinEt k A) (D : FinEt k B) : FinEt k A :=
  letI := ((algebraMap B D).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B D := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  { carrier := D
    tower := IsScalarTower.of_algebraMap_eq fun x =>
      (IsScalarTower.algebraMap_apply k B D x).trans
        (congrArg (algebraMap B D) (IsScalarTower.algebraMap_apply k A B x))
    finite := .trans B _
    etale := .comp A B D }

lemma compose_proj (s : k →+* ℂ) (B : FinEt k A) (D : FinEt k B) (x) :
    (B.compose D).proj s x = B.proj s (D.proj s x) := rfl

variable [SmoothCurve k A] (B : FinEt k A)

def affProj : SFT.aff k B ⟶ SFT.aff k A :=
  SFT.affMap (IsScalarTower.toAlgHom k A B)

lemma affProj_affPt (s : k →+* ℂ) (x : Sol s B) :
    B.affProj.pt x.affPt = (B.proj s x).affPt :=
  (x.affPt_comp _).symm

lemma affSec_affProj (x : Sol (.id k) B) :
    x.affSec ≫ B.affProj = (x.restrict A).affSec :=
  (x.affSec_comp _).symm

lemma compose_affProj (D : FinEt k B) :
    (B.compose D).affProj = D.affProj ≫ B.affProj :=
  SFT.affMap_comp (IsScalarTower.toAlgHom k B D) (IsScalarTower.toAlgHom k A B)

end FinEt

/-- First finite-cover input: killing H¹ in a single cover. -/
class CurveKillOne : Prop where
  kill {k : Type} [Field k] [IsAlgClosed k] (s : k →+* ℂ)
    (A : Type) [CommRing A] [Algebra k A] [SmoothCurve k A] (p : ℕ) [Fact p.Prime] :
    ∃ B : FinEt k A, Function.Surjective (B.proj s) ∧
      ∀ z, pullB (Sp.pt s) (ZMod p) 1 (singleMap B.affProj) z = 0

namespace Cobar.Raw
open Functor.LaxMonoidal

section

variable {S : Scheme.{0}} {X Y X' Y' : Cell (SFT S)} {U U' V V' : SFT S}

def Kills (s : S.pt ℂ) (R : Type) [Ring R] (f : X ⟶ X') : Prop :=
  ∀ (i : ℤ), 0 < i → ∀ z, pullB s R i f z = 0

variable {s : S.pt ℂ} {F : Type} [Field F] [KunB]

lemma Kills.tensor {f : X ⟶ X'} {g : Y ⟶ Y'} (hf : Kills s F f) (hg : Kills s F g) :
    Kills s F (f ⊗ₘ g) := by
  intro i hi z
  induction z using crossB_induction with
  | zero => rw [map_zero]
  | add a b ha hb => rw [map_add, ha, hb, zero_add]
  | cross a b e x y =>
    rw [pullS_crossS]
    rcases show 0 < a ∨ 0 < b by omega with ha | hb
    · rw [hf a ha x, map_zero]; rfl
    · rw [hg b hb y, map_zero]

lemma Kills.prod {f : U ⟶ U'} {g : V ⟶ V'} (hf : Kills s F (singleMap f))
    (hg : Kills s F (singleMap g)) : Kills s F (singleMap (f ⊗ₘ g)) := by
  intro i hi z
  change pullS (SFT.anFunctor s) F i ((singleFunctor _).map (f ⊗ₘ g)) z = 0
  apply (pullS_bijective_of_isIso (SFT.anFunctor s) F i (μ (singleFunctor _) U V)).1
  rw [map_zero, ← pullS_comp_apply, ← μ_natural, pullS_comp_apply]
  exact hf.tensor hg i hi _

lemma Kills.pw {f : U ⟶ U'} (hf : Kills s F (singleMap f)) (n : ℕ) :
    Kills s F (singleMap (pwMap f n)) := by
  induction n with
  | zero =>
    rw [pwMap_zero]
    intro i hi z
    have : Nonempty ((SFT.base S).pt s) := ⟨SFT.basePt s⟩
    have := Betti.cohom_subsingleton_contractible
      (X := (SFT.base _).pt s) (A := F) (ne_of_gt hi)
    apply (singleB s F i (SFT.base _)).injective
    exact Subsingleton.elim _ _
  | succ n ih => rw [pwMap_succ]; exact ih.prod hf

end

section Coefficient

open Function

lemma exists_zmod_ses (a b : ℕ) [NeZero b] :
    ∃ (f : ZMod a →+ ZMod (b*a)) (g : ZMod (b*a) →+ ZMod b),
      Injective f ∧ Function.Exact f g ∧ Surjective g := by
  let h : ℤ →+ ZMod (b*a) :=
    { toFun := fun i => (↑((b : ℤ) * i))
      map_zero' := by simp
      map_add' := by simp [mul_add] }
  have hh : h a = 0 := by
    change (↑((b : ℤ) * a) : ZMod (b*a)) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul]
  let f := ZMod.lift a ⟨h, hh⟩
  let g := ZMod.castHom (dvd_mul_right b a) (ZMod b)
  have hf (i : ℤ) : f i = ↑((b : ℤ) * i) := ZMod.lift_coe a ⟨h, hh⟩ i
  refine ⟨f, g.toAddMonoidHom, ?_, ?_, ZMod.castHom_surjective (dvd_mul_right b a)⟩
  · rw [injective_iff_map_eq_zero f]
    rintro z
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective z
    rw [hf, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Nat.cast_mul, mul_dvd_mul_iff_left (show (b : ℤ) ≠ 0 from NeZero.ne _)]
    exact id
  · change Function.Exact f g
    intro y
    constructor
    · obtain ⟨i, rfl⟩ := ZMod.intCast_surjective y
      rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      rintro ⟨j, rfl⟩
      exact ⟨_, hf j⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x
      rw [hf, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact dvd_mul_right _ _

lemma Kills.composite {S : Scheme.{0}} {s : S.pt ℂ} {X Y Z : Cell (SFT S)}
    {a b : ℕ} [NeZero b] {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Kills s (ZMod a) f) (hg : Kills s (ZMod b) g) :
    Kills s (ZMod (b*a)) (f ≫ g) := by
  obtain ⟨l, r, hl, e, hr⟩ := exists_zmod_ses a b
  intro i hi z
  let F := SFT.anFunctor s
  have mid : Function.Exact (Y.postS F i l) (Y.postS F i r) :=
    (Y.shortExact_postCS F hl e hr).les.mid i
  obtain ⟨y, hy⟩ := (mid (pullB s _ i g z)).mp (by rw [postS_pullS, hg i hi])
  rw [pullS_comp_apply, ←hy, ← postS_pullS, hf i hi, map_zero]

end Coefficient

lemma exists_power_killer [KunB] [CurveVanish] [CurveKillOne] [IsAlgClosed k]
    (s : k →+* ℂ)
    (A : Type) [CommRing A] [Algebra k A] [SmoothCurve k A] (m : ℕ) (hm : m ≠ 0) :
    ∃ B : FinEt k A, Function.Surjective (B.proj s) ∧
      ∀ n, Kills (Sp.pt s) (ZMod m) (singleMap (pwMap B.affProj n)) := by
  induction m using Nat.recOnMul generalizing A with
  | zero => exact False.elim (hm rfl)
  | one =>
    refine ⟨FinEt.trivial k A, fun x => ⟨x, rfl⟩, fun n i _ z =>
      (Module.subsingleton (ZMod 1) _).elim _ _⟩
  | prime p hp =>
    have := Fact.mk hp
    obtain ⟨B, hB, e⟩ := CurveKillOne.kill s A p
    refine ⟨B, hB, Kills.pw ?_⟩
    intro i hi z
    by_cases h : i = 1
    · subst i; exact e z
    · exact (CurveVanish.single s B (ZMod p) (i := i) (by omega)).elim _ _
  | mul b a hb ha =>
    have : NeZero b := ⟨left_ne_zero_of_mul hm⟩
    have : NeZero a := ⟨right_ne_zero_of_mul hm⟩
    obtain ⟨B, hB, e⟩ := hb A (NeZero.ne b)
    obtain ⟨D, hD, e'⟩ := ha B (NeZero.ne a)
    refine ⟨B.compose D, hB.comp hD, fun n => ?_⟩
    rw [B.compose_affProj, pwMap_comp, singleMap_comp]
    exact (e' n).composite (e n)

/-! ## From layers to paths -/

section Layer

variable {S : Scheme.{0}} {s : S.pt ℂ} {R : Type} [Ring R] {n : ℕ}
variable {U V W : SFT S}
variable {x y : 𝟙_ (SFT S) ⟶ U} {x' y' : 𝟙_ (SFT S) ⟶ V}

lemma lift_proj {i : ℤ} (z : (cell x y (n+1)).HB s R i)
    (hz : pullB s R i (incl x y (n+1)) z = 0) :
    ∃ w, pullB s R i (proj x y (Nat.le_succ n)) w = z := by
  obtain ⟨u, rfl⟩ := (pullS_bijective_of_isIso (SFT.anFunctor s) R i
    (lastIso x y n).hom).2 z
  rw [← pullS_comp_apply, incl_lastIso] at hz
  obtain ⟨v, rfl⟩ := (exact_δS_pullS _ R _ (sub_add_cancel i 1) u).mp hz
  rw [δS_eq, ← map_neg, ← lastIso_proj]
  simp only [pullB, pullS_comp_apply]
  have q := (pullS_bijective_of_isIso (SFT.anFunctor s) R i
    (Columns.Frame.unshift (cell x y n)).hom).2
  obtain ⟨w, hw⟩ := q (-((cell x y n).shift (-1) |>.shiftS (SFT.anFunctor s) R
    (show 1 + (i - 1) = i by omega)).symm v)
  exact ⟨w, by rw [hw]⟩

lemma Kills.layer {f : U ⟶ V} (hf : Kills s R (singleMap (pwMap f (n+1))))
    (hx : x ≫ f = x') (hy : y ≫ f = y')
    (z : (cell x' y' (n+1)).HB s R 0) :
    ∃ w, pullB s R 0 (proj x y (Nat.le_succ n)) w =
      pullB s R 0 (map (n+1) f hx hy) z := by
  apply lift_proj
  rw [← pullS_comp_apply, incl_map, pullS_comp_apply]
  apply (shiftB _ s R (neg_add_cancel (↑(n+1 : ℕ) : ℤ))).injective
  rw [map_zero, shiftS_pullS]
  exact hf _ (by omega) _

/-- Degree zero path classes pull back from length zero after f,
for any endpoint lifts. -/
def Constantizes (s : S.pt ℂ) (R : Type) [Ring R] (n : ℕ) (f : U ⟶ V) : Prop :=
  ∀ {x y x' y'} (hx : x ≫ f = x') (hy : y ≫ f = y') z, ∃ w,
    pullB s R 0 (proj x y (Nat.zero_le n)) w = pullB s R 0 (map n f hx hy) z

lemma Constantizes.zero (f : U ⟶ V) : Constantizes s R 0 f := by
  intro x y x' y' hx hy z
  rw [proj_self]
  unfold pullB
  rw [pullS_id]
  exact ⟨_, rfl⟩

lemma Constantizes.step {f : U ⟶ V} {g : V ⟶ W} (hf : Constantizes s R n f)
    (hg : Kills s R (singleMap (pwMap g (n+1)))) :
    Constantizes s R (n+1) (f ≫ g) := by
  intro a b a' b' ha hb z
  rw [← Category.assoc] at ha hb
  obtain ⟨u, hu⟩ := hg.layer ha hb z
  obtain ⟨w, hw⟩ := hf (x := a) (y := b) rfl rfl u
  refine ⟨w, ?_⟩
  rw [← map_comp _ f g rfl rfl ha hb, pullS_comp_apply, ← hu, ← pullS_comp_apply,
    map_proj, pullS_comp_apply, ← hw, ← pullS_comp_apply, proj_proj]

lemma Constantizes.pull {f : U ⟶ V} (hf : Constantizes s R n f)
    (hx : x ≫ f = x') (hy : y ≫ f = y') (z) :
    ∃ r : R, pullB s R 0 (map n f hx hy) z =
      pullB s R 0 (proj x y (Nat.zero_le n))
        (pullB s R 0 (baseIso x y).hom (unitB s R r)) := by
  obtain ⟨w, hw⟩ := hf hx hy z
  obtain ⟨u, rfl⟩ := (pullS_bijective_of_isIso (SFT.anFunctor s) R 0 (baseIso x y).hom).2 w
  obtain ⟨r, rfl⟩ := (unitB s R).surjective u
  exact ⟨r, hw.symm⟩

end Layer

/-- Over algebraically closed fields we can trivialize all path classes
at given length and modulus using a single finite étale cover. -/
lemma exists_constantizer [KunB] [CurveVanish] [CurveKillOne] [IsAlgClosed k]
    (s : k →+* ℂ) (A : Type) [CommRing A] [Algebra k A] [SmoothCurve k A]
    (m : ℕ) [NeZero m] (n : ℕ) :
    ∃ B : FinEt k A, Function.Surjective (B.proj s) ∧
      Constantizes (Sp.pt s) (ZMod m) n B.affProj := by
  induction n generalizing A with
  | zero => exact ⟨FinEt.trivial k A, fun x => ⟨x, rfl⟩, Constantizes.zero _⟩
  | succ n ih =>
    obtain ⟨B, hB, e⟩ := exists_power_killer s A m (NeZero.ne m)
    obtain ⟨D, hD, e'⟩ := ih B
    refine ⟨B.compose D, hB.comp hD, ?_⟩
    rw [B.compose_affProj]
    exact e'.step (e _)

end Cobar.Raw

open Filter Topology

namespace FinEt

variable {s : k →+* ℂ}

lemma lift_path (B : FinEt k A) {x y : Sol s A} (g : Path x y)
    (u : B.Fiber x) (v : B.Fiber y)
    (h : B.tr (.of (.mk g)) u = v) :
    ∃ q : Path (B.point u) (B.point v), ∀ r, B.proj s (q r) = g r := by
  rw [tr, PathAction.proAct_of] at h
  have e := (B.fiberIso s).symm.commutes (.mk g) u
  rw [h, Covering.act] at e
  have c := (B.proj_finCovering s).covering
  have r := g.source.trans (B.proj_point u).symm
  exact ⟨⟨c.liftPath g.toContinuousMap (B.point u) r, c.liftPath_zero _ _ r,
    congrArg Subtype.val e⟩, congrFun (c.liftPath_lifts _ _ r)⟩

lemma descends_point {D : Type} [CommRing D] [Algebra qbar D] (B : FinEt qbar D)
    {x : Sol (.id qbar) D} (u : B.Fiber (x.extend (algebraMap qbar ℂ))) :
    ∃ z : Sol (.id qbar) B, z.restrict D = x ∧ ∀ a, (z a : ℂ) = u a := by
  have hu : u.Algebraic := B.algebraic (fun d => (x d).property) u
  refine ⟨⟨(B.point u).toRingHom.codRestrict qbar hu, ?_⟩, ?_, fun _ => rfl⟩
  · intro a; exact Subtype.ext ((B.point u).commutes a)
  · exact Sol.ext fun d => Subtype.ext (u.commutes d)

end FinEt

namespace Cobar.Raw
open OAI.NumberTheory.Transcendence.MumfordTate

/-- The functional is constant equal to r on ordinary paths near p. -/
def EvalNear {M : Type} [Ring M] [SmoothCurve k A] {x y : Sol (.id k) A} {s : k →+* ℂ}
    {n : ℕ} (z : (cell x.affSec y.affSec n).HB (Sp.pt s) M 0)
    (p : ProPath (x.extend s) (y.extend s)) (r : M) : Prop :=
  ∀ᶠ q in 𝓝 p, ∀ g, ProPath.of (.mk g) = q → eval (affPath x y g) z = r

lemma EvalNear.of_cover [SmoothCurve k A] {s : k →+* ℂ} {x y : Sol (.id k) A}
    {M : Type} [Ring M] {n : ℕ} {z : (cell x.affSec y.affSec n).HB (Sp.pt s) M 0}
    {p : ProPath (x.extend s) (y.extend s)}
    (B : FinEt k A) {x' y' : Sol (.id k) B}
    (hx : x'.affSec ≫ B.affProj = x.affSec)
    (hy : y'.affSec ≫ B.affProj = y.affSec)
    (u : B.Fiber (x.extend s)) (v : B.Fiber (y.extend s)) (e : B.tr p u = v)
    (hu : x'.extend s = B.point u) (hv : y'.extend s = B.point v)
    {r : M}
    (hz : pullB (Sp.pt s) M 0 (map n B.affProj hx hy) z =
      pullB (Sp.pt s) M 0 (proj _ _ (Nat.zero_le n))
        (pullB (Sp.pt s) M 0 (baseIso _ _).hom (unitB _ M r))) :
    EvalNear z p r := by
  have ho : IsOpen {q | B.tr q u = v} := B.lc _ _ u {v}
  filter_upwards [ho.mem_nhds e]
  rintro _ he g rfl
  obtain ⟨a, ha⟩ := B.lift_path g u v he
  rw [← eval_map (affPath x' y' (a.cast hu hv)) _ B.affProj hx hy, hz, eval_proj, eval_unit]
  intro t
  rw [affPath_apply, affPath_apply, B.affProj_affPt]
  exact congrArg _ (ha t)

local notation "iQ" => algebraMap qbar ℂ

section
variable [KunB] [CurveVanish] [CurveKillOne] [ArtinKit]

lemma evalNear_qbar
    {D : Type} [CommRing D] [Algebra qbar D] [SmoothCurve qbar D]
    {x y : Sol (.id qbar) D}
    {t : qbar →+* ℂ}
    {p : ProPath (x.extend iQ) (y.extend iQ)} {q : ProPath (x.extend t) (y.extend t)}
    {σ : Gal(ℂ/ℚ)} (g : ProPath.GalRel σ p q)
    {m n : ℕ} [NeZero m] (z : (cell x.affSec y.affSec n).HB (Sp.pt iQ) (ZMod m) 0) :
    ∃ r, EvalNear z p r ∧
      EvalNear ((cell x.affSec y.affSec n).modTrans iQ t (galRes σ) m 0 z) q r := by
  obtain ⟨B, hB, hc⟩ := exists_constantizer iQ D m n
  obtain ⟨u', e⟩ := hB (x.extend iQ)
  let u := B.fiberEquiv _ ⟨u', e⟩
  let v := B.tr p u
  obtain ⟨a, ha, hu⟩ := B.descends_point u
  obtain ⟨b, hb, hv⟩ := B.descends_point v
  have hx := (B.affSec_affProj a).trans (congrArg Sol.affSec ha)
  have hy := (B.affSec_affProj b).trans (congrArg Sol.affSec hb)
  obtain ⟨r, hr⟩ := hc.pull hx hy z
  refine ⟨r, EvalNear.of_cover B hx hy u v rfl (Sol.ext hu) (Sol.ext hv) hr,
    EvalNear.of_cover B hx hy (Sol.conj σ g.source u) (Sol.conj σ g.target v)
      (g.tr_conj B u)
      (Sol.ext fun i => (g.source.base (a i)).symm.trans (congrArg σ (hu i)))
      (Sol.ext fun i => (g.target.base (b i)).symm.trans (congrArg σ (hv i)))
      ?_⟩
  have hs : LandsIn iQ qbar := .val
  have ht : LandsIn t qbar := .qbar_of_alg
  have h (i) : galRes σ (hs.lift i) = ht.lift i :=
    Subtype.ext ((coe_galRes σ _).trans (g.source.base i))
  rw [← modTrans_pullB hs ht h, hr, modTrans_pullB hs ht h,
    modTrans_pullB hs ht h]
  exact congrArg _ (congrArg _ (modTrans_unitB hs ht h m r))

end

/-! ## Base change -/

open scoped TensorProduct

namespace Base

variable [Algebra k qbar]

local notation "L" => algebraMap k qbar
local notation "A'" => qbar ⊗[k] A

def lift (x : Sol (.id k) A) : Sol (.id qbar) A' :=
  Sol.extendTensor (x.extend ((RingHom.id qbar).comp L))

lemma lift_right (x : Sol (.id k) A) (a) :
    lift x (1 ⊗ₜ[k] a) = L (x a) := by simp [lift]

lemma lift_comm [SmoothCurve k A] (x : Sol (.id k) A) :
    (SFT.Cart.base _).Comm (SFT.affCart k qbar A) (lift x).affSec x.affSec := by
  change Sp.map (lift x).toRingHom ≫ Sp.map (Algebra.TensorProduct.includeRight (R := k)).toRingHom =
    Sp.map L ≫ Sp.map x.toRingHom
  rw [← Sp.map_comp, ← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext (lift_right x))

variable {t : qbar →+* ℂ} {x y : Sol (.id k) A}

abbrev e : Sol t A' ≃ₜ Sol (t.comp L) A := Sol.tensorHomeomorph

lemma lift_down (x : Sol (.id k) A) :
    x.extend (t.comp L) = e ((lift x).extend t) :=
  Sol.ext fun a => (congrArg t (lift_right x a)).symm

lemma lift_up (x : Sol (.id k) A) :
    (lift x).extend t = e.symm (x.extend (t.comp L)) := by
  rw [lift_down x, Homeomorph.symm_apply_apply]

abbrev f : C(Sol t A', Sol (t.comp L) A) := ⟨e, e.continuous⟩
abbrev g : C(Sol (t.comp L) A, Sol t A') := ⟨e.symm, e.symm.continuous⟩

def down (p : ProPath ((lift x).extend t) ((lift y).extend t)) :
    ProPath (x.extend (t.comp L)) (y.extend (t.comp L)) :=
  (p.map f).cast (lift_down x) (lift_down y)

def up (p : ProPath (x.extend (t.comp L)) (y.extend (t.comp L))) :
    ProPath ((lift x).extend t) ((lift y).extend t) :=
  (p.map g).cast (lift_up x) (lift_up y)

lemma up_down (p : ProPath ((lift x).extend t) ((lift y).extend t)) : up (down p) = p := by
  erw [up, down, ProPath.map_cast,
    ProPath.map_leftInverse (f := f (t := t) (A := A)) (g := g) e.left_inv,
    ProPath.cast_cast, ProPath.cast_cast, ProPath.cast_rfl]

lemma down_up (p : ProPath (x.extend (t.comp L)) (y.extend (t.comp L))) : down (up p) = p := by
  erw [down, up, ProPath.map_cast,
    ProPath.map_leftInverse (f := g (t := t) (A := A) (k := k)) (g := f) e.right_inv,
    ProPath.cast_cast, ProPath.cast_cast, ProPath.cast_rfl]

variable [SmoothCurve k A] {n : ℕ}

abbrev pull := cart (SFT.affCart k qbar A) (lift_comm x) (lift_comm y) n

lemma pt : (Sp.map L).pt (Sp.pt t) = Sp.pt (t.comp L) := by simp

lemma evalNear_down {R : Type} [Ring R]
    (z : (cell x.affSec y.affSec n).HB (Sp.pt (t.comp L)) R 0)
    {p : ProPath ((lift x).extend t) ((lift y).extend t)}
    {r} (he : EvalNear (pull.pullB R 0 pt z) p r) :
    EvalNear z (down p) r := by
  have hu : Continuous (up (x:=x) (y:=y) (t:=t)) :=
    (ProPath.continuous_cast ..).comp (ProPath.continuous_map _)
  rw [← up_down p] at he
  filter_upwards [(hu.tendsto _).eventually he]
  rintro _ hh a rfl
  let a' := (a.map g.continuous).cast (lift_up x) (lift_up y)
  rw [← eval_cart (affPath _ _ a') (SFT.affCart k qbar A) (lift_comm x) (lift_comm y) _ pt]
  · apply hh a'
    rw [up, ProPath.map_of, ←ProPath.of_cast]
    rfl
  · intro i
    have h : (a' i).restrictTensor = a i := e.right_inv _
    rw [affPath_apply, affPath_apply, ←h, Sol.affPt_restrictTensor]
    rfl

variable [KunB] [CurveVanish] [CurveKillOne] [ArtinKit] [ProGalois]

lemma aux {σ : Gal(ℂ/ℚ)} (he : ∀ i, σ (iQ i) = t i)
    {p : ProPath (x.extend ((iQ).comp L)) (y.extend ((iQ).comp L))}
    {q : ProPath (x.extend (t.comp L)) (y.extend (t.comp L))}
    (h : ProPath.GalRel σ p q)
    {m : ℕ} [NeZero m]
    (z : (cell x.affSec y.affSec n).HB (Sp.pt ((iQ).comp L)) (ZMod m) 0) :
    ∃ r, EvalNear z p r ∧ EvalNear
      ((cell x.affSec y.affSec n).modTrans ((iQ).comp L) (t.comp L) (galRes σ) m 0 z) q r := by
  obtain ⟨q', hq⟩ : ∃ q' : ProPath ((lift x).extend t) ((lift y).extend t),
      ProPath.GalRel σ (up p) q' :=
    ⟨_, ProPath.galRel σ (Sol.conj_extend _ he) (Sol.conj_extend _ he) (up p)⟩
  have hg : ProPath.GalRel σ (down (up p)) (down q') :=
    (hq.map (Algebra.TensorProduct.includeRight (R := k)).toRingHom
      (f := f) (f' := f) (fun _ _ => rfl) (fun _ _ => rfl)).cast
      (lift_down x) (lift_down y) (lift_down x) (lift_down y)
  rw [down_up] at hg
  obtain rfl := h.unique hg
  obtain ⟨r, hr, hr'⟩ := evalNear_qbar hq (pull.pullB _ 0 pt z)
  have hs : LandsIn iQ qbar := .val
  have ht : LandsIn t qbar := .qbar_of_alg
  have g' (i) : galRes σ (hs.lift i) = ht.lift i :=
    Subtype.ext ((coe_galRes σ _).trans (he i))
  rw [pull.modTrans_pullB hs ht g' m 0 pt pt] at hr'
  exact ⟨r, down_up p ▸ evalNear_down z hr, evalNear_down _ hr'⟩

end Base

/-- Finite-coefficient compatibility: evaluation is locally constant on
paths (for the profinite topology), with limit value preserved under
simultaneous Galois transport on cohomology and paths. -/
lemma evalNear_galois [KunB] [CurveVanish] [CurveKillOne] [ArtinKit] [ProGalois]
    [SmoothCurve k A] {x y : Sol (.id k) A} {s t : k →+* ℂ}
    (hs : LandsIn s qbar)
    {p : ProPath (x.extend s) (y.extend s)} {q : ProPath (x.extend t) (y.extend t)}
    {σ : Gal(ℂ/ℚ)} (g : ProPath.GalRel σ p q)
    {m n : ℕ} [NeZero m] (z : (cell x.affSec y.affSec n).HB (Sp.pt s) (ZMod m) 0) :
    ∃ r, EvalNear z p r ∧
      EvalNear ((cell x.affSec y.affSec n).modTrans s t (galRes σ) m 0 z) q r := by
  let := hs.lift.toAlgebra
  let v := σ.toRingHom.comp iQ
  have h : t = v.comp (algebraMap k qbar) := (RingHom.ext g.source.base).symm
  subst t
  exact Base.aux (t := v) (fun _ => rfl) g z

end Cobar.Raw
end OAI.NumberTheory.Transcendence.Curves
