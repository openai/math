module

public import OAI.NumberTheory.Transcendence.Deep.Frob.Scheme
public import OAI.NumberTheory.Transcendence.Deep.Frob.Units
public import Mathlib.RingTheory.DividedPowers.Padic
import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Models for crystalline operations

A model is a family diagram over an affine PD base with choice of its reduction.
A map of models is a PD base map and a morphism of the **reductions**.
Pullback on de Rham cohomology will be constructed for maps into objects
satisfying the coordinate hypothesis.

Applications: absolute Frobenius, relative Frobenius for pairs of fibers
congruent under Frobenius. Also construct canonical PD structures, including
in the (tame) ramified case. This includes coefficients in possibly
non-flat algebras with p nilpotent.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.Crys

open CategoryTheory AlgebraicGeometry LogFam

variable {I J : Type} [SmallCategory I] [SmallCategory J]

structure Model (a : Base) (F : J ⥤ LogFam a.S) where
  special : J ⥤ LogFam a.S₀
  ι : DMap special F a.ι
  bc : ι.IsBC
  cancel (j : J) : (F.obj j).total.IsCancel

variable {a b c : Base}
variable {F : J ⥤ LogFam a.S} {G : J ⥤ LogFam b.S} {H : J ⥤ LogFam c.S}

def HasCoord {S : LogSch} (F : J ⥤ LogFam S) : Prop :=
  ∀ j, (F.obj j).π.HasCoord

lemma HasCoord.bc {S T : LogSch} {F : J ⥤ LogFam S} {G : J ⥤ LogFam T}
    (h : HasCoord G)
    {u : S ⟶ T} {f : DMap F G u} (hf : f.IsBC) :
    HasCoord F :=
  fun j => (hf.app j).hasCoord (h j)

namespace Model

variable (X : Model a F) (Y : Model b G)

@[implicit_reducible]
def standard (a : Base) (F : J ⥤ LogFam a.S) (h : HasCoord F) : Model a F :=
  ⟨_, dCart F a.strict, dCart_isBC F a.strict, fun j => (h j).cancel⟩

lemma red (j : J) :
    (a.chart.pull (F.obj j).π).IsReduction a.pd.ideal (X.ι.app j).hom :=
  a.red.baseChange (X.bc.app j).strict (X.bc.app j).sq

instance (j : J) : Mono (X.ι.app j).hom := (X.red j).mono

lemma cancel_special (j : J) : (X.special.obj j).total.IsCancel :=
  (X.bc.app j).strict.isCancel (X.cancel j)

@[implicit_reducible]
def whisker (K : I ⥤ J) : Model a (K ⋙ F) where
  special := K ⋙ X.special
  ι := X.ι.whisker K
  bc := ⟨a.strict, fun i => X.bc.app (K.obj i)⟩
  cancel i := X.cancel (K.obj i)

/-- A PD base map and a morphism of reductions. -/
structure Map (X : Model a F) (Y : Model b G) where
  base : a ⟶ b
  sp : DMap X.special Y.special base.sp

def id : X.Map X := ⟨𝟙 a, .ofHom (𝟙 X.special)⟩

/-- Reduction of a lift. -/
def ofLift (u : a ⟶ b) (f : DMap F G u.hom) : X.Map Y :=
  ⟨u, Y.bc.lift (f.comp X.ι) u.sp u.w⟩

variable {X Y} {Z : Model c H}

abbrev Map.app (f : X.Map Y) (j : J) :
    (X.special.obj j).total ⟶ (Y.special.obj j).total :=
  (f.sp.app j).hom

@[simp] lemma id_base : X.id.base = 𝟙 _ := rfl
@[simp] lemma id_app (j : J) : X.id.app j = 𝟙 _ := rfl

@[simp] lemma ofLift_base (u : a ⟶ b) (f : DMap F G u.hom) :
    (X.ofLift Y u f).base = u := rfl

@[reassoc (attr := simp)] lemma ofLift_app (u : a ⟶ b) (f : DMap F G u.hom) (j : J) :
    (X.ofLift Y u f).app j ≫ (Y.ι.app j).hom = (X.ι.app j).hom ≫ (f.app j).hom :=
  Y.bc.lift_hom (f.comp X.ι) u.sp u.w j

namespace Map

@[ext] lemma ext {f g : X.Map Y}
    (h : f.base = g.base) (he : ∀ j, f.app j = g.app j) : f = g := by
  rcases f with ⟨u, f⟩
  rcases g with ⟨v, g⟩
  cases h
  exact congrArg (mk u) (DMap.ext (funext fun j => LogFam.Map.ext (he j)))

/-- Composition, in diagram order. -/
def trans (f : X.Map Y) (g : Y.Map Z) : X.Map Z :=
  ⟨f.base ≫ g.base, g.sp.comp f.sp⟩

@[simp] lemma trans_base (f : X.Map Y) (g : Y.Map Z) :
    (f.trans g).base = f.base ≫ g.base := rfl
@[simp] lemma trans_app (f : X.Map Y) (g : Y.Map Z) (j : J) :
    (f.trans g).app j = f.app j ≫ g.app j := rfl
@[simp] lemma trans_id (f : X.Map Y) : f.trans Y.id = f :=
  ext (by simp) (by simp)
@[simp] lemma id_trans (f : X.Map Y) : X.id.trans f = f :=
  ext (by simp) (by simp)

lemma trans_assoc (f : X.Map Y) (g : Y.Map Z)
    {d : Base} {K : J ⥤ LogFam d.S} {W : Model d K} (h : Z.Map W) :
    (f.trans g).trans h = f.trans (g.trans h) :=
  ext (by simp) (by simp)

def whisker (f : X.Map Y) (K : I ⥤ J) : (X.whisker K).Map (Y.whisker K) :=
  ⟨f.base, f.sp.whisker K⟩

@[simp] lemma whisker_base (f : X.Map Y) (K : I ⥤ J) :
    (f.whisker K).base = f.base := rfl

@[simp] lemma whisker_app (f : X.Map Y) (K : I ⥤ J) (i : I) :
    (f.whisker K).app i = f.app (K.obj i) := rfl

end Map

lemma ofLift_id : X.ofLift X (𝟙 _) (.ofHom (𝟙 _)) = X.id :=
  Map.ext rfl (fun j => (cancel_mono (X.ι.app j).hom).mp (by
    rw [ofLift_app, id_app]
    exact (Category.comp_id _).trans (Category.id_comp _).symm))

lemma ofLift_trans (u : a ⟶ b) (v : b ⟶ c) (f : DMap F G u.hom) (g : DMap G H v.hom) :
    (X.ofLift Y u f).trans (Y.ofLift Z v g) = X.ofLift Z (u ≫ v) (g.comp f) :=
  Map.ext rfl (fun j => (cancel_mono (Z.ι.app j).hom).mp (by
    rw [ofLift_app (u ≫ v), Map.trans_app, Category.assoc, ofLift_app,
      ofLift_app_assoc]
    rfl))

section

variable {p : ℕ} [Fact p.Prime]
open LogSch

/-- Lifted-base absolute Frobenius. -/
def absFrob (X : Model a F) (ha : a.S₀.IsMod p)
    (φ : a ⟶ a) (e : φ.sp = frob p ha) : X.Map X :=
  ⟨φ, (dFrob X.special ha).castBase e.symm⟩

@[simp] lemma absFrob_base (ha : a.S₀.IsMod p) (φ : a ⟶ a) (e) :
    (X.absFrob ha φ e).base = φ := rfl

@[simp] lemma absFrob_app (ha : a.S₀.IsMod p) (φ : a ⟶ a) (e) (j : J) :
    (X.absFrob ha φ e).app j = frob p (ha.map (X.special.obj j).π) := rfl

lemma absFrob_naturality
    (ha : a.S₀.IsMod p) (hb : b.S₀.IsMod p)
    (φ : a ⟶ a) (ψ : b ⟶ b) (e e')
    (f : X.Map Y) (sq : f.base ≫ ψ = φ ≫ f.base) :
    f.trans (Y.absFrob hb ψ e') = (X.absFrob ha φ e).trans f :=
  Map.ext sq (fun _ => frob_naturality ..)

variable {T : LogSch} {D : J ⥤ LogFam T}
    {s : a.S ⟶ T} {t : b.S ⟶ T}
    (X Y) (ha : a.S₀.IsMod p) (u : a ⟶ b)
    (x : DMap F D s) {y : DMap G D t} (hy : y.IsBC)
    (e : a.ι ≫ u.hom ≫ t = frob p ha ≫ a.ι ≫ s)

/-- Relative Frobenius of fibers. -/
def relFrob : X.Map Y :=
  ⟨u, (hy.comp Y.bc).relFrob (x.comp X.ι) ha u.sp (by rw [Base.Hom.w_assoc, e])⟩

@[simp] lemma relFrob_base : (X.relFrob Y ha u x hy e).base = u := rfl

@[reassoc (attr := simp)] lemma relFrob_app (j : J) :
    (X.relFrob Y ha u x hy e).app j ≫ (Y.ι.app j).hom ≫ (y.app j).hom =
      frob p (ha.map (X.special.obj j).π) ≫ (X.ι.app j).hom ≫ (x.app j).hom :=
  (hy.comp Y.bc).relFrob_hom (x.comp X.ι) ha u.sp _ j

end

lemma Map.ext_bc {T : LogSch} {D : J ⥤ LogFam T}
    {t : b.S ⟶ T} {y : DMap G D t} (hy : y.IsBC)
    {f g : X.Map Y} (h : f.base = g.base)
    (he : ∀ j, f.app j ≫ (Y.ι.app j).hom ≫ (y.app j).hom =
      g.app j ≫ (Y.ι.app j).hom ≫ (y.app j).hom) :
    f = g :=
  Map.ext h (fun j => ((hy.comp Y.bc).app j).isPullback.hom_ext (he j) (by
    rw [show f.app j = (f.sp.app j).hom from rfl,
      show g.app j = (g.sp.app j).hom from rfl,
      (f.sp.app j).w, (g.sp.app j).w, h]))

section

variable {p : ℕ} [Fact p.Prime]
open LogSch

variable {a' b' : Base} {F' : J ⥤ LogFam a'.S} {G' : J ⥤ LogFam b'.S}
    {T : LogSch} {D : J ⥤ LogFam T}
    {s : a.S ⟶ T} {t : b.S ⟶ T} {s' : a'.S ⟶ T} {t' : b'.S ⟶ T}

lemma relFrob_naturality
    (X : Model a F) (Y : Model b G) (X' : Model a' F') (Y' : Model b' G')
    (ha : a.S₀.IsMod p) (ha' : a'.S₀.IsMod p)
    (u : a ⟶ b) (u' : a' ⟶ b')
    (x : DMap F D s) {y : DMap G D t} (hy : y.IsBC)
    (x' : DMap F' D s') {y' : DMap G' D t'} (hy' : y'.IsBC)
    (e e')
    (v : a ⟶ a') (w : b ⟶ b') (h : u ≫ w = v ≫ u')
    (f : DMap F F' v.hom) (g : DMap G G' w.hom)
    (hf : ∀ j, (f.app j).hom ≫ (x'.app j).hom = (x.app j).hom)
    (hg : ∀ j, (g.app j).hom ≫ (y'.app j).hom = (y.app j).hom) :
    (X.relFrob Y ha u x hy e).trans (Y.ofLift Y' w g) =
      (X.ofLift X' v f).trans (X'.relFrob Y' ha' u' x' hy' e') :=
  Map.ext_bc hy' h (by
    intro j
    simp only [Map.trans_app, Category.assoc, ofLift_app_assoc, hg, relFrob_app]
    rw [frob_naturality_assoc p (ha.map (X.special.obj j).π), ofLift_app_assoc, hf])

lemma absFrob_via_relFrob
    (X : Model a F) (Y : Model b G)
    (ha : a.S₀.IsMod p) (φ : a ⟶ a) (eφ)
    (u : a ⟶ b)
    {x : DMap F D s} (hx : x.IsBC) {y : DMap G D t} (hy : y.IsBC)
    (e)
    (w : b ⟶ a) (h : φ = u ≫ w)
    (g : DMap G F w.hom)
    (hg : ∀ j, (g.app j).hom ≫ (x.app j).hom = (y.app j).hom) :
    X.absFrob ha φ eφ =
      (X.relFrob Y ha u x hy e).trans (Y.ofLift X w g) :=
  Map.ext_bc hx h (by
    intro j
    rw [Map.trans_app, Category.assoc, ofLift_app_assoc, hg, relFrob_app, absFrob_app])

end

end Model

end OAI.NumberTheory.Transcendence.Deep.Crys

/-! ### Canonical PD bases -/

namespace PadicInt

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

lemma ext_recNil (h : IsNilpotent (p : R)) (f g : ℤ_[p] →+* R) : f = g := by
  obtain ⟨n, hn⟩ := h
  refine RingHom.ext fun x => ?_
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (toZModPow n x)
  have hd : x - z ∈ RingHom.ker (toZModPow n) := by rw [RingHom.mem_ker, map_sub, map_intCast, hz, sub_self]
  rw [ker_toZModPow, Ideal.mem_span_singleton] at hd
  obtain ⟨y, hy⟩ := hd
  rw [sub_eq_iff_eq_add] at hy
  simp [hy, hn]

lemma exists_recNil (h : IsNilpotent (p : R)) : Nonempty (ℤ_[p] →+* R) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨(ZMod.castHom (ringChar.dvd (by rw [Nat.cast_pow]; exact hn)) R).comp (toZModPow n)⟩

def recNil (h : IsNilpotent (p : R)) : ℤ_[p] →+* R := Classical.choice (exists_recNil h)

lemma comp_recNil {S : Type*} [CommRing S] (h : IsNilpotent (p : R))
    (f : R →+* S) (k : IsNilpotent (p : S)) :
    f.comp (recNil h) = recNil k :=
  ext_recNil k ..

end PadicInt

namespace OAI.NumberTheory.Transcendence.Deep.MainPD

variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

lemma auto_compatible [IsAddTorsionFree S] {I : Ideal R} {J : Ideal S}
    (P : DividedPowers I) (Q : DividedPowers J) (f : R →+* S)
    (h : I.map f ≤ J) :
    P.IsDPMorphism Q f where
  ideal_comp := h
  dpow_comp {n} a ha := by
    apply nsmul_right_injective n.factorial_ne_zero
    dsimp only
    rw [← map_nsmul f, nsmul_eq_mul, nsmul_eq_mul,
      P.factorial_mul_dpow_eq_pow ha,
      Q.factorial_mul_dpow_eq_pow (h (Ideal.mem_map_of_mem _ ha)), map_pow]

def zp (p : ℕ) [Fact p.Prime] : MainPD ℤ_[p] :=
  of p (PadicInt.dividedPowers p)

def canon (h : IsNilpotent (p : R)) : MainPD R :=
  (zp p).map (PadicInt.recNil h)

@[simp] lemma canon_π (h : IsNilpotent (p : R)) : (canon h).π = p :=
  map_natCast (PadicInt.recNil h) p

@[simp] lemma canon_ideal (h : IsNilpotent (p : R)) :
    (canon h).ideal = Ideal.span {(p : R)} := by rw [ideal, canon_π]

lemma map_canon (f : R →+* S) (h : IsNilpotent (p : R)) (k : IsNilpotent (p : S)) :
    (canon h).map f = canon k := by rw [canon, canon, map_map, PadicInt.comp_recNil h f k]

lemma canon_compatible (f : R →+* S) (h : IsNilpotent (p : R)) (k : IsNilpotent (p : S)) :
    (canon h).pd.IsDPMorphism (canon k).pd f := by
  rw [← map_canon f h k]
  exact isDPMorphism ..

lemma exists_of_dvd [IsAddTorsionFree R] (x : R)
    (h : ∀ n : ℕ, ((n + 1).factorial : R) ∣ x ^ n) :
    ∃ P : MainPD R, P.π = x := by
  have hh (n : ℕ) : ∃ c : R, (n ≠ 0 → x ∣ c) ∧ (n.factorial : R) * c = x ^ n := by
    cases n with
    | zero => exact ⟨1, by simp, by simp⟩
    | succ n =>
      obtain ⟨a, ha⟩ := h n
      exact ⟨a * x, fun _ => dvd_mul_left .., by rw [pow_succ, ha, mul_assoc]⟩
  choose c hc he using hh
  refine ⟨⟨x, c, by simpa using he 0, by simpa using he 1, fun {_} => hc _, ?_, ?_⟩, rfl⟩
  · intro m n
    apply nsmul_right_injective (mul_ne_zero m.factorial_ne_zero n.factorial_ne_zero)
    have he' := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m n)
    rw [Nat.add_sub_cancel_left] at he'
    dsimp only
    rw [nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc _ _ (c (m + n)), mul_comm _ (Nat.cast _),
      ← Nat.cast_mul, ← Nat.mul_assoc, he', he, pow_add, Nat.cast_mul, mul_mul_mul_comm, he, he]
  · intro m n hn
    obtain ⟨a, ha⟩ := hc n hn
    rw [mul_comm] at ha
    refine ⟨a, ha, ?_⟩
    apply nsmul_right_injective
      (mul_ne_zero (pow_ne_zero m n.factorial_ne_zero) m.factorial_ne_zero)
    dsimp only
    rw [nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc _ _ (c (m * n)), mul_comm _ (Nat.cast _),
      ← Nat.cast_mul, ← Nat.mul_assoc, Nat.uniformBell_mul_eq m hn, he, pow_mul', Nat.cast_mul,
      mul_mul_mul_comm, he, Nat.cast_pow, ← mul_pow, ← mul_pow, mul_assoc, ← ha, he]

lemma fact_dvd (f : ℤ_[p] →+* R) {x : R} {e : ℕ}
    (he : e < p) (hx : x ^ e = p) (n : ℕ) :
    ((n + 1).factorial : R) ∣ x ^ n := by
  let a := (n + 1).factorial
  let v := padicValNat p a
  have hv : PadicInt.valuation (a : ℤ_[p]) = v := by
    apply (Nat.cast_injective (R := ℤ))
    rw [← PadicInt.valuation_coe, PadicInt.coe_natCast, Padic.valuation_natCast]
  have hd : (a : ℤ_[p]) ∣ (p : ℤ_[p]) ^ v := by
    have ha : (a : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [PadicInt.unitCoeff_spec ha, hv]
    simp
  have hd' := map_dvd f hd
  rw [map_pow, map_natCast, map_natCast, ← hx, ← _root_.pow_mul] at hd'
  exact hd'.trans (pow_dvd_pow x <| (Nat.mul_le_mul_right v
    (Nat.le_sub_one_of_lt he)).trans <| Nat.le_of_lt_succ
      (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (Nat.succ_ne_zero n)))

namespace Ramified
open Polynomial

def poly (p : ℕ) [Fact p.Prime] (e : ℕ) : Polynomial ℤ_[p] := X ^ e - C (p : ℤ_[p])

variable {e : ℕ}

lemma root_pow :
    AdjoinRoot.root (poly p e) ^ e = p := by
  have h := AdjoinRoot.eval₂_root (poly p e)
  rw [poly, eval₂_sub, eval₂_X_pow, eval₂_C, map_natCast, sub_eq_zero] at h
  exact h

lemma torsionFree (ne : e ≠ 0) : IsAddTorsionFree (AdjoinRoot (poly p e)) := by
  have monic : (poly p e).Monic := monic_X_pow_sub_C _ ne
  have := Module.Free.of_basis (AdjoinRoot.powerBasis' monic).basis
  exact Module.isTorsionFree_nat_iff_isAddTorsionFree.mp (Module.IsTorsionFree.trans ℤ_[p])

lemma nonempty (ne : e ≠ 0) (he : e < p) :
    ∃ P : MainPD (AdjoinRoot (poly p e)), P.π = AdjoinRoot.root (poly p e) :=
  have := torsionFree (p := p) ne
  exists_of_dvd _ (fact_dvd (AdjoinRoot.of _) he root_pow)

def pd (ne : e ≠ 0) (he : e < p) : MainPD (AdjoinRoot (poly p e)) :=
  (nonempty ne he).choose

lemma pd_π (ne : e ≠ 0) (he : e < p) : (pd ne he).π = AdjoinRoot.root (poly p e) :=
  (nonempty ne he).choose_spec

lemma of_compatible (ne : e ≠ 0) (he : e < p) :
    (zp p).pd.IsDPMorphism (pd ne he).pd (AdjoinRoot.of (poly p e)) := by
  have := torsionFree (p := p) ne
  apply auto_compatible
  rw [ideal, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem,
    mem_iff, pd_π]
  change _ ∣ AdjoinRoot.of _ (p : ℤ_[p])
  rw [map_natCast, ← root_pow (e := e)]
  exact dvd_pow_self _ ne

def lift (h : IsNilpotent (p : R)) {x : R} (hx : x ^ e = p) :
    AdjoinRoot (poly p e) →+* R :=
  AdjoinRoot.lift (PadicInt.recNil h) x
    (by rw [poly, eval₂_sub, eval₂_X_pow, eval₂_C, map_natCast, hx, sub_self])

lemma lift_root (h : IsNilpotent (p : R)) {x : R} (hx : x ^ e = p) :
    lift h hx (AdjoinRoot.root (poly p e)) = x :=
  AdjoinRoot.lift_root _

end Ramified

variable {e : ℕ}

/-- Canonical PD for xᵉ = p, 0 < e < p. -/
def ram (ne : e ≠ 0) (he : e < p) (h : IsNilpotent (p : R)) {x : R} (hx : x ^ e = p) :
    MainPD R :=
  (Ramified.pd ne he).map (Ramified.lift h hx)

@[simp] lemma ram_π (ne : e ≠ 0) (he : e < p) (h : IsNilpotent (p : R))
    {x : R} (hx : x ^ e = p) : (ram ne he h hx).π = x := by
  rw [ram, π_map, Ramified.pd_π, Ramified.lift_root]

lemma canon_ram_compatible (ne : e ≠ 0) (he : e < p)
    (f : R →+* S) (h : IsNilpotent (p : R)) (k : IsNilpotent (p : S))
    {y : S} (hy : y ^ e = p) :
    (canon h).pd.IsDPMorphism (ram ne he k hy).pd f := by
  refine (zp p).map_compatible ?_
  rw [show f.comp (PadicInt.recNil h) =
    (Ramified.lift k hy).comp (AdjoinRoot.of _) from PadicInt.ext_recNil k ..]
  exact DividedPowers.IsDPMorphism.comp _
    ((Ramified.pd ne he).isDPMorphism _) (Ramified.of_compatible ne he)

lemma map_ram (ne : e ≠ 0) (he : e < p)
    (f : R →+* S) (h : IsNilpotent (p : R)) (k : IsNilpotent (p : S))
    {x : R} (hx : x ^ e = p) {y : S} (hy : y ^ e = p)
    (hxy : f x = y) :
    (ram ne he h hx).map f = ram ne he k hy := by
  rw [ram, ram, map_map]
  congr 1
  exact AdjoinRoot.ringHom_ext (PadicInt.ext_recNil k ..)
    (by rw [RingHom.comp_apply, Ramified.lift_root, Ramified.lift_root, hxy])

end OAI.NumberTheory.Transcendence.Deep.MainPD

namespace OAI.NumberTheory.Transcendence.Deep.Crys

open CategoryTheory AlgebraicGeometry LogFam

variable {J : Type} [SmallCategory J]

lemma HasCoord.ofOver {S : Scheme.{0}} {F : J ⥤ Over S}
    (h : ∀ j, Smooth (F.obj j).hom) : HasCoord (F ⋙ ofOver S) :=
  fun j => .units _ (h j)

lemma HasCoord.ofSFT {S : Scheme.{0}} {F : J ⥤ SFT S}
    (h : ∀ j, Smooth (F.obj j).π) : HasCoord (F ⋙ ofSFT S) :=
  fun j => .units _ (h j)

lemma safe_of_nil {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    (h : IsNilpotent (p : R)) : ∃ n : ℕ, 0 < n ∧ (n : R) = 0 := by
  obtain ⟨n, hn⟩ := h
  exact ⟨p ^ n, pow_pos (Fact.out : p.Prime).pos _, by rw [Nat.cast_pow, hn]⟩

namespace Data

open LogSch

variable {R k R' k' : Type} [CommRing R] [CommRing k] [CommRing R'] [CommRing k']
variable (a : Data R k) (b : Data R' k')

@[implicit_reducible]
def thick {p : ℕ} [Fact p.Prime] (h : IsNilpotent (p : R))
    (q : R →+* k) (hs : Function.Surjective q)
    (he : RingHom.ker q = Ideal.span {(p : R)}) : Data R k :=
  ⟨MainPD.canon h, by rw [MainPD.canon_π]; exact h, safe_of_nil h,
    q, hs, he.trans (MainPD.canon_ideal h).symm⟩

/-- Model associated with a scheme-theoretic reduction square. -/
@[implicit_reducible]
def modelOver {F : J ⥤ Over (Sp R)} {F₀ : J ⥤ Over (Sp k)}
    (f : F₀ ⋙ Over.forget _ ⟶ F ⋙ Over.forget _)
    (sq : ∀ j, IsPullback (f.app j) (F₀.obj j).hom (F.obj j).hom (Sp.map a.red)) :
    Model a.base (F ⋙ ofOver (Sp R)) where
  special := F₀ ⋙ ofOver (Sp k)
  ι := DMap.ofOver _ f fun j => (sq j).w
  bc := DMap.isBC_ofOver _ f sq
  cancel _ := units_isCancel _

variable {F : J ⥤ SchFT R} {F₀ : J ⥤ SchFT k}
    {G : J ⥤ SchFT R'} {G₀ : J ⥤ SchFT k'}
    (f : SFT.CartNat (Sp.map a.red) F₀ F) (g : SFT.CartNat (Sp.map b.red) G₀ G)

@[implicit_reducible]
def model : Model a.base (F ⋙ ofSFT (Sp R)) where
  special := F₀ ⋙ ofSFT (Sp k)
  ι := f.units
  bc := f.isBC_units
  cancel _ := units_isCancel _

lemma base_ext {u v : a.base ⟶ b.base} (h : u.scal.ring = v.scal.ring) : u = v :=
  Base.Hom.ext (PLRing.Hom.trivial_ext (fun _ => Units.isUnit _) a.base.log h)

lemma model_ext {u v : (a.model f).Map (b.model g)}
    (h : u.base.scal.ring = v.base.scal.ring)
    (he : ∀ j, (u.app j).hom = (v.app j).hom) :
    u = v :=
  Model.Map.ext (base_ext a b h) (fun j => toUnits_ext (he j))

lemma model_ext_ι {u v : (a.model f).Map (b.model g)}
    (h : u.base.scal.ring = v.base.scal.ring)
    (he : ∀ j, (u.app j).hom ≫ (g.app j).hom = (v.app j).hom ≫ (g.app j).hom) :
    u = v :=
  Model.Map.ext (base_ext a b h)
    (fun j => (cancel_mono ((b.model g).ι.app j).hom).mp (toUnits_ext (he j)))

variable (φ : R' →+* R) (dp : b.pd.pd.IsDPMorphism a.pd.pd φ)

    (ψ : k' →+* k) (e : ψ.comp b.red = a.red.comp φ)
    (t : F₀ ⋙ SFT.forget _ ⟶ G₀ ⋙ SFT.forget _)
    (w : ∀ j, t.app j ≫ (G₀.obj j).π = (F₀.obj j).π ≫ Sp.map ψ)

def spMap : (a.model f).Map (b.model g) :=
  ⟨b.map a φ dp ψ e, DMap.ofSFT (Sp.map ψ) t w⟩

@[simp] lemma spMap_base :
    (a.spMap b f g φ dp ψ e t w).base = b.map a φ dp ψ e := rfl
@[simp] lemma spMap_app (j : J) :
    (a.spMap b f g φ dp ψ e t w).app j = unitsMap (t.app j) := rfl

set_option maxHeartbeats 1200000 in
lemma spMap_eq_ofLift (s : F ⋙ SFT.forget _ ⟶ G ⋙ SFT.forget _)
    (ws : ∀ j, s.app j ≫ (G.obj j).π = (F.obj j).π ≫ Sp.map φ)
    (h : ∀ j, t.app j ≫ (g.app j).hom = (f.app j).hom ≫ s.app j) :
    a.spMap b f g φ dp ψ e t w =
      (a.model f).ofLift (b.model g) (b.map a φ dp ψ e) (DMap.ofSFT _ s ws) := by
  refine Model.Map.ext rfl fun j => (cancel_mono ((b.model g).ι.app j).hom).mp ?_
  erw [Model.ofLift_app]
  exact toUnits_ext (h j)

end Data
end OAI.NumberTheory.Transcendence.Deep.Crys
