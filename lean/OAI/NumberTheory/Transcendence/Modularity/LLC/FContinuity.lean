module

import Mathlib.RingTheory.Flat.TorsionFree

public import OAI.NumberTheory.Transcendence.Modularity.LLC.DTube
public import OAI.NumberTheory.Transcendence.Modularity.LLC.BJet
public import OAI.NumberTheory.Transcendence.Deep.Et.Cohom
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
public import OAI.NumberTheory.Transcendence.Deep.Et.Continuity
import OAI.NumberTheory.Transcendence.Deep.Et.LocRegular
import OAI.NumberTheory.Transcendence.Deep.Et.Integral
import OAI.NumberTheory.Transcendence.Deep.Jet.EtFinite


namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Tube

open CategoryTheory Limits AlgebraicGeometry
open IsLocalRing
open Arith Arith.Local

section

open OverPoint

variable {X Y : Scheme.{0}} {x : X.GeomPt} {y : Y.GeomPt}

private lemma sp_inj {A B : Type} [CommRing A] [CommRing B] :
    Function.Injective (Sp.map : (A →+* B) → _) :=
  Function.LeftInverse.injective Sp.pre_map

private lemma strict_jet_test {N : ℕ} (pos : 0 < N)
    (σ : y.loc ⟶ y.loc)
    (center : y.locPt.push σ = y.locPt)
    (eq : Sp.map (Jt.proj y.O N) ≫ σ ≫ y.locMap = Sp.map (Jt.proj y.O N) ≫ y.locMap) :
    ∀ a, Sp.pre σ a - a ∈ maximalIdeal y.O ^ N := by
  let B := Jt.Quotient y.O N
  let p := Jt.proj y.O N
  have : IsLocalRing B := Jt.localRing _ pos
  have : StrictHenselian B := Hensel.strict_of_integral y.O
  let v : B →+* y.Ω := Ideal.Quotient.lift _ y.val fun a ha => by
    have m := map_maximalIdeal_le y.val
      (Ideal.mem_map_of_mem _ ((Ideal.pow_le_self pos.ne') ha))
    rwa [isField_iff_maximalIdeal_eq.mp (Field.toIsField _)] at m
  have comp : Sp.map v ≫ Sp.map p = y.locPt.hom := (Sp.map_comp v p).symm
  have : IsLocalHom v := by
    constructor
    intro b hb
    obtain ⟨a,rfl⟩ := (Ideal.Quotient.mk_surjective b)
    exact ((isUnit_map_iff y.val a).mp hb).map p
  have hpt : IsStrictCenter (Sp.map v default) := by
    rw [spMap_field_closed]
    exact isStrictCenter_closedPoint _
  have eq' : p.comp (Sp.pre σ) = p := by
    apply sp_inj
    rw [Sp.map_comp, Sp.map_pre]
    apply StrictUniqueLift.ext y.locMap _ hpt
    · rw [Category.assoc]; exact eq
    · rw [← Category.assoc, comp]
      simpa using (push_eq_iff ..).mp (center.trans y.locPt.push_id.symm)
  exact fun a => Ideal.Quotient.eq.mp (RingHom.congr_fun eq' a)

private lemma strict_jet {f g : X ⟶ Y} {N : ℕ} (pos : 0 < N)
    (eq : JetEq f g x.center N)
    (e : x.push f = y) (e' : x.push g = y)
    [IsIso (x.mapLocTo f y e)] :
    ∀ a, Sp.pre (inv (x.mapLocTo f y e) ≫ x.mapLocTo g y e') a - a ∈
      maximalIdeal y.O ^ N := by
  let i := inv (x.mapLocTo f y e)
  have pt : y.locPt.push i = x.locPt := by
    rw [← x.push_mapLocTo f y e, ← push_comp, IsIso.hom_inv_id, push_id]
  apply strict_jet_test pos
  · rw [push_comp, pt, push_mapLocTo]
  · let z : X.pt y.O := ⟨i ≫ x.locMap⟩
    have cz : z.support = x.center := by
      have ptx : y.locPt.push z.hom = x := by
        change y.locPt.push (i ≫ _) = _
        rw [push_comp, pt, push_locPt]
      rw [← ptx, center_push, center_locPt]
      rfl
    have h := congrArg Scheme.pt.hom (eq.symm.point le_rfl z cz)
    change (Sp.map (Jt.proj y.O N) ≫ i ≫ x.locMap) ≫ g =
      (Sp.map (Jt.proj y.O N) ≫ i ≫ x.locMap) ≫ f at h
    simp only [Category.assoc] at h
    rw [Category.assoc, mapLocTo_locMap, h, ← x.mapLocTo_locMap f y e,
      IsIso.inv_hom_id_assoc]

end

public theorem jet_stable [EtCoherence] [SiteTower.Continuity.{1,1,0,0,0}] [EtLocalBC.{0}]
    {q : Nat.Primes} {m : Lvl} {r : ℕ}
    (y : (X m).pt (kBar q))
    (reg : IsRegularLocalRing ((whole q m).Os (wholePt y)))
    (hr : ¬ q.val ∣ r)
    (a : Et.cohom (ZMod r) (tube y) 1) :
    ∃ N : ℕ, 0 < N ∧
      ∀ {n : Lvl} {x} (f g : X n ⟶ X m) (hf : f.pt x = y) (hg : g.pt x = y),
        (Fiber.xmap _ f).EtaleAt (wholePt x) →
        (Fiber.xmap _ g).EtaleAt (wholePt x) →
        JetEq (Fiber.xmap _ f) (Fiber.xmap _ g) (wholePt x) N →
        ∀ σ, (Et.pull _ (Tube.map f σ hf)).H 1 a = (Et.pull _ (Tube.map g σ hg)).H 1 a := by
  let A := (wholeGeom y).O
  let : Algebra (UR q) A := (Sp.pre (locBase y)).toAlgebra
  have base : Sp.map (algebraMap (UR q) A) = locBase y := Sp.map_pre _
  have : Flat (Sp.map (algebraMap (UR q) A)) := by
    rw [base]; unfold locBase; infer_instance
  have : Module.Flat (UR q) A := RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp this)
  have : IsRegularLocalRing ((whole q m).Os (wholeGeom y).center) := by
    rwa [wholeGeom_center]
  have : IsRegularLocalRing A := (wholeGeom y).regular_O
  have : IsDomain A := IsRegularLocalRing.isDomain A
  have : Module.IsTorsionFree (UR q) A := Module.Flat.isTorsionFree
  have hinj := (Module.isTorsionFree_iff_algebraMap_injective (R := UR q) (A := A)).mp this
  have nz : algebraMap (UR q) A q.val ≠ 0 := by
    apply (map_ne_zero_iff _ hinj).mpr
    exact Nat.cast_ne_zero.mpr q.property.ne_zero
  have unit : IsUnit (r : UR q) := by
    rw [← isUnit_map_iff (algebraMap (UR q) (kBar q)), map_natCast,
        isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff _ q.val]
    exact hr
  have unitA : IsUnit (r : A) := by simpa using unit.map (algebraMap (UR q) A)
  have dim : ringKrullDim A = 2 := by
    unfold A
    rw [OverPoint.ringKrullDim_O, wholeGeom_center, dim_wholePt]
  obtain ⟨N,hN⟩ := Deep.Jet.stable dim.le (UrFrac q) _ nz unitA
    (p := fst y) (s := snd y) (by rw [base]; exact isPullback y) a
  refine ⟨N+1,Nat.succ_pos _,?_⟩
  intro n x f g hf hg et et' jet σ
  have := isIso_locMap f hf et
  have := isIso_locMap g hg et'
  let w := inv (locMap f hf) ≫ locMap g hg
  have comm : (Sp.pre w).comp (algebraMap (UR q) A) = algebraMap (UR q) A := by
    apply sp_inj
    rw [Sp.map_comp, Sp.map_pre, base]
    apply (cancel_epi (locMap f hf)).mp
    rw [← Category.assoc]
    unfold w
    rw [IsIso.hom_inv_id_assoc,locMap_locBase,locMap_locBase]
  let φ : A →ₐ[UR q] A := { Sp.pre w with commutes' := RingHom.congr_fun comm }
  have hinv : (Sp.pre (inv w)).comp (Sp.pre w) = RingHom.id _ := by
    apply sp_inj
    rw [Sp.map_comp, Sp.map_pre, Sp.map_pre, Sp.map_id, IsIso.inv_hom_id]
  symm
  apply hN φ (Function.LeftInverse.injective (RingHom.congr_fun hinv))
  · intro u
    rw [← wholeGeom_center x] at jet
    exact Ideal.pow_le_pow_right (Nat.le_succ _) (strict_jet (Nat.succ_pos _) jet
      (wholeGeom_push f hf) (wholeGeom_push g hg) u)
  · rw [show Sp.map φ.toRingHom = w from Sp.map_pre _,
        ← Category.assoc,map_fst,map_fst,Category.assoc]
    unfold w
    rw [IsIso.hom_inv_id_assoc]
  · rw [map_snd,map_snd]

end OAI.NumberTheory.Transcendence.Modularity.LLC.Tube
