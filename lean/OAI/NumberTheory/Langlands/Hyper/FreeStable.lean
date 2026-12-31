module

public import OAI.NumberTheory.Langlands.Hyper.Through
public import OAI.NumberTheory.Langlands.Hyper.Stage

/-!
# Stabilizing free extensions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

variable {k : Type} [Field k] [CharZero k]
  {A B : Type} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  {a : Signed k A} {b : Signed k B}

section
variable {U V : Type*} [AddCommGroup U] [AddCommGroup V] [Module k U] [Module k V]
  {g : Grade k U} {h : Grade k V}
  (r : Attach a.dga g) (s : Attach b.dga h)

omit [CharZero k] in
lemma Free.BiWord.zero (ha : a.From 0) (hg : g.From 1)
    {n i x} (w : BiWord a g n i x) (e : i < 0) : x = 0 := by
  induction w with
  | base hx => rw [ha e hx, map_zero]
  | gen hx => rw [hg (by omega) hx, map_zero]
  | @mul _ i _ _ _ _ _ _ hx hy =>
    by_cases hi : i < 0
    · rw [hx hi, zero_mul]
    · rw [hy (by omega), mul_zero]

namespace Attach
open Free

lemma high (ha : a.From 0) (hg : g.From 1) : High (signed a g) r.internal where
  nonneg := by
    intro i hi x hx
    exact r.of_internal hx (· = 0) (fun _ _ w => w.zero ha hg hi) (by simp)
  spin t := Grade.degree_zero_iff.mpr fun z x => ((r.twirl z).act.scale t x).symm
  prod := by
    intro i j x y hx hy t
    have : r.internal.scale t (x*y) = r.internal.scale t x * r.internal.scale t y :=
      map_mul (r.twirl t).act x y
    rw [this, hx, hy, zpow_add₀ t.ne_zero, smul_mul_assoc, mul_smul_comm, mul_smul]

variable (ha : a.From 0) (hb : b.From 0) (hg : g.From 1) (hh : h.From 1)
  (f : a.Hom b) (u : U →ₗ[k] V) {n : ℤ}
  (tf : a.Through b.toGrade n f.toLinearMap)
  (tu : g.Through h (n-1) u)
  (F : (signed a g).Hom (signed b h))
  (eb : ∀ x, F (base a g x) = base b h (f x))
  (eu : ∀ x, F (gen a g x) = gen b h (u x))

include ha hb hg tf tu eb eu

lemma mono_range {i x} (hi : i ≤ n) (hx : r.internal.Homog i x) (e : F x = 0) : x = 0 := by
  let hr := r.high ha hg
  obtain ⟨p,hp⟩ := tf.factor hb f ((hr.q n).comp (incl a g))
    (fun _ _ hy => hr.kill n (r.internal_base hy))
  let v := (hr.q n).toLinearMap.comp ((gen a g).comp tu.back)
  have dv : h.Degree (hr.target n).toGrade 0 v :=
    (hr.q n).degree.comp ((degree_gen a g).comp tu.back_degree)
  have vu (y) : v (u y) = hr.q n (gen a g y) := by
    induction y using g.induction with
    | add _ _ hx hy => simp only [map_add, hx, hy]
    | homog j y hy =>
      change hr.q n (gen a g (tu.back (u y))) = _
      by_cases hj : j ≤ n-1
      · rw [tu.back_left hj hy]
      · rw [tu.back_zero hj (tu.degree.pres hy), map_zero, map_zero,
          hr.kill n (r.internal_gen hy) (by omega)]
  have fac : (Free.lift p v dv).comp F = hr.q n := by
    refine Free.ext (fun y => ?_) (fun y => ?_)
    · rw [Signed.Hom.comp_apply, eb, Free.lift_base, hp]; rfl
    · rw [Signed.Hom.comp_apply, eu, Free.lift_gen, vu]
  apply (hr.inj n hx hi).mp
  rw [← fac, Signed.Hom.comp_apply, e, map_zero]

include hh

lemma stable (d : r.internal.Degree s.internal 0 F.toLinearMap) :
    r.internal.Through s.internal n F.toLinearMap where
  degree := d
  mono hi hx := r.mono_range ha hb hg f u tf tu F eb eu hi hx
  epi := by
    intro i y hi hy
    have word {j m z} (w : BiWord b h m j z) (hj : j ≤ n) :
        ∃ x, r.internal.Homog j x ∧ F x = z := by
      induction w with
      | base hz =>
        obtain ⟨_,hx,rfl⟩ := tf.epi hj hz
        exact ⟨_, r.internal_base hx, eb _⟩
      | gen hz =>
        obtain ⟨_,hx,rfl⟩ := tu.epi (by omega) hz
        exact ⟨_, r.internal_gen hx, eu _⟩
      | @mul _ k _ l _ _ w w' ih ih' =>
        by_cases hk : k < 0
        · rw [w.zero hb hh hk, zero_mul]
          exact ⟨0, Weight.zero, map_zero F⟩
        by_cases hl : l < 0
        · rw [w'.zero hb hh hl, mul_zero]
          exact ⟨0, Weight.zero, map_zero F⟩
        obtain ⟨_,hx,rfl⟩ := ih (by omega)
        obtain ⟨_,hy,rfl⟩ := ih' (by omega)
        exact ⟨_, (r.high ha hg).prod hx hy, map_mul F _ _⟩
    refine s.of_internal hy (fun z => ∃ x, r.internal.Homog i x ∧ F x = z)
      (fun _ _ w => word w hi) ?_
    rintro _ _ ⟨_,hx,rfl⟩ ⟨_,hy,rfl⟩
    exact ⟨_, hx.add hy, map_add F _ _⟩

end Attach
end

open CategoryTheory
namespace Family.Slot

variable {C : Type 1} [SmallCategory C]
  {L Q F Q' F' : Type} [AddCommGroup L] [Module k L]
  [AddCommGroup Q] [AddCommGroup F] [Module k Q] [Module k F]
  [AddCommGroup Q'] [AddCommGroup F'] [Module k Q'] [Module k F']
  (T : Trial k C L) {P : Family k Q F L} {P' : Family k Q' F' L}
  (s : P.Slot 1) (r : Attach a.dga P.gr)
  (s' : P'.Slot 1) (r' : Attach b.dga P'.gr)

lemma stage_nonneg (X) (ha : a.From 0) (hg : (P.packetGr T X).From 1) :
    ((s.stage T r).internal.gr X).From 0 := by
  rw [stage_eq]
  exact (((P.ext T r).tower.rel X).high ha hg).nonneg

local notation "S" => s.stage T r
local notation "R" => s'.stage T r'

lemma stage_stable (X) (ha : a.From 0) (hb : b.From 0)
    (hg : (P.packetGr T X).From 1) (hh : (P'.packetGr T X).From 1)
    (f : a.Hom b) (u : P.packets T X →ₗ[k] P'.packets T X)
    {n} (tf : a.Through b.toGrade n f.toLinearMap)
    (tu : (P.packetGr T X).Through (P'.packetGr T X) (n-1) u)
    (φ : ((S).V.str X).toSigned.Hom ((R).V.str X).toSigned)
    (eb : ∀ x, φ ((S).sections.app X x) = (R).sections.app X (f x))
    (eu : ∀ x, φ ((S).gen X x) = (R).gen X (u x))
    (d : ((S).internal.gr X).Degree ((R).internal.gr X) 0 φ.toLinearMap) :
    ((S).internal.gr X).Through ((R).internal.gr X) n φ.toLinearMap := by
  revert φ
  rw [stage_eq, stage_eq]
  exact ((P.ext T r).tower.rel X).stable ((P'.ext T r').tower.rel X)
    ha hb hg hh f u tf tu

end Family.Slot
end OAI.NumberTheory.Langlands.Hyper
