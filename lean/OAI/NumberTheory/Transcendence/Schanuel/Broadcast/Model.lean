module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Metric
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Interpolation
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Alphabet
import OAI.NumberTheory.Transcendence.Schanuel.CAT.Disk

/-!
# Transport to dyadic alphabets

Auxiliary construction used twice. Suppose we know how to model alphabets
and gates on them (all bijections allowed) in some ambient circuit world,
with explicit monoidal structure maps. Pull continuous wires back to get
wires on `Type` supported on alphabets. Distances are uniformly rescaled.

`Model` records the finite list of gate identities needed from the modeling.
-/

@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.DyadicLimit

open Circuit CAT

def shuttle {R : Type*} [GateSystem R] (A B : R) : (A ◇ B) ◇ B ⇝ (A ◇ B) ◇ B :=
  assocG ⨟ idG ⨷ swapG ⨟ invG assocG

structure Model (R : Type*) [GateSystem R] where
  c : ℝ
  pos : 0 < c
  obj : (X : Type) → [Alphabet X] → R
  map {X Y : Type} [Alphabet X] [Alphabet Y] (e : X ≃ Y) : obj X ⇝ obj Y
  zip (X Y : Type) [Alphabet X] [Alphabet Y] : obj X ◇ obj Y ⇝ obj (X × Y)
  nil : unitR ⇝ obj Unit
  map_id (X : Type) [Alphabet X] : map (Equiv.refl X) = idG
  map_symm {X Y : Type} [Alphabet X] [Alphabet Y] (e : X ≃ Y) :
    map e.symm = invG (map e)
  map_trans {X Y Z : Type} [Alphabet X] [Alphabet Y] [Alphabet Z] (e : X ≃ Y) (f : Y ≃ Z) :
    map (e.trans f) = map e ⨟ map f
  map_par {X Y Z W : Type} [Alphabet X] [Alphabet Y] [Alphabet Z] [Alphabet W]
    (e : X ≃ Z) (f : Y ≃ W) :
    zip X Y ⨟ map (e.prodCongr f) = map e ⨷ map f ⨟ zip Z W
  map_swap (X Y : Type) [Alphabet X] [Alphabet Y] :
    zip X Y ⨟ map (Equiv.prodComm X Y) = swapG ⨟ zip Y X
  map_assoc (X Y Z : Type) [Alphabet X] [Alphabet Y] [Alphabet Z] :
    zip X Y ⨷ idG ⨟ zip (X × Y) Z ⨟ map (Equiv.prodAssoc X Y Z) =
      assocG ⨟ idG ⨷ zip Y Z ⨟ zip X (Y × Z)
  map_left (X : Type) [Alphabet X] :
    nil ⨷ idG ⨟ zip Unit X ⨟ map (Equiv.punitProd X) = leftG
  map_right (X : Type) [Alphabet X] :
    idG ⨷ nil ⨟ zip X Unit ⨟ map (Equiv.prodPUnit X) = rightG
  map_shuttle (X Y : Type) [Alphabet X] [Alphabet Y] :
    zip X Y ⨷ idG ⨟ zip (X × Y) Y ⨟ map (shuttle X Y) =
      shuttle (obj X) (obj Y) ⨟ zip X Y ⨷ idG ⨟ zip (X × Y) Y

namespace Model

variable {R : Type*} [GateSystem R]

structure St (M : Model R) (E : R → Type*) (X : Type) where
  [ok : Alphabet X]
  val : E (M.obj X)

variable {M : Model R} {E : R → Type*} {X Y : Type}

theorem St.ext {a b : M.St E X} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

def valEquiv (M : Model R) (E : R → Type*) (X : Type) [Alphabet X] :
    M.St E X ≃ E (M.obj X) where
  toFun a := a.val
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl

section
local instance [Wires E] : Wiring (M.St E) where
  run {_ Y} e a :=
    letI := a.ok
    letI : Alphabet Y := Alphabet.of_equiv e
    ⟨run (M.map e) a.val⟩
  pack a b :=
    letI := a.ok
    letI := b.ok
    ⟨run (M.zip ..) (a.val ⊠ b.val)⟩
  vac := ⟨run M.nil vac⟩

variable [Wires E]

theorem val_run [Alphabet X] [Alphabet Y] (e : X ≃ Y) (a : M.St E X) :
    (run e a).val = run (M.map e) a.val := rfl

theorem val_pack [Alphabet X] [Alphabet Y] (a : M.St E X) (b : M.St E Y) :
    (a ⊠ b).val = run (M.zip X Y) (a.val ⊠ b.val) := rfl

instance : Wires (M.St E) where
  run_id {X} a := by
    let := a.ok
    apply St.ext
    rw [val_run, show (idG : X ⇝ X) = Equiv.refl X from rfl, map_id, run_id]
  run_inv {X Y} e a := by
    let := a.ok
    let : Alphabet Y := Alphabet.of_equiv e
    apply St.ext
    rw [val_run, val_run, show invG e = e.symm from rfl, map_symm, run_inv]
  run_inv' {X Y} e b := by
    let := b.ok
    let : Alphabet X := Alphabet.of_equiv e.symm
    apply St.ext
    rw [val_run, val_run, show invG e = e.symm from rfl, map_symm, run_inv']
  run_seq {X Y Z} e f a := by
    let := a.ok
    let : Alphabet Y := Alphabet.of_equiv e
    let : Alphabet Z := Alphabet.of_equiv f
    apply St.ext
    rw [val_run, val_run, val_run, show e ⨟ f = e.trans f from rfl, map_trans, run_seq]
  run_par {X Y Z W} e f a b := by
    let := a.ok
    let := b.ok
    let : Alphabet Z := Alphabet.of_equiv e
    let : Alphabet W := Alphabet.of_equiv f
    apply St.ext
    rw [val_run, val_pack, val_pack, val_run, val_run, ← run_seq,
      show e ⨷ f = e.prodCongr f from rfl, map_par, run_seq, run_par]
  run_swap {X Y} a b := by
    let := a.ok
    let := b.ok
    apply St.ext
    rw [val_run, val_pack, val_pack, ← run_seq]
    rw [show (swapG : X ◇ Y ⇝ _) = Equiv.prodComm X Y from rfl, map_swap, run_seq, run_swap]
  run_assoc {X Y Z} a b c := by
    let := a.ok
    let := b.ok
    let := c.ok
    apply St.ext
    have := congrArg (fun g => run g ((a.val ⊠ b.val) ⊠ c.val)) (M.map_assoc X Y Z)
    simp only [run_seq, run_par, run_id, run_assoc] at this
    exact this
  run_left {X} a := by
    let := a.ok
    apply St.ext
    have := congrArg (fun g => run g (vac ⊠ a.val)) (M.map_left X)
    simp only [run_seq, run_par, run_id, run_left] at this
    exact this
  run_right {X} a := by
    let := a.ok
    apply St.ext
    have := congrArg (fun g => run g (a.val ⊠ vac)) (M.map_right X)
    simp only [run_seq, run_par, run_id, run_right] at this
    exact this

end

variable [∀ A, MetricSpace (E A)]

instance : MetricSpace (M.St E X) where
  dist x y := M.c * dist x.val y.val
  dist_self _ := by rw [dist_self, mul_zero]
  dist_comm _ _ := by rw [dist_comm]
  dist_triangle x y z := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle x.val y.val z.val) M.pos.le
  eq_of_dist_eq_zero h := St.ext (dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left M.pos.ne'))

theorem dist_st (a b : M.St E X) : dist a b = M.c * dist a.val b.val := rfl

def uEquiv (M : Model R) (E : R → Type*) [∀ A, MetricSpace (E A)] (X : Type) [Alphabet X] :
    M.St E X ≃ᵤ E (M.obj X) where
  toEquiv := M.valEquiv E X
  uniformContinuous_toFun := by
    refine LipschitzWith.uniformContinuous (K := ⟨M.c⁻¹, inv_nonneg.mpr M.pos.le⟩)
      (LipschitzWith.of_dist_le_mul fun a b => ?_)
    change dist a.val b.val ≤ M.c⁻¹ * (M.c * dist a.val b.val)
    rw [inv_mul_cancel_left₀ M.pos.ne']
  uniformContinuous_invFun :=
    LipschitzWith.uniformContinuous (K := ⟨M.c, M.pos.le⟩)
      (LipschitzWith.of_dist_le_mul fun _ _ => le_rfl)

instance [∀ A, CompleteSpace (E A)] : CompleteSpace (M.St E X) := by
  cases isEmpty_or_nonempty (M.St E X)
  · infer_instance
  · let := (Classical.ofNonempty (α := M.St E X)).ok
    exact (M.uEquiv E X).completeSpace_iff.mpr inferInstance

instance [∀ A, Space (E A)] : Space (M.St E X) where
  segment a b t := by
    let := a.ok
    refine ⟨⟨chord a.val b.val t⟩, fun z => ?_⟩
    simp only [dist_st]
    linear_combination M.c ^ 2 * cn a.val b.val t z.val

instance [Wires E] [IsometricGates E] : IsometricGates (M.St E) where
  dist_run {_ Y} e a b := by
    let := a.ok
    let : Alphabet Y := Alphabet.of_equiv e
    rw [dist_st, dist_st, val_run, val_run, dist_run]
  dist_pack_right a b c := by
    let := a.ok
    let := c.ok
    rw [dist_st, dist_st, val_pack, val_pack, dist_run, dist_pack_right]

instance [Wires E] [IsometricGates E] [Nice E] : Nice (M.St E) where
  sq_pack a b c d := by
    let := a.ok
    let := c.ok
    rw [dist_st, dist_st, dist_st, val_pack, val_pack, dist_run, mul_pow, sq_pack]
    ring

instance [Wires E] [IsometricGates E] [Coherent R] [Saturated E] : Saturated (M.St E) where
  split {X Y} x y := by
    let := x.ok
    let := y.ok
    let : Alphabet X := Alphabet.of_dvd (Y := X × Y) (by rw [Nat.card_prod]; exact dvd_mul_right ..)
    let u := run (invG (M.zip X Y)) x.val
    have hx : x.val = run (M.zip X Y) u := (run_inv' _ _).symm
    obtain ⟨z, hz⟩ := Saturated.split u y.val
    refine ⟨⟨z⟩, ?_⟩
    change _ ≤ dist _ (run (shuttle X Y) _)
    let C := M.zip X Y ⨷ idG ⨟ M.zip (X × Y) Y
    have hC : (x ⊠ y).val = run C (u ⊠ y.val) := by
      unfold C
      rw [val_pack, run_seq, run_par, run_id, ← hx]
    have hg : C ⨟ M.map (shuttle X Y) = shuttle _ _ ⨟ C := by
      -- associativity at action level is enough; here we use coherent gates
      unfold C
      rw [Circuit.seq_assoc, map_shuttle]
    rw [dist_st, dist_st, val_pack, hx, dist_run, val_run, hC, ← run_seq, hg,
      run_seq _ C, dist_run]
    exact mul_le_mul_of_nonneg_left hz M.pos.le

def toLoop [Alphabet X] (u : C(Circle, M.St E X)) : C(Circle, E (M.obj X)) :=
  ⟨fun z => (u z).val, (M.uEquiv E X).continuous.comp u.continuous⟩

variable [∀ A, WSpace (E A)]
open MeasureTheory

def center (u : C(Circle, M.St E X)) : M.St E X :=
  letI := (u 1).ok
  ⟨wCenter (toLoop u)⟩

instance : WSpace (M.St E X) where
  wCenter := center
  wCenter_const x := by
    let := x.ok
    exact St.ext (wCenter_const x.val)
  dist_wCenter_le u v := by
    let := (u 1).ok
    simp only [dist_st, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (dist_wCenter_le (toLoop u) (toLoop v)) M.pos.le

theorem val_wCenter [Alphabet X] (u : C(Circle, M.St E X)) :
    (wCenter u).val = wCenter (toLoop u) := rfl

theorem wMap_val [Alphabet X] : WMap (M.valEquiv E X) where
  continuous := (M.uEquiv E X).continuous
  map u v h := by
    have hv : toLoop u = v := ContinuousMap.ext h
    rw [← hv]
    rfl

instance [∀ A, DiskSpace (E A)] : DiskSpace (M.St E X) where
  extend u := by
    let := (u 1).ok
    let : DiskSpace (M.St E X) := wMap_val.disk (M.valEquiv E X).injective
    exact DiskSpace.extend u

instance [Wires E] [IsometricGates E] [PreservesInterpolation E] : PreservesInterpolation (M.St E) where
  wMap_run {_ Y} e := by
    refine ⟨continuous_run _, fun u v h => ?_⟩
    let := (u 1).ok
    let : Alphabet Y := Alphabet.of_equiv e
    apply St.ext
    rw [val_run, val_wCenter, val_wCenter]
    exact (PreservesInterpolation.wMap_run (M.map e)).map _ _ (fun z => by
      change _ = (v z).val
      rw [← h, val_run]
      rfl)
  wMap_pack {X Y} := by
    refine ⟨continuous_pack, fun u v w h => ?_⟩
    let := (u 1).ok
    let := (v 1).ok
    let q : C(Circle, E (M.obj X ◇ M.obj Y)) := ⟨_, continuous_pack.comp
      ((toLoop u).continuous.prodMk (toLoop v).continuous)⟩
    apply St.ext
    rw [val_pack, val_wCenter, val_wCenter, val_wCenter, PreservesInterpolation.wMap_pack.map _ _ q (fun _ => rfl)]
    exact (PreservesInterpolation.wMap_run (M.zip X Y)).map _ _ (fun z => by
      change _ = (w z).val
      rw [← h, val_pack]
      rfl)

end Model
end OAI.NumberTheory.Transcendence.Schanuel.DyadicLimit
