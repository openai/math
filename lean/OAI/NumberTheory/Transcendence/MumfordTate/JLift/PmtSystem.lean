module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PmtTrivial
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PmtCycle
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.Semistable
public import Mathlib.Algebra.Algebra.Subalgebra.Matrix

/-!
# Period systems over FF cycles

Working setup for potential monodromy, after splitting the modified bundle.
A system is an action on a split sum of line bundles: a continuous matrix
over a cycle of annuli with entries homogeneous as prescribed by the weights,
such that on each patch it's period-trivial over the positive de Rham ring.
We will show such a system becomes semistable.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.FF.Pmt

open Arith.Local Deep

variable {p : ℕ} [Fact p.Prime] {n : Type}

section

/- Convenient maps for matrix algebra. -/

def onD (g : GQp p) : BDPlus p →+* BDPlus p :=
  (BDPlus.act g).toAlgHom.toRingHom

def onB (g : GQp p) : BD p →+* BD p :=
  (BD.act g).toAlgHom.toRingHom

lemma onB_inc (g : GQp p) (x : BDPlus p) :
    onB g (BD.inc p x) = BD.inc p (onD g x) :=
  BD.act_inc g x

lemma inc_alg (x : ℚ_[p]) :
    BD.inc p (algebraMap ℚ_[p] _ x) = algebraMap ℚ_[p] _ x :=
  ((BD.inc p).restrictScalars ℚ_[p]).commutes x

variable (M : Model p) {h : ℕ}

def patch (i : ZMod h) : M.C h →ₐ[ℚ_[p]] M.A := Pi.evalAlgHom _ _ i

def onC (g : GQp p) : M.C h →ₐ[ℚ_[p]] M.C h :=
  AlgHom.pi fun i => (MulSemiringAction.toAlgHom _ _ g).comp (patch M i)

def ev (i : ZMod h) : M.C h →ₐ[ℚ_[p]] BDPlus p := M.eval.comp (patch M i)

def evB (i : ZMod h) : M.C h →ₐ[ℚ_[p]] BD p := M.toBD.comp (patch M i)

lemma inc_ev (i : ZMod h) (x : M.C h) : BD.inc p (ev M i x) = evB M i x := rfl

lemma m_inc_ev (i : ZMod h) (X : Matrix n n (M.C h)) :
    (X.map (ev M i)).map (BD.inc p) = X.map (evB M i) := rfl

lemma ev_on (i : ZMod h) (g : GQp p) (x : M.C h) :
    ev M i (onC M g x) = onD g (ev M i x) := M.eval_act g _

lemma evB_on (i : ZMod h) (g : GQp p) (x : M.C h) :
    evB M i (onC M g x) = onB g (evB M i x) := M.toBD_act g _

lemma m_ev_on (i : ZMod h) (g : GQp p) (X : Matrix n n (M.C h)) :
    (X.map (onC M g)).map (ev M i) = (X.map (ev M i)).map (onD g) :=
  Matrix.ext fun _ _ => ev_on ..

lemma m_evB_on (i : ZMod h) (g : GQp p) (X : Matrix n n (M.C h)) :
    (X.map (onC M g)).map (evB M i) = (X.map (evB M i)).map (onB g) :=
  Matrix.ext fun _ _ => evB_on ..

lemma m_ev_ext {X Y : Matrix n n (M.C h)} (e : ∀ i, X.map (ev M i) = Y.map (ev M i)) : X = Y :=
  Matrix.ext fun j k => funext fun i => M.eval_injective congr($(e i) j k)

lemma continuous_onC (X : Matrix n n (M.C h)) :
    Continuous (fun g => X.map (onC M g)) :=
  continuous_matrix fun j k => continuous_id.smul (continuous_const (y := X j k))

end

lemma _root_.OAI.NumberTheory.Transcendence.FF.Model.Homogeneous.sum
    {M : Model p} {h : ℕ} {d : ℤ} {ι : Type*} {x : ι → M.C h} {s : Finset ι}
    (hx : ∀ i ∈ s, M.Homogeneous d (x i)) :
    M.Homogeneous d (∑ i ∈ s, x i) :=
  Finset.sum_induction _ _ (fun _ _ => Model.Homogeneous.add) .zero hx

variable {M : Model p} {h : ℕ}

lemma _root_.OAI.NumberTheory.Transcendence.FF.Model.Homogeneous.eq_zero_of_neg [NeZero h]
    {d : ℤ} {x : M.C h} (hx : M.Homogeneous d x) (hd : d < 0) : x = 0 := by
  have hp : (p : M.L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h0 : x 0 = 0 := by
    by_contra hn
    let f i := M.pivot (M.lo (x i))
    have strict (i) (hi : i+1=0) : f i < f (i+1) := by
      apply lt_of_le_of_lt (M.pivot_lo_le_hi _)
      rw [hx i, ite_eq_left hi, hi, M.pivot_mul (zpow_ne_zero _ hp)
        ((map_ne_zero_iff _ M.lo_injective).mpr hn), M.pivot_p_zpow]
      exact add_lt_of_neg_left _ hd
    suffices ∑ i, f i < ∑ i, f (i+1) from
      this.ne (Equiv.sum_comp (Equiv.addRight 1) f).symm
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨-1, Finset.mem_univ _, strict _ (by simp)⟩
    by_cases hi : i+1=0
    · exact (strict i hi).le
    exact (M.pivot_lo_le_hi _).trans_eq (by rw [hx i, ite_eq_right hi, zpow_zero, one_mul])
  funext i
  rw [← ZMod.natCast_zmod_val i, Pi.zero_apply]
  induction i.val with
  | zero => rwa [Nat.cast_zero]
  | succ n ih =>
    apply M.lo_injective
    rw [Nat.cast_succ, map_zero]
    exact (mul_eq_zero.mp ((hx n).symm.trans (by rw [ih,map_zero]))).resolve_left
      (zpow_ne_zero _ hp)

/-- A morphism (matrix with homogeneous entries of appropriate degrees). -/
def Balanced (u v : n → ℤ) (X : Matrix n n (M.C h)) : Prop :=
  ∀ i j, M.Homogeneous (u i - v j) (X i j)

namespace Balanced

variable {u v w : n → ℤ} {X Y : Matrix n n (M.C h)}

lemma zero : Balanced u v (0 : Matrix n n (M.C h)) := fun _ _ => Model.Homogeneous.zero

lemma add (hx : Balanced u v X) (hy : Balanced u v Y) : Balanced u v (X+Y) :=
  fun i j => (hx i j).add (hy i j)

lemma sub (hx : Balanced u v X) (hy : Balanced u v Y) : Balanced u v (X-Y) :=
  fun i j => (hx i j).sub (hy i j)

lemma smul (hx : Balanced u v X) (r : ℚ_[p]) : Balanced u v (r • X) :=
  fun i j => (hx i j).smul r

lemma act (hx : Balanced u v X) (g : GQp p) : Balanced u v (X.map (onC M g)) :=
  fun i j => (hx i j).act g

lemma mul [Fintype n] (hx : Balanced u v X) (hy : Balanced v w Y) : Balanced u w (X * Y) := by
  intro i j
  rw [Matrix.mul_apply]
  refine Model.Homogeneous.sum fun k _ => ?_
  rw [← sub_add_sub_cancel _ (v k) (w j)]
  exact (hx i k).mul (hy k j)

lemma one [DecidableEq n] : Balanced u u (1 : Matrix n n (M.C h)) := by
  intro i j
  rw [Matrix.one_apply]
  split
  · subst j
    rw [sub_self]
    exact .one
  · exact .zero

def algebra (M : Model p) (h) [Fintype n] [DecidableEq n] (w : n → ℤ) :
    Subalgebra ℚ_[p] (Matrix n n (M.C h)) where
  carrier := {X | Balanced w w X}
  add_mem' := add
  mul_mem' := mul
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact one.smul r

lemma of_homogeneous {d} (hs : ShiftHomog u v d X) (hh : ∀ i j, M.Homogeneous d (X i j)) :
    Balanced u v X := by
  intro i j
  by_cases he : u i - v j = d
  · rw [he]; exact hh i j
  · rw [hs he]; exact .zero

lemma homogeneous_part (hx : Balanced u v X) (d i j) :
    M.Homogeneous d (shiftPart u v d X i j) := by
  rw [shiftPart_apply]
  split
  · subst d; exact hx i j
  · exact .zero

lemma part (hx : Balanced u v X) (d) : Balanced u v (shiftPart u v d X) :=
  of_homogeneous shiftHomog_shiftPart (hx.homogeneous_part d)

variable [NeZero h]

lemma triangular (hx : Balanced u v X) : ShiftGE u v 0 X :=
  fun i j hij => (hx i j).eq_zero_of_neg hij

lemma semistable (hx : Balanced u v X) (r : ZMod h) (i j) :
    X.map (evB M r) i j ∈ BS p := by
  have le : BC p ≤ BS p := le_sup_left
  exact le ((hx i j).toBD_mem r)

end Balanced

variable [Fintype n] [DecidableEq n]

section
variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]

/-- Invertibility over a subalgebra. -/
def Good (S : Subalgebra k R) (X : Matrix n n R) : Prop :=
  X ∈ S.matrix ∧ ∃ Y ∈ S.matrix, X * Y = 1

namespace Good

variable {S : Subalgebra k R} {X Y : Matrix n n R}

lemma mul (hx : Good S X) (hy : Good S Y) : Good S (X * Y) := by
  obtain ⟨hx,x,hx',he⟩ := hx
  obtain ⟨hy,y,hy',hf⟩ := hy
  exact ⟨S.matrix.mul_mem hx hy, _, S.matrix.mul_mem hy' hx',
    by rw [mul_assoc, ← mul_assoc Y, hf, one_mul, he]⟩

lemma map {A : Type} [CommRing A] {F : Type*} [FunLike F A R] [RingHomClass F A R] (f : F)
    (hf : ∀ a, f a ∈ S) {P : Matrix n n A} (hp : IsUnit P) : Good S (P.map f) := by
  obtain ⟨p,rfl⟩ := hp
  exact ⟨fun _ _ => hf _, p⁻¹.val.map f, fun _ _ => hf _,
    by rw [← Matrix.map_mul, Units.mul_inv, mm_one]⟩

lemma unipotent (hx : X ∈ S.matrix) {w : n → ℤ} (ht : ShiftGE w w 0 X)
    (hg : shiftPart w w 0 X = 1) : Good S X := by
  have nil := ht.sub_part
  rw [hg, zero_add] at nil
  let x : S.matrix := ⟨X,hx⟩
  have hxnil : IsNilpotent (x - 1) := by
    obtain ⟨m,e⟩ := nil.isNilpotent
    exact ⟨m, Subtype.ext e⟩
  have ux : IsUnit x := by simpa using hxnil.isUnit_one_add
  exact ⟨hx, _, ux.unit⁻¹.val.property, congrArg Subtype.val ux.unit.mul_inv⟩

lemma scaled (hx : X ∈ S.matrix) (hy : Y ∈ S.matrix)
    {a b : R} (hb : b ∈ S) (hab : b * a = 1) (he : X * Y = a • (1 : Matrix n n R)) :
    Good S X :=
  ⟨hx, b • Y, fun i j => S.mul_mem hb (hy i j),
    by rw [Matrix.mul_smul, he, smul_smul, hab, one_smul]⟩

lemma scalar {a b : R} (ha : a ∈ S) (hb : b ∈ S) (hab : b * a = 1) :
    Good S (a • (1 : Matrix n n R)) :=
  scaled (fun i j => S.mul_mem ha (S.matrix.one_mem i j)) S.matrix.one_mem hb hab (mul_one _)

end Good
end

variable {G H : OpenSubgroup (GQp p)}

def subInc (h : H ≤ G) :
    H →* G := Subgroup.inclusion h

lemma cont_subInc (h : H ≤ G) : Continuous (subInc h) :=
  continuous_subtype_val.subtype_mk _

/-- Solvability with semistable periods. -/
def Stable (T : G → Matrix n n (BD p)) : Prop :=
  ∃ P : Matrix n n (BD p), Good (BS p) P ∧ ∀ g : G, T g * P.map (onB g.val) = P

def Potential (T : G → Matrix n n (BD p)) : Prop :=
  ∃ H : OpenSubgroup (GQp p), ∃ h : H ≤ G, Stable (fun g => T (subInc h g))

section
variable {T U : G → Matrix n n (BD p)} {X : Matrix n n (BD p)}

lemma Stable.transfer (hu : Stable U) (hx : Good (BS p) X)
    (he : ∀ g : G, T g * X.map (onB g.val) = X * U g) : Stable T := by
  obtain ⟨P,hp,hg⟩ := hu
  exact ⟨_, hx.mul hp, fun g => by rw [Matrix.map_mul, ← mul_assoc, he, mul_assoc, hg]⟩

lemma Potential.transfer (hu : Potential U) (hx : Good (BS p) X)
    (he : ∀ g : G, T g * X.map (onB g.val) = X * U g) : Potential T := by
  obtain ⟨_,h,hs⟩ := hu
  exact ⟨_, h, hs.transfer hx fun g => he _⟩

lemma Potential.of_smaller (h : H ≤ G) (ht : Potential (fun g => T (subInc h g))) :
    Potential T := by
  obtain ⟨_,h',hs⟩ := ht
  exact ⟨_, h'.trans h, hs⟩

end

/-- A cycle period system. -/
structure IsSystem (w : n → ℤ) (T : G → Matrix n n (M.C h)) : Prop where
  cont : Continuous T
  balanced : ∀ g, Balanced w w (T g)
  trivial : ∀ i, Trivial (fun g : G => onD g.val) (fun g => (T g).map (ev M i))

namespace IsSystem

variable {w : n → ℤ} {T : G → Matrix n n (M.C h)}

lemma smaller (ht : IsSystem w T) (h : H ≤ G) : IsSystem w (fun g => T (subInc h g)) where
  cont := ht.cont.comp (cont_subInc h)
  balanced g := ht.balanced _
  trivial i := by
    obtain ⟨P,u,p⟩ := ht.trivial i
    exact ⟨P,u,fun g => p (subInc h g)⟩

lemma one (ht : IsSystem w T) : T 1 = 1 := by
  apply m_ev_ext M
  intro i
  obtain ⟨P,u,p⟩ := ht.trivial i
  apply u.mul_right_cancel
  rw [mm_one, one_mul]
  have e : P.map (onD (1 : G).val) = P := Matrix.ext fun _ _ => BDPlus.act_one _
  exact (congrArg ((T 1).map (ev M i) * ·) e.symm).trans (p 1)

lemma cocycle (ht : IsSystem w T) (g k) :
    T (g*k) = T g * (T k).map (onC M g.val) := by
  apply m_ev_ext M
  intro i
  obtain ⟨P,u,p⟩ := ht.trivial i
  dsimp only at p
  have e : P.map (onD (g*k).val) = (P.map (onD k.val)).map (onD g.val) :=
    Matrix.ext fun _ _ => BDPlus.act_mul _ _ _
  apply (mm_unit (onD (g*k).val) u).mul_right_cancel
  rw [p, Matrix.map_mul, mul_assoc, m_ev_on, e, ← Matrix.map_mul, p, p]

variable [NeZero h]

lemma triangular (ht : IsSystem w T) (g) : ShiftGE w w 0 (T g) := (ht.balanced g).triangular

lemma tri (ht : IsSystem w T) (i : ZMod h) :
    TriTrivial w (fun g : G => onD g.val) (fun g => (T g).map (ev M i)) :=
  (ht.trivial i).tri (fun g => (ht.triangular g).map _) (BDPlus.θ p).toRingHom
    (fun x => (BDPlus.isUnit x).mpr)

end IsSystem

/-- Intermediate claim in the monodromy argument. -/
def SystemsPotential : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {M : Model p} {h : ℕ} [NeZero h]
    {n : Type} [Fintype n] [DecidableEq n] {w : n → ℤ}
    {G : OpenSubgroup (GQp p)} {T : G → Matrix n n (M.C h)},
    IsSystem w T → Potential (fun g => (T g).map (evB M 0))

end OAI.NumberTheory.Transcendence.FF.Pmt
