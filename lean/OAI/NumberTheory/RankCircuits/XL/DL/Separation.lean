module
public import OAI.NumberTheory.RankCircuits.XL.DL.LabelTest
public import OAI.NumberTheory.RankCircuits.XL.DL.Echo
public import Mathlib.RepresentationTheory.Maschke

/-!
# DL on arbitrary representations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset


variable {q : Primes} {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

open Representation
open scoped MonoidAlgebra


/-- Test any nonvanishing comparison after projection onto an irreducible. -/
private theorem separate_irreducible {H : Type} [Group H] [_root_.Finite H] [CharZero K]
    (r : Representation K H V) {x y : V} (h : x ≠ y) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module K W)
      (s : Representation K H W) (_ : IsIrreducible s)
      (i : IntertwiningMap s r) (p : IntertwiningMap r s),
      Function.Injective i ∧ p x ≠ p y := by
  let z := r.asModuleEquiv.symm (x - y)
  have hz : z ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  rcases IsSemisimpleModule.eq_bot_or_exists_simple_le (K[H] ∙ z) with bot | ⟨S,le,simple⟩
  · exact (hz (Submodule.span_singleton_eq_bot.mp bot)).elim
  obtain ⟨p,hp⟩ := IsSemisimpleModule.extension_property S.subtype S.subtype_injective
    LinearMap.id
  have catches : p z ≠ 0 := by
    intro k
    have : Nontrivial S := IsSimpleModule.nontrivial K[H] S
    obtain ⟨w,ne⟩ := exists_ne (0 : S)
    have mem : (w.val) ∈ LinearMap.ker p :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr k (le w.prop)
    exact ne ((DFunLike.congr_fun hp w).symm.trans mem)
  let s := Representation.ofModule (k := K) (G := H) S
  let e : s.asModule ≃ₗ[K[H]] S :=
    { (AddEquiv.refl _) with map_smul' := Representation.smul_ofModule_asModule S }
  refine ⟨_,_,_,s,(isSimpleModule_iff_irreducible_ofModule S).mp simple,
    (IntertwiningMap.equivLinearMapAsModule s r).symm (S.subtype ∘ₗ e.toLinearMap),
    (IntertwiningMap.equivLinearMapAsModule r s).symm (e.symm.toLinearMap ∘ₗ p),?_,?_⟩
  · exact S.subtype_injective
  · change p (r.asModuleEquiv.symm x) ≠ p (r.asModuleEquiv.symm y)
    rw [← sub_ne_zero,← map_sub,← map_sub]; exact catches

private theorem finite_irreducible {H : Type} [Group H] [_root_.Finite H]
    (r : Representation K H V) [IsIrreducible r] : FiniteDimensional K V := by
  have : Module.Finite K r.asModule := Module.Finite.trans K[H] _
  exact Module.Finite.equiv r.asModuleEquiv

variable {r : Representation K (G q) V}
variable {W : Type} [AddCommGroup W] [Module K W] {s : Representation K (G q) W}

theorem Flat.project {x} (h : Flat r x) (p : IntertwiningMap r s) :
    Flat s (p x) := fun g e => by rw [← p.isIntertwining,h g e]

private theorem split_flat (r : Representation K (G q) V) [IsIrreducible r] :
    (∀ x, Flat r x) ∨ (∀ x, Flat r x → x = 0) := by
  let U : Subrepresentation r :=
    { toSubmodule :=
        { carrier := {x | Flat r x}
          zero_mem' _ _ := map_zero _
          add_mem' a b g e := by rw [map_add,a g e,b g e]
          smul_mem' t _ a g e := by rw [map_smul,a g e] }
      apply_mem_toSubmodule := fun g _ a => Flat.act a g }
  rcases eq_bot_or_eq_top U with b|t
  · right; intro x h
    change x ∈ U at h
    rw [b] at h
    exact h
  · left; intro x
    change x ∈ U
    rw [t]
    trivial

theorem Plain.through (h : Plain r) (i : IntertwiningMap s r) (inj : Function.Injective i) :
    Plain s := by
  intro t
  ext
  apply inj
  rw [i.isIntertwining,h]; rfl


/-- If no flat projection sees an inequality, some noble projection sees it. -/
theorem catches [CharZero K] (h : Plain r) {x y} (ne : x ≠ y)
    (flat : ∀ p : IntertwiningMap r r, (∀ z, Flat r (p z)) → p x = p y) :
    ∃ (N : Noble K q) (i : IntertwiningMap N.r r) (p : IntertwiningMap r N.r),
      Function.Injective i ∧ p x ≠ p y := by
  obtain ⟨W,_,_,s,_,i,p,inj,ne'⟩ := separate_irreducible r ne
  rcases split_flat s with sl | detects
  · exact (ne' (inj (flat (i.comp p) (fun z => (sl (p z)).project i)))).elim
  · exact ⟨{ V := W, r := s, finite := finite_irreducible s,
             plain := h.through i inj, detects := detects, nontrivial := ⟨_,_,ne'⟩ },
            i,p,inj,ne'⟩


theorem whistle_project (p : IntertwiningMap r s) (x) :
    p (whistle r x) = whistle s (p x) := by
  simp [whistle_apply,map_bite,p.isIntertwining]

theorem upSum_project (p : IntertwiningMap r s) (x) :
    p (upSum r x) = upSum s (p x) := by
  simp [upSum,LinearMap.sum_apply,p.isIntertwining]

theorem ringSum_project (p : IntertwiningMap r s) (g d θ x) :
    p (ringSum (r g) d θ x) = ringSum (s g) d θ (p x) := by
  simp [ringSum,LinearMap.sum_apply,← map_pow,p.isIntertwining]

def Upper (r : Representation K (G q) V) (x : V) : Prop :=
  ∀ a, r (upper a) x = x

theorem Upper.project {x} (h : Upper r x) (p : IntertwiningMap r s) :
    Upper s (p x) := fun a => by rw [← p.isIntertwining,h]

namespace Strings

variable {S : Strings q}

theorem Test.through {θ} (h : S.Test r θ)
    (i : IntertwiningMap s r) (inj : Function.Injective i) :
    S.Test s θ := by
  intro x e
  apply inj
  rw [hide,ringSum_project,map_zero]
  apply h
  intro g
  rw [scan,End.mul_apply,← i.isIntertwining,← ringSum_project,← upSum_project]
  exact (congrArg i (e g)).trans (map_zero _)


variable [CharZero K] [IsAlgClosed K]

/-- Compatibility with a specified spectral point. -/
structure Accord (S : Strings q) (r : Representation K (G q) V) (t : K) : Prop where
  plain : Plain r
  point (N : Noble K q) (i : IntertwiningMap N.r r) :
    Function.Injective i → N.point S = t
  flat (x : V) : Flat r x → r S.D x + r S.D⁻¹ x = t • x

theorem Test.accord {θ} (h : S.Test r θ)
    (root : θ ^ (q.val ^ 2 - 1) = 1)
    (plain : Plain r)
    (flat : ∀ x, Flat r x → r S.D x + r S.D⁻¹ x = (θ + θ⁻¹) • x) :
    S.Accord r (θ + θ⁻¹) := by
  rw [period] at root
  exact ⟨plain,fun N i e => N.test_point S (h.through i e) root,flat⟩

theorem noble_upper (N : Noble K q) (S : Strings q) {x} (u : Upper N.r x) :
    N.r S.D x + N.r S.D⁻¹ x = N.point S • x := by
  have a : upSum N.r x = (q.val : K) • x := by
    rw [upSum,LinearMap.sum_apply]
    simp_rw [u _]
    rw [sum_const,card_univ,card_k,Nat.cast_smul_eq_nsmul]
  have t := DFunLike.congr_fun (N.point_operator S) x
  rw [End.mul_apply,LinearMap.smul_apply,a,map_smul,smul_comm (N.point S)] at t
  exact smul_right_injective _ (NeZero.ne _) t


theorem Accord.upper_rule {t} (h : S.Accord r t) {x} (u : Upper r x) :
    r S.D x + r S.D⁻¹ x = t • x := by
  by_contra ne
  have f (p : IntertwiningMap r r) (l : ∀ z, Flat r (p z)) :
      p (r S.D x + r S.D⁻¹ x) = p (t • x) := by
    rw [map_add,p.isIntertwining,p.isIntertwining,map_smul,h.flat _ (l x)]
  obtain ⟨N,i,p,inj,ne'⟩ := catches h.plain ne f
  apply ne'
  rw [map_add,p.isIntertwining,p.isIntertwining,map_smul,
    noble_upper N S (u.project p),h.point N i inj]

def paint (S : Strings q) (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    {R : Type*} [CommRing R] (t : R) (g : G q) : R :=
  Polynomial.aeval t (S.dyes K g)


omit [CharZero K] [IsAlgClosed K] in
theorem whistle_flat {x} (h : Flat r x) : whistle r x = 0 := by
  simp [whistle_apply,bite,h (u q) (by simp [u])]

theorem Accord.sandwich {t} (h : S.Accord r t) (g x) :
    whistle r (r g (whistle r x)) = S.paint K t g • whistle r x := by
  by_contra ne
  have f (p : IntertwiningMap r r) (l : ∀ z, Flat r (p z)) :
      p (whistle r (r g (whistle r x))) = p (S.paint K t g • whistle r x) := by
    rw [whistle_project,p.isIntertwining,map_smul,whistle_project,whistle_flat (l x),
      smul_zero,map_zero,map_zero]
  obtain ⟨N,i,p,inj,ne'⟩ := catches h.plain ne f
  apply ne'
  rw [whistle_project,p.isIntertwining,map_smul,whistle_project,paint,
      ← h.point N i inj,← N.glyph_eq]
  exact DFunLike.congr_fun (N.sandwich S g) (p x)

/-- The spectral point is realized by some noble. -/
def Realized (S : Strings q) (t : K) : Prop := ∃ N : Noble K q, N.point S = t

omit [IsAlgClosed K] in
theorem Accord.realized {t} (h : S.Accord r t) {x} (nx : ¬Flat r x) :
    S.Realized t := by
  unfold Flat at nx
  push Not at nx
  obtain ⟨g,d,ne⟩ := nx
  obtain ⟨N,i,p,inj,_⟩ := catches h.plain ne (fun p l => by rw [p.isIntertwining,l x g d])
  exact ⟨N,h.point N i inj⟩


theorem Realized.echo {t} (h : S.Realized (t : K)) : Echo (S.paint K t) := by
  obtain ⟨N,rfl⟩ := h
  rw [← show N.glyph = S.paint K (N.point S) from funext (N.glyph_eq S)]
  exact N.echo S

theorem Realized.detect {t u} (h : S.Realized t) (k : S.Realized u)
    (e : S.paint K (t : K) = S.paint K u) : t = u := by
  obtain ⟨N,rfl⟩ := h
  obtain ⟨M,rfl⟩ := k
  exact N.glyph_detect S M ((funext (N.glyph_eq S)).trans (e.trans (funext (M.glyph_eq S)).symm))


/-- The Steinberg point exists. Use the Borel indicator function. -/
theorem realized_two (S : Strings q) : S.Realized (2 : K) := by
  let V : Subrepresentation (rightRep K (H := G q) (V := K)) :=
    { toSubmodule :=
        { carrier := {f | ∀ s g, f (scalar s * g) = f g}
          zero_mem' _ _ := rfl
          add_mem' a b s g := congrArg₂ (· + ·) (a s g) (b s g)
          smul_mem' t _ a s g := congrArg (t • ·) (a s g) }
      apply_mem_toSubmodule h f a s g := by
        change f (scalar s * g * h) = _
        rw [mul_assoc,a]; rfl }
  let r := V.toRepresentation
  have plain : Plain r := by
    intro s
    ext f g
    change f.val (g * scalar s) = _
    rw [← (scalar_commute ..).eq]
    exact f.prop s g
  let x : V.toSubmodule :=
    ⟨fun g => if g.c = 0 then 1 else 0,fun s g => by simp⟩
  have fix (g : G q) (u : g.c = 0) : r g x = x := by
    ext h
    change x.val (h * g) = _
    simp [x,u,(upper_diag u).1]
  have up : Upper r x := fun a => fix _ (by simp)
  have ne : r turn x ≠ x := by
    intro e
    have : x.val (1 * turn) = x.val 1 := congrFun (congrArg Subtype.val e) 1
    simp [x] at this
  obtain ⟨N,_,p,_,ne'⟩ := catches plain ne
    (fun p l => by rw [p.isIntertwining,l x turn det_turn])
  have nx : p x ≠ 0 := fun z => ne' (by rw [p.isIntertwining,z,map_zero])
  refine ⟨N,smul_left_injective K nx ?_⟩
  dsimp only
  rw [← noble_upper N S (up.project p),← p.isIntertwining,← p.isIntertwining,
    fix S.D (by simp [D]),fix S.D⁻¹ (by simp [D,← map_inv]),two_smul]

end Strings
end OAI.NumberTheory.RankCircuits.XL.DL
