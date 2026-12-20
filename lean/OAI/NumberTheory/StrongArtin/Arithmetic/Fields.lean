module

public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.Norm.Transitivity

/-! # Extensions as embeddings

For finite extensions of a characteristic zero base, we use embeddings rather than
towers of typeclass data. This file supplies the basic API.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Function Module
open scoped Classical

variable {k A B C D Ω : Type}
  [Field k] [Field A] [Field B] [Field C] [Field D] [Field Ω]
  [Algebra k A] [Algebra k B] [Algebra k C] [Algebra k D] [Algebra k Ω]

namespace AlgHom

variable (i : A →ₐ[k] B)

/-- Use with `letI := i.algebra`, provided no competing instance. -/
@[implicit_reducible] def algebra : Algebra A B := i.toRingHom.toAlgebra

theorem tower : letI := i.algebra; IsScalarTower k A B :=
  letI := i.algebra
  .of_algebraMap_eq fun r => (i.commutes r).symm

theorem fd [FiniteDimensional k B] : letI := i.algebra; FiniteDimensional A B :=
  letI := i.algebra
  letI := i.tower
  FiniteDimensional.right k A B

/-- Relative degree. -/
def degree : ℕ := letI := i.algebra; finrank A B

/-- Relative norm. -/
def norm : B →* A := letI := i.algebra; Algebra.norm A

/-- Relative trace. -/
def trace : B →+ A := letI := i.algebra; (Algebra.trace A B).toAddMonoidHom

/-- Galois extension. -/
def Galois : Prop := letI := i.algebra; IsGalois A B

/-- Relative automorphisms. -/
def aut : Subgroup Gal(B/k) where
  carrier := {g | ∀ x, g (i x) = i x}
  one_mem' _ := rfl
  mul_mem' {g h} hg hh x := by rw [AlgEquiv.mul_apply, hh, hg]
  inv_mem' {g} hg x := by
    apply g.injective
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, hg]

lemma mem_aut (g : Gal(B/k)) : g ∈ i.aut ↔ ∀ x, g (i x) = i x := Iff.rfl

/-- Cyclic extension. -/
def Cyclic : Prop := i.Galois ∧ IsCyclic i.aut

/-- Abelian extension. -/
def Abelian : Prop := i.Galois ∧ IsMulCommutative i.aut

section Bridge
variable (k A B)
variable [ab : Algebra A B] [IsScalarTower k A B]

lemma algebra_tower : (IsScalarTower.toAlgHom k A B).algebra = ab :=
  Algebra.algebra_ext _ _ fun _ => rfl

lemma degree_tower : (IsScalarTower.toAlgHom k A B).degree = finrank A B := by
  rw [degree, algebra_tower]

lemma norm_tower : (IsScalarTower.toAlgHom k A B).norm = Algebra.norm A := by
  rw [norm, algebra_tower]

lemma trace_tower : (IsScalarTower.toAlgHom k A B).trace =
    (Algebra.trace A B).toAddMonoidHom := by
  rw [trace, algebra_tower]

lemma galois_tower : (IsScalarTower.toAlgHom k A B).Galois ↔ IsGalois A B := by
  rw [Galois, algebra_tower]

end Bridge

lemma degree_pos [FiniteDimensional k B] : 0 < i.degree :=
  letI := i.algebra
  letI := i.fd
  Module.finrank_pos

lemma degree_mul : finrank k A * i.degree = finrank k B :=
  letI := i.algebra
  letI := i.tower
  Module.finrank_mul_finrank k A B

@[simp] lemma degree_id : (AlgHom.id k A).degree = 1 :=
  (degree_tower k A A).trans (Module.finrank_self A)

@[simp] lemma norm_zero [FiniteDimensional k B] : i.norm 0 = 0 :=
  letI := i.algebra
  letI := i.fd
  Algebra.norm_zero

lemma norm_apply_map (x : A) : i.norm (i x) = x ^ i.degree :=
  letI := i.algebra
  Algebra.norm_algebraMap (S := B) x

lemma trace_apply_map (x : A) : i.trace (i x) = i.degree • x :=
  letI := i.algebra
  Algebra.trace_algebraMap (S := B) x

lemma tower_comp (j : B →ₐ[k] C) :
    letI := i.algebra; letI := j.algebra; letI := (j.comp i).algebra
    IsScalarTower A B C :=
  letI := i.algebra
  letI := j.algebra
  letI := (j.comp i).algebra
  .of_algebraMap_eq' rfl

lemma degree_comp (j : B →ₐ[k] C) :
    (j.comp i).degree = i.degree * j.degree :=
  letI := i.algebra
  letI := j.algebra
  letI := (j.comp i).algebra
  letI := i.tower_comp j
  (Module.finrank_mul_finrank A B C).symm

lemma norm_comp (j : B →ₐ[k] C) (x : C) :
    (j.comp i).norm x = i.norm (j.norm x) :=
  letI := i.algebra
  letI := j.algebra
  letI := (j.comp i).algebra
  letI := i.tower_comp j
  (Algebra.norm_norm (R := A) (S := B) (a := x)).symm

lemma trace_comp [FiniteDimensional k B] [FiniteDimensional k C]
    (j : B →ₐ[k] C) (x : C) :
    (j.comp i).trace x = i.trace (j.trace x) :=
  letI := i.algebra
  letI := j.algebra
  letI := (j.comp i).algebra
  letI := i.tower_comp j
  letI := i.fd
  letI := j.fd
  (Algebra.trace_trace (R := A) (S := B) x).symm

/-- Embeddings extending a given one. -/
abbrev Lifts (e : A →ₐ[k] Ω) := { b : B →ₐ[k] Ω // b.comp i = e }

def liftsEquiv (e : A →ₐ[k] Ω) :
    letI := i.algebra; letI := e.algebra
    (B →ₐ[A] Ω) ≃ i.Lifts e :=
  letI := i.algebra
  letI := e.algebra
  letI := i.tower
  letI := e.tower
  { toFun := fun f => ⟨f.restrictScalars k, AlgHom.ext fun x => f.commutes x⟩
    invFun := fun b => { b.1 with commutes' := fun x => DFunLike.congr_fun b.2 x }
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

section Splitting

variable [FiniteDimensional k B] [CharZero k] [IsAlgClosed Ω]

lemma card_lifts (e : A →ₐ[k] Ω) :
    Nat.card (i.Lifts e) = i.degree := by
  let := i.algebra
  let := e.algebra
  let := i.fd
  let : CharZero A := charZero_of_injective_algebraMap (algebraMap k A).injective
  rw [← Nat.card_congr (i.liftsEquiv e), Nat.card_eq_fintype_card]
  exact AlgHom.card ..

lemma lifts_nonempty (e : A →ₐ[k] Ω) : Nonempty (i.Lifts e) :=
  Nat.card_pos_iff.mp (by rw [card_lifts]; exact i.degree_pos) |>.1


lemma map_norm (e : A →ₐ[k] Ω) (x : B) :
    e (i.norm x) = ∏ b : i.Lifts e, b.val x := by
  let := i.algebra
  let := e.algebra
  let := i.fd
  let : CharZero A := charZero_of_injective_algebraMap (algebraMap k A).injective
  rw [← Equiv.prod_comp (i.liftsEquiv e)]
  exact Algebra.norm_eq_prod_embeddings A Ω x

lemma map_trace (e : A →ₐ[k] Ω) (x : B) :
    e (i.trace x) = ∑ b : i.Lifts e, b.val x := by
  let := i.algebra
  let := e.algebra
  let := i.fd
  let : CharZero A := charZero_of_injective_algebraMap (algebraMap k A).injective
  rw [← Equiv.sum_comp (i.liftsEquiv e)]
  exact trace_eq_sum_embeddings (K := A) Ω (x := x)

end Splitting

/-- Comparison to the usual relative Galois group. -/
def towerAutEquiv [Algebra A B] [IsScalarTower k A B]
    (hi : i = IsScalarTower.toAlgHom k A B) :
    Gal(B/A) ≃* i.aut where
  toFun g := ⟨g.restrictScalars k, (mem_aut ..).mpr fun x => by
    rw [hi]; exact g.commutes x⟩
  invFun g := { g.val with
    commutes' := fun x => by
      subst i
      exact g.property x }
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

lemma galois_iff_card_aut [FiniteDimensional k B] :
    i.Galois ↔ Nat.card i.aut = i.degree := by
  let := i.algebra
  let := i.tower
  let := i.fd
  rw [← Nat.card_congr (i.towerAutEquiv rfl).toEquiv]
  exact ⟨fun h => @IsGalois.card_aut_eq_finrank A _ B _ _ _ h,
    IsGalois.of_card_aut_eq_finrank A B⟩

def conjugate (b : B →ₐ[k] Ω) (s : i.aut) : i.Lifts (b.comp i) :=
  ⟨b.comp s.val.toAlgHom, AlgHom.ext fun x => congrArg b (s.property x)⟩

lemma conjugate_injective (b : B →ₐ[k] Ω) : Injective (i.conjugate b) :=
  fun _ _ h => Subtype.ext (AlgEquiv.ext fun x => b.injective <|
    DFunLike.congr_fun (congrArg Subtype.val h) x)


lemma conjugate_bijective_iff [FiniteDimensional k B] [CharZero k] [IsAlgClosed Ω]
    (b : B →ₐ[k] Ω) : Bijective (i.conjugate b) ↔ i.Galois := by
  let := Fintype.ofFinite i.aut
  rw [Fintype.bijective_iff_injective_and_card, and_iff_right (conjugate_injective ..)]
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    card_lifts, galois_iff_card_aut]

variable {i} in
lemma Galois.conjugate [FiniteDimensional k B] [CharZero k] (h : i.Galois)
    {b c : B →ₐ[k] Ω} (e : b.comp i = c.comp i) :
    ∃! s : i.aut, b.comp s.val.toAlgHom = c := by
  let j := IsScalarTower.toAlgHom k Ω (AlgebraicClosure Ω)
  obtain ⟨s, hs⟩ := ((i.conjugate_bijective_iff (j.comp b)).mpr h).2
    ⟨j.comp c, congrArg (j.comp ·) e.symm⟩
  have hs' : b.comp s.val.toAlgHom = c := AlgHom.ext fun x =>
    j.injective (DFunLike.congr_fun (congrArg Subtype.val hs) x)
  exact ⟨s, hs', fun t ht => i.conjugate_injective b <|
    Subtype.ext (Eq.trans ht hs'.symm)⟩


lemma postcomp_injective (f : B →ₐ[k] Ω) :
    Injective (f.comp : (A →ₐ[k] B) → _) :=
  fun _ _ h => AlgHom.ext fun x => f.injective (DFunLike.congr_fun h x)

lemma postcomp_bijective [FiniteDimensional k A] [CharZero k]
    [IsAlgClosed B] [IsAlgClosed Ω] (f : B →ₐ[k] Ω) :
    Bijective (f.comp : (A →ₐ[k] B) → _) := by
  rw [Fintype.bijective_iff_injective_and_card, AlgHom.card, AlgHom.card]
  exact ⟨postcomp_injective f, rfl⟩

end AlgHom

namespace OAI.NumberTheory.StrongArtin

variable {ι : Type} {E : ι → Type} [∀ j, Field (E j)] [∀ j, Algebra k (E j)]

/-- A Cartesian diagram on field spectra (expressed via geometric points in Ω). -/
structure Cartesian (Ω : Type) [Field Ω] [Algebra k Ω]
    (f : A →ₐ[k] B) (g : A →ₐ[k] C) (u : ∀ j, B →ₐ[k] E j) (v : ∀ j, C →ₐ[k] E j) :
    Prop where
  comm (j) : (u j).comp f = (v j).comp g
  unique (b : B →ₐ[k] Ω) (c : C →ₐ[k] Ω) (e : b.comp f = c.comp g) :
    ∃! t : Σ j, E j →ₐ[k] Ω, t.2.comp (u t.1) = b ∧ t.2.comp (v t.1) = c


namespace Cartesian

variable {f : A →ₐ[k] B} {g : A →ₐ[k] C}
  {u : ∀ j, B →ₐ[k] E j} {v : ∀ j, C →ₐ[k] E j}

lemma symm (sq : Cartesian Ω f g u v) :
    Cartesian Ω g f v u where
  comm j := (sq.comm j).symm
  unique c b e := by
    obtain ⟨t, ht, un⟩ := sq.unique b c e.symm
    exact ⟨t, ht.symm, fun s hs => un s hs.symm⟩

lemma enlarge [FiniteDimensional k B] [FiniteDimensional k C]
    [∀ j, FiniteDimensional k (E j)]
    [CharZero k] [IsAlgClosed Ω] [IsAlgClosed D]
    (sq : Cartesian Ω f g u v) (l : Ω →ₐ[k] D) :
    Cartesian D f g u v where
  comm := sq.comm
  unique b c e := by
    obtain ⟨b, rfl⟩ := l.postcomp_bijective.2 b
    obtain ⟨c, rfl⟩ := l.postcomp_bijective.2 c
    obtain ⟨t, ht, un⟩ := sq.unique b c (l.postcomp_injective e)
    refine ⟨⟨t.1, l.comp t.2⟩, ⟨congrArg l.comp ht.1, congrArg l.comp ht.2⟩, ?_⟩
    rintro ⟨j, d⟩ hd
    obtain ⟨d, rfl⟩ := l.postcomp_bijective.2 d
    have eq := un ⟨j, d⟩ ⟨l.postcomp_injective hd.1, l.postcomp_injective hd.2⟩
    subst t; rfl


def fiberEquiv (sq : Cartesian Ω f g u v) (c : C →ₐ[k] Ω) :
    (Σ j, (v j).Lifts c) ≃ f.Lifts (c.comp g) :=
  Equiv.ofBijective
    (fun d => ⟨d.2.val.comp (u d.1), by
      rw [AlgHom.comp_assoc, sq.comm, ← AlgHom.comp_assoc, d.2.property]⟩)
    ⟨by
      rintro ⟨j, d, hd⟩ ⟨j', d', hd'⟩ h
      have eq : d.comp (u j) = d'.comp (u j') := congrArg Subtype.val h
      have huniq := sq.unique (d.comp (u j)) c
        (by rw [AlgHom.comp_assoc, sq.comm, ← AlgHom.comp_assoc, hd])
      have hpair : (⟨j,d⟩ : Σ j, E j →ₐ[k] Ω) = ⟨j',d'⟩ :=
        huniq.unique ⟨rfl, hd⟩ ⟨eq.symm, hd'⟩
      cases hpair; rfl, by
      rintro ⟨b, e⟩
      obtain ⟨⟨j, d⟩, ⟨h,hd⟩, -⟩ := sq.unique b c e
      exact ⟨⟨j,d,hd⟩, Subtype.ext h⟩⟩

section

variable [FiniteDimensional k B] [FiniteDimensional k C]
  [∀ j, FiniteDimensional k (E j)] [CharZero k] [IsAlgClosed Ω] [Fintype ι]

lemma degree (sq : Cartesian Ω f g u v) :
    ∑ j, (v j).degree = f.degree := by
  simpa only [Nat.card_sigma, AlgHom.card_lifts] using
    Nat.card_congr (sq.fiberEquiv IsAlgClosed.lift)

lemma norm (sq : Cartesian Ω f g u v) (x : B) :
    g (f.norm x) = ∏ j, (v j).norm (u j x) := by
  let c : C →ₐ[k] Ω := IsAlgClosed.lift
  apply (show Injective c from c.injective)
  rw [← AlgHom.comp_apply, map_prod, AlgHom.map_norm,
    ← (sq.fiberEquiv c).prod_comp, Fintype.prod_sigma]
  simp_rw [AlgHom.map_norm]
  rfl

lemma trace (sq : Cartesian Ω f g u v) (x : B) :
    g (f.trace x) = ∑ j, (v j).trace (u j x) := by
  let c : C →ₐ[k] Ω := IsAlgClosed.lift
  apply (show Injective c from c.injective)
  rw [← AlgHom.comp_apply, map_sum, AlgHom.map_trace,
    ← (sq.fiberEquiv c).sum_comp, Fintype.sum_sigma]
  simp_rw [AlgHom.map_trace]
  rfl

end

end Cartesian
end OAI.NumberTheory.StrongArtin
