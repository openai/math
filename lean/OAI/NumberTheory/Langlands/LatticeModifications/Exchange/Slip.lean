module

public import OAI.AlgebraicGeometry.Langlands.AffinoidDomains
public import OAI.AlgebraicGeometry.Langlands.Ban

/-!
# Strict tests & finite domain covers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open AlgebraicGeometry.Langlands

open Affinoid

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

variable (K) in
/-- A nonempty strict affinoid. -/
structure Slip extends AffinoidAlg K where
  [nt : Nontrivial carrier]

attribute [instance] Slip.nt
instance : CoeSort (Slip K) Type := ⟨fun A => A.carrier⟩

namespace Slip

variable (A : Slip K)

structure Cover where
  I : Type
  [fin : Finite I]
  B : I → Slip K
  f : (i : I) → A →ₐ[K] B i
  domain : ∀ i, ∃ U, IsDom U (f i)
  covers : ∀ x, ∃ i, x ∈ Set.range (Berk.map (f i))

attribute [instance] Cover.fin

def Locally (P : (B : Slip K) → (A →ₐ[K] B) → Prop) :=
  ∃ C : A.Cover, ∀ i, P (C.B i) (C.f i)

variable {A}
  {P Q : (B : Slip K) → (A →ₐ[K] B) → Prop}

lemma Locally.self (h : P A (.id _ _)) : A.Locally P :=
  ⟨⟨Unit, fun _ => A, fun _ => .id _ _, fun _ => ⟨_, .id⟩, fun x => ⟨(),x,rfl⟩⟩,fun _ => h⟩

lemma Locally.mono (h : A.Locally P) (pq : ∀ B f, P B f → Q B f) : A.Locally Q := by
  obtain ⟨C,h⟩ := h
  exact ⟨C,fun i => pq _ _ (h i)⟩

lemma Locally.bind (h : A.Locally P) (pq : ∀ B f, P B f →
    B.Locally fun D g => Q D (g.comp f)) : A.Locally Q := by
  obtain ⟨C,h⟩ := h
  choose D hh using fun i => pq _ _ (h i)
  refine ⟨⟨(i : C.I) × (D i).I, fun k => (D k.1).B k.2,
    fun k => ((D k.1).f k.2).comp (C.f k.1), ?_, ?_⟩, fun k => hh k.1 k.2⟩
  · rintro ⟨i,j⟩
    obtain ⟨_,u⟩ := C.domain i
    obtain ⟨_,v⟩ := (D i).domain j
    exact ⟨_,v.comp u⟩
  · intro x
    obtain ⟨i,y,rfl⟩ := C.covers x
    obtain ⟨j,z,rfl⟩ := (D i).covers y
    exact ⟨⟨i,j⟩,z,rfl⟩

abbrev pt (A : Slip K) := A →ₐ[K] K
abbrev ball (A : Slip K) [IsAlgClosed K] := ↥(unitBall (Ban K A))

variable [IsAlgClosed K] {B D : Slip K}

def map (f : A →ₐ[K] B) : A.ball →+* B.ball :=
  ((Ban.map f).toRingHom.comp (unitBall (Ban K A)).subtype).codRestrict _ (fun x =>
    (Ban.norm_map_le f x).trans x.2)

def eval (x : A.pt) : A.ball →+* unitBall K :=
  ((Ban.eval x).toRingHom.comp (unitBall (Ban K A)).subtype).codRestrict _ (fun u =>
    (Ban.norm_eval_le x u).trans u.2)

def includeBall (A : Slip K) : unitBall K →+* A.ball :=
  ((algebraMap K (Ban K A)).comp (unitBall K).subtype).codRestrict _ (fun x =>
    (norm_algebraMap' _ _).le.trans x.2)

@[simp] lemma eval_map (f : A →ₐ[K] B) (x : B.pt) (u) :
    eval x (map f u) = eval (x.comp f) u := Subtype.ext (Ban.eval_map ..)

@[simp] lemma map_id (u) : map (.id K A) u = u := Subtype.ext (Ban.map_id ..)

lemma map_comp (f : A →ₐ[K] B) (g : B →ₐ[K] D) (u) :
    map (g.comp f) u = map g (map f u) := Subtype.ext (Ban.map_comp ..)

@[simp] lemma map_include (f : A →ₐ[K] B) (x) : map f (A.includeBall x) = B.includeBall x :=
  Subtype.ext ((Ban.map f).commutes _)

@[simp] lemma eval_include (x : A.pt) (u) : eval x (A.includeBall u) = u :=
  Subtype.ext ((Ban.eval x).commutes _)

end Slip
end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
