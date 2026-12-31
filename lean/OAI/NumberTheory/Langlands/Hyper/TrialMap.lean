module

public import OAI.NumberTheory.Langlands.Hyper.SemiPost
public import OAI.NumberTheory.Langlands.Hyper.Entry
public import OAI.NumberTheory.Langlands.Hyper.TrialC

/-!
# Morphisms of trial data
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open LinearAlgebra.Langlands

open CategoryTheory

variable {C D : Type 1} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {I : GrothendieckTopology D} {F : D ⥤ C}

section

variable {k K K' : Type} [Field k] [Field K] [Field K']
  {σ : k →+* K} {τ : K →+* K'} {υ : k →+* K'}

variable {L M N : Type} [AddCommGroup L] [Module k L] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K' N]
  {T : Trial k C L} {S : Trial K C M} {U : Trial K' C N}

namespace Trial

abbrev pull (F : D ⥤ C) (T : Trial k C L) : Trial k D L where
  A := T.A.pull F
  M := T.M.pull F
  i := T.i.pull F
  p X := T.p (F.obj X)
  natural u := T.natural (F.map u)
  zero _ := T.zero _

lemma Good.pull (h : T.Good J) (l : Lifts F I J) : (T.pull F).Good I where
  inj _ := h.inj _
  exact a := h.exact a
  surj _ t := (h.surj _ t).restrict l

lemma Good.pull_boundary [CharZero k] (h : T.Good J) (l : Lifts F I J) (t) :
    ExtOne.restrict l (h.boundary t) = (h.pull l).boundary t :=
  h.extn.restrict_boundary l _

structure Map (σ : k →+* K) (T : Trial k C L) (S : Trial K C M) where
  kern : Sys.SHom σ T.A S.A
  mid : Sys.SHom σ T.M S.M
  lab : L →ₛₗ[σ] M
  incl (X x) : mid.app X (T.i.app X x) = S.i.app X (kern.app X x)
  proj (X x) : S.p X (mid.app X x) = lab (T.p X x)

namespace Map

def pull (F : D ⥤ C) (f : Map σ T S) : Map σ (T.pull F) (S.pull F) :=
  ⟨f.kern.pull F, f.mid.pull F, f.lab, fun _ => f.incl _, fun _ => f.proj _⟩

def comp (g : Map τ S U) (f : Map σ T S) [RingHomCompTriple σ τ υ] :
    Map υ T U where
  kern := g.kern.comp f.kern
  mid := g.mid.comp f.mid
  lab := g.lab.comp f.lab
  incl X x := (congrArg _ (f.incl X x)).trans (g.incl X _)
  proj X x := (g.proj X _).trans (congrArg _ (f.proj X x))

def id (T : Trial k C L) : Map (.id k) T T :=
  ⟨(Cycle.id _).semi, (Cycle.id _).semi, .id, fun _ _ => rfl, fun _ _ => rfl⟩

lemma boundary [CharZero k] [CharZero K] (f : Map σ T S) (h : T.Good J) (g : S.Good J) (t) :
    ExtOne.semi (atScalars σ) f.kern (h.boundary t) = g.boundary (f.lab t) := by
  let b : Sys.SHom σ (fixed k C L) (fixed K C M) :=
    semiSingle σ (fun _ => ULift.moduleEquiv.symm.toLinearMap.comp
      (f.lab.comp ULift.moduleEquiv.toLinearMap)) (fun _ _ => rfl) 0
  exact h.extn.semi_boundary g.extn (atScalars σ) f.kern f.mid b f.incl
    (fun X x => congrArg ULift.up (f.proj X x)) (point t) (point (f.lab t))
    (fun _ x => congrArg ULift.up (f.lab.map_smulₛₗ x.down t))

end Map
end Trial
end

local notation "σ" => algebraMap ℝ ℂ

def semiIncl {V : Type*} [AddCommGroup V] [Module ℝ V] : V →ₛₗ[σ] Complexif V where
  toFun := Complexif.incl
  map_add' := map_add _
  map_smul' := map_smul _

namespace Sys

def Incl (A : Sys ℝ C) : SHom σ A A.complex :=
  semiSingle σ (fun _ => semiIncl)
    (fun u _ => by apply Complexif.ext; rfl; exact map_zero (A.res u)) 0

def Conj (A : Sys ℝ C) : SHom (starRingEnd ℂ) A.complex A.complex :=
  semiSingle _ (fun _ => Complexif.conj)
    (fun u _ => by apply Complexif.ext; rfl; exact map_neg (A.res u) _) 0

def Re (A : Sys ℝ C) : (A.complex.narrow σ).Hom A :=
  Hom.mk (fun _ => Complexif.reLM) (fun _ _ => rfl)

end Sys

namespace ExtOne

variable {L A : Sys ℝ C} {M : Sys ℂ C}

def complex (u : Origin σ L M) : ExtOne J L A →ₛₗ[σ] ExtOne J M A.complex :=
  semi u A.Incl

lemma complex_injective (u : Origin σ L M) :
    Function.Injective (complex (J := J) (A := A) u) := by
  let r := A.Re.pre (narrowSingle ..)
  have h : Function.LeftInverse (H.post (J := J) (L := L) r) (H.post A.Incl.lower) :=
    fun x => by
      rw [H.post_post]
      exact H.post_id x
  intro x y e
  exact Subtype.ext (H.semi_injective u A.Incl h.injective (congrArg Subtype.val e))

end ExtOne

variable {L M : Type} [AddCommGroup L] [Module ℝ L] [AddCommGroup M] [Module ℝ M]
  {T : Trial ℝ C L} {S : Trial ℝ C M}

namespace Trial

def Incl (T : Trial ℝ C L) : Map σ T T.complex where
  kern := T.A.Incl
  mid := T.M.Incl
  lab := semiIncl
  incl X _ := by apply Complexif.ext; rfl; exact (map_zero (T.i.app X)).symm
  proj X _ := by apply Complexif.ext; rfl; exact map_zero (T.p X)

def Conj (T : Trial ℝ C L) : Map (starRingEnd ℂ) T.complex T.complex where
  kern := T.A.Conj
  mid := T.M.Conj
  lab := Complexif.conj
  incl X _ := by apply Complexif.ext; rfl; exact (map_neg (T.i.app X) _).symm
  proj X _ := by apply Complexif.ext; rfl; exact map_neg (T.p X) _

def Map.complex (f : Map (.id ℝ) T S) : Map (.id ℂ) T.complex S.complex where
  kern := (Sys.complexMap f.kern.cycle).semi
  mid := (Sys.complexMap f.mid.cycle).semi
  lab := Complexif.map f.lab
  incl X _ := Complexif.ext (f.incl X _) (f.incl X _)
  proj X _ := Complexif.ext (f.proj X _) (f.proj X _)

lemma Good.boundary_complex (h : T.Good J) (x) :
    ExtOne.complex (atScalars σ) (h.boundary x) = h.complex.boundary (Complexif.incl x) :=
  T.Incl.boundary h h.complex x

end Trial
end OAI.NumberTheory.Langlands.Hyper
