module

public import OAI.NumberTheory.Langlands.Hyper.Pins
public import OAI.NumberTheory.Langlands.Hyper.TrialMap
import OAI.NumberTheory.Langlands.Hyper.H.Zero

/-!
# Pinned classes for trials
-/

@[expose] public section

noncomputable section

open OAI.LinearAlgebra.Langlands

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {C D : Type 1} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {I : GrothendieckTopology D} {F : D ⥤ C}

section

variable {k : Type} [Field k] {K : Type} [Field K] {σ : k →+* K}
  {L : Type} [AddCommGroup L] [Module k L]
  {T : Trial k C L} {h : T.Good J}

namespace Extn.Pin

variable (P : h.extn.Pin) {U V : Off C}

def Quiet (U : Off C) (l : L) : Prop :=
  ∀ X, U.ok X → ∃ y ∈ P.sub X, T.p X y = l

lemma has {l : L} (hl : P.Quiet U l) : P.Has U (point l) := by
  intro X hu
  obtain ⟨y,hy,rfl⟩ := hl X hu
  exact ⟨y,hy,ULift.ext _ _ (one_smul k _).symm⟩

variable [CharZero k] {l : L}

def cycle (hl : P.Quiet U l) : RelOne J U T.A :=
  P.boundary (P.has hl)

lemma cycle_abs (hl : P.Quiet U l) :
    ExtOne.pre U.abs (P.cycle hl) = h.boundary l :=
  P.boundary_abs _

lemma cycle_mono (u : U ≤ V) (hl : P.Quiet V l) (hl' : P.Quiet U l) :
    ExtOne.pre (Off.widen u) (P.cycle hl) = P.cycle hl' :=
  P.boundary_mono u _

def linear {M : Type*} [AddCommMonoid M] [Module k M] (f : M →ₗ[k] L)
    (hf : ∀ x, P.Quiet U (f x)) :
    M →ₗ[k] RelOne J U T.A where
  toFun x := P.cycle (hf x)
  map_add' _ _ := P.boundary_add (by rw [map_add,map_add]) _ _ _
  map_smul' _ _ := P.boundary_smul _ (by rw [map_smul,map_smul]; rfl) _ _

lemma semi_cycle [CharZero K] {L' : Type} [AddCommGroup L'] [Module K L']
    {T' : Trial K C L'} {h' : T'.Good J} (P' : h'.extn.Pin)
    (f : Trial.Map σ T T')
    (hf : ∀ X, ∀ x ∈ P.sub X, f.mid.app X x ∈ P'.sub X)
    {l'} (he : f.lab l = l') (hl : P.Quiet U l) (hl' : P'.Quiet U l') :
    ExtOne.semi (U.change σ) f.kern (P.cycle hl) = P'.cycle hl' := by
  let b : Sys.SHom σ (fixed k C L) (fixed K C L') :=
    semiSingle σ (fun _ => ULift.moduleEquiv.symm.toLinearMap.comp
      (f.lab.comp ULift.moduleEquiv.toLinearMap)) (fun _ _ => rfl) 0
  refine P.semi P' f.kern f.mid b f.incl (fun X x => ULift.ext _ _ (f.proj X x)) hf _ _ ?_
  intro X
  apply ULift.ext
  change f.lab ((1:k) • l) = (1:K) • l'
  rw [one_smul,one_smul,he]

lemma across {L' : Type} [AddCommGroup L'] [Module k L']
    {T' : Trial k D L'} {h' : T'.Good I} (P' : h'.extn.Pin)
    (p : Lifts F I J) (f : Trial.Map (.id k) (T.pull F) T')
    (hf : ∀ X, ∀ x ∈ P.sub (F.obj X), f.mid.app X x ∈ P'.sub X)
    {U' : Off D} (u : U' ≤ U.pull F)
    {l'} (he : f.lab l = l') (hl : P.Quiet U l) (hl' : P'.Quiet U' l') :
    ExtOne.post f.kern.cycle
      (ExtOne.pre (Off.widen u) (ExtOne.restrict p (P.cycle hl))) =
        P'.cycle hl' := by
  unfold cycle
  have e := P.restrict p (P.has hl)
  erw [e, (P.pull p).boundary_mono u]
  let b : ((fixed k C L).pull F).Hom (fixed k D L') :=
    .mk (fun _ => ULift.moduleEquiv.symm.toLinearMap.comp
      (f.lab.comp ULift.moduleEquiv.toLinearMap)) (fun _ _ => rfl)
  refine (P.pull p).natural P' f.kern.cycle f.mid.cycle b f.incl
    (fun X x => ULift.ext _ _ (f.proj X x)) hf _ _ ?_
  intro X
  apply ULift.ext
  change f.lab ((1:k) • l) = (1:k) • l'
  rw [one_smul,one_smul,he]

end Extn.Pin

end

namespace Extn.Pin

variable {L : Type} [AddCommGroup L] [Module ℝ L]
  {T : Trial ℝ C L} {h : T.Good J}
  (P : h.extn.Pin) {U : Off C}

def complex : h.complex.extn.Pin where
  sub X :=
    let W := P.sub X
    { carrier := {z | z.re ∈ W ∧ z.im ∈ W}
      zero_mem' := ⟨W.zero_mem,W.zero_mem⟩
      add_mem' h k := ⟨W.add_mem h.1 k.1,W.add_mem h.2 k.2⟩
      smul_mem' _ _ h := ⟨W.sub_mem (W.smul_mem _ h.1) (W.smul_mem _ h.2),
        W.add_mem (W.smul_mem _ h.2) (W.smul_mem _ h.1)⟩ }
  res u _ hx := ⟨P.res u hx.1,P.res u hx.2⟩
  apart _ _ hx := Complexif.ext (P.apart _ _ hx.1) (P.apart _ _ hx.2)

lemma quiet_complex {l : Complexif L} (hr : P.Quiet U l.re) (hi : P.Quiet U l.im) :
    P.complex.Quiet U l := by
  intro X hx
  obtain ⟨r,hr,er⟩ := hr X hx
  obtain ⟨i,hi,ei⟩ := hi X hx
  exact ⟨⟨r,i⟩, ⟨hr,hi⟩, Complexif.ext er ei⟩

lemma complex_cycle {l l'} (he : Complexif.incl l = l')
    (hl : P.Quiet U l) (hl' : P.complex.Quiet U l') :
    ExtOne.complex (U.change _) (P.cycle hl) = P.complex.cycle hl' :=
  P.semi_cycle P.complex T.Incl (fun _ _ hx => ⟨hx,Submodule.zero_mem _⟩) he hl hl'

end Extn.Pin

end OAI.NumberTheory.Langlands.Hyper

/-! ## Passing injectivity to complexified coefficients -/

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
  {L A B : Sys ℝ C} {M : Sys ℂ C}

local notation "σ" => algebraMap ℝ ℂ

def Sys.Im (A : Sys ℝ C) : (A.complex.narrow σ).Hom A :=
  Hom.mk (fun _ => Complexif.imLM) (fun _ _ => rfl)

/-- Change-of-field adjunction, injectivity part. -/
lemma H.detect {W : Coeff ℂ C} (u : Origin σ L M)
    (x : H J M W) (h : H.pre u.lower (H.narrow σ x) = 0) : x = 0 := by
  let f := Semi.raise (Cycle.id (W.narrow σ))
  suffices e : H.semi u f (H.pre u.lower (H.narrow σ x)) = x by rw [← e,h,map_zero]
  clear h
  induction x using H.induction with
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | roof S m g =>
    obtain ⟨R,a,ha⟩ := exists_over u.lower (S.narrow σ)
    rw [H.narrow_roof,H.pre_roof ha]
    have v : u.Over R S (Semi.raise a) := ha
    exact H.semi_roof f v _ _ (zero_add _) (fun _ _ => rfl)

lemma H.narrow_post {V W : Coeff ℂ C} (f : Cycle V W 0) (x : H J M V) :
    H.narrow σ (H.post f x) = H.post (f.narrow σ) (H.narrow σ x) := by
  induction x using H.induction with
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | roof S m g => rw [H.post_roof,H.narrow_roof,H.narrow_roof,H.post_roof]; rfl

lemma ExtOne.post_complex_injective (u : Origin σ L M)
    (f : A.Hom B) (hf : Function.Injective (post (J := J) (L := L) f)) :
    Function.Injective (post (J := J) (L := M) (Sys.complexMap f)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply Subtype.ext
  apply H.detect u
  let y := H.pre u.lower (H.narrow σ x.val)
  let V := (A.complex.single 0).narrow σ
  have hy : (H.gr J L V).Homog 1 y := by
    apply (H.degree_pre u.lower).pres
    obtain ⟨S,g,he⟩ := H.exists_roof x.prop
    rw [← he, H.narrow_roof]
    exact H.homog_roof (S.narrow σ) (g.narrow σ)
  let g := (Sys.complexMap f).narrow σ
  have zero : H.post g y = 0 := by
    dsimp [g,y]
    have h : H.post (Sys.complexMap f) x.val = 0 := congrArg Subtype.val hx
    rw [← H.pre_post, ← H.narrow_post,h,map_zero,map_zero]
  have part (a : Cycle V (A.single 0) 0)
      (b : Cycle ((B.complex.single 0).narrow σ) (B.single 0) 0)
      (e : f.comp a = b.comp g) : H.post a y = 0 := by
    let z : ExtOne J L A := ⟨_, (H.degree_post a).pres hy⟩
    have hz : z = 0 := by
      apply hf
      rw [map_zero]
      apply Subtype.ext
      change H.post f (H.post a y) = 0
      rw [H.post_post,e,← H.post_post,zero,map_zero]
    exact congrArg Subtype.val hz
  let a := A.Re.pre (narrowSingle ..)
  let b := A.Im.pre (narrowSingle ..)
  let i := A.Incl.lower
  let j := ((Complex.I • Cycle.id (A.complex.single 0)).narrow σ).pre i
  have ha := part a (B.Re.pre (narrowSingle ..)) rfl
  have hb := part b (B.Im.pre (narrowSingle ..)) rfl
  have e : i.comp a + j.comp b = Cycle.id V :=
    Cycle.ext fun _ t => Complexif.re_add_im t
  change y = 0
  rw [← H.post_id y, ← e]
  change H.post (i.comp a + j.comp b) y = 0
  rw [H.post_add, LinearMap.add_apply,
    ← H.post_post, ← H.post_post, ha,hb,map_zero,map_zero,add_zero]

end OAI.NumberTheory.Langlands.Hyper
