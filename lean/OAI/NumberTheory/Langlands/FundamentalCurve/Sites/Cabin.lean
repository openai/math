module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SheetBundle

/-!
# Simultaneous framing group: wreath product
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}
variable {S T : Type} {P : Sheet D S} {Q : Sheet D T}

variable {ι j n : Type} [Fintype ι] [Fintype j] [Fintype n]
  [DecidableEq ι] [DecidableEq j] [DecidableEq n]

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
variable {σ : Sheeting G S} {τ : Sheeting G T}

def Cabin (S ι : Type) [Fintype ι] [DecidableEq ι] := Shuffle S × (S → FrameGL ι)

omit [DecidableEq ι] [DecidableEq j] in
theorem metriz_matrix : MetrizableSpace (Matrix ι j ℂ) :=
  inferInstanceAs (MetrizableSpace (ι → j → ℂ))

theorem metriz_frame : MetrizableSpace (FrameGL ι) := by
  have : MetrizableSpace (Matrix ι ι ℂ) := metriz_matrix
  have : MetrizableSpace (Matrix ι ι ℂ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.metrizableSpace
  exact Units.isEmbedding_embedProduct.metrizableSpace

attribute [local instance] metriz_frame

namespace Cabin

def perm (x : Cabin S ι) : Shuffle S := x.1
def mat (x : Cabin S ι) : S → FrameGL ι := x.2

def mk (p : Shuffle S) (m : S → FrameGL ι) : Cabin S ι := (p,m)

@[ext]
theorem ext {x y : Cabin S ι} (p : x.perm = y.perm) (m : x.mat = y.mat) :
    x = y := Prod.ext p m

instance : One (Cabin S ι) := ⟨mk 1 (fun _ => 1)⟩
instance : Mul (Cabin S ι) :=
  ⟨fun x y => mk (x.perm * y.perm) fun s => x.mat (y.perm s) * y.mat s⟩
instance : Inv (Cabin S ι) :=
  ⟨fun x => mk x.perm⁻¹ fun s => (x.mat (x.perm⁻¹ s))⁻¹⟩


variable (p : Shuffle S) (m : S → FrameGL ι) (x y : Cabin S ι)

@[simp] theorem mk_perm : (mk p m).perm = p := rfl
@[simp] theorem mk_mat : (mk p m).mat = m := rfl
@[simp] theorem one_perm : (1 : Cabin S ι).perm = 1 := rfl
@[simp] theorem one_mat (s) : (1 : Cabin S ι).mat s = 1 := rfl
@[simp] theorem mul_perm : (x*y).perm = x.perm * y.perm := rfl
@[simp] theorem mul_mat (s) : (x*y).mat s = x.mat (y.perm s) * y.mat s := rfl
@[simp] theorem inv_perm : x⁻¹.perm = x.perm⁻¹ := rfl
@[simp] theorem inv_mat (s) : x⁻¹.mat s = (x.mat (x.perm⁻¹ s))⁻¹ := rfl

instance : Group (Cabin S ι) where
  one_mul _ := ext (one_mul _) (by funext s; simp)
  mul_one _ := ext (mul_one _) (by funext s; simp)
  mul_assoc _ _ _ := ext (mul_assoc ..) (by funext s; simp [mul_assoc])
  inv_mul_cancel _ := ext (inv_mul_cancel _) (by funext s; simp)

instance : TopologicalSpace (Cabin S ι) :=
  inferInstanceAs (TopologicalSpace (Shuffle S × (S → FrameGL ι)))

instance [Finite S] : MetrizableSpace (Cabin S ι) :=
  inferInstanceAs (MetrizableSpace (Shuffle S × (S → FrameGL ι)))

@[fun_prop]
theorem continuous_perm : Continuous (perm : Cabin S ι → _) := continuous_fst

@[fun_prop]
theorem continuous_mat : Continuous (mat : Cabin S ι → _) := continuous_snd


theorem continuous_mk {α : Type*} [TopologicalSpace α] {p : α → Shuffle S}
    {m : α → S → FrameGL ι} (hp : Continuous p) (hm : Continuous m) :
    Continuous (fun a => mk (p a) (m a)) := hp.prodMk hm

instance : IsTopologicalGroup (Cabin S ι) where
  toContinuousMul := ⟨continuous_mk
    ((continuous_perm.comp continuous_fst).mul (continuous_perm.comp continuous_snd))
    (continuous_pi fun s =>
      (continuous_read (continuous_mat.comp continuous_fst)
        ((locallyDiscrete (continuous_perm.comp continuous_snd)).comp (fun p => p s))).mul
        ((continuous_apply s).comp (continuous_mat.comp continuous_snd)))⟩
  toContinuousInv := ⟨continuous_mk continuous_perm.inv
    (continuous_pi fun s => (continuous_read continuous_mat
      ((locallyDiscrete continuous_perm).comp (fun p => p⁻¹ s))).inv)⟩


def permHom : Cabin S ι →ₜ* Shuffle S where
  toFun := perm
  map_one' := one_perm
  map_mul' := mul_perm
  continuous_toFun := continuous_perm

end Cabin

namespace SheetBundle

variable (B : SheetBundle P ι)

/-- Combined transport on base. -/
def cabin : TransLaw D (Cabin S ι) where
  trans f := ⟨fun x => .mk (P.trans f x) (B.mat f x),
    Cabin.continuous_mk (P.trans f).continuous (B.mat f).continuous⟩
  trans_id X x := Cabin.ext (P.trans_id _ _) (funext (B.mat_id X x))
  trans_comp f g x := Cabin.ext (P.trans_comp ..) (funext (B.mat_comp f g x))

@[simp]
theorem cabin_perm (a : X ⟶ Y) (x) : (B.cabin.trans a x).perm = P.trans a x := rfl

@[simp]
theorem cabin_mat (a : X ⟶ Y) (x) : (B.cabin.trans a x).mat = B.mat a x := rfl

end SheetBundle

namespace SheetRep

variable (V : SheetRep σ ι)

def cabin : G →ₜ* Cabin S ι where
  toFun g := .mk (σ g) (V.mat g)
  continuous_toFun := Cabin.continuous_mk σ.continuous V.mat.continuous
  map_one' := Cabin.ext (map_one σ) (funext V.mat_one)
  map_mul' g h := Cabin.ext (map_mul σ g h) (funext (V.mat_mul g h))

@[simp] theorem cabin_perm (g) : (V.cabin g).perm = σ g := rfl
@[simp] theorem cabin_mat (g) : (V.cabin g).mat = V.mat g := rfl

theorem bundle_cabin (L : TransLaw D G) :
    (V.bundle L).cabin = L.push V.cabin := rfl


theorem ext {V W : SheetRep σ ι} (e : ∀ g s, V.mat g s = W.mat g s) : V = W := by
  have : V.mat = W.mat := ContinuousMap.ext fun g => funext (e g)
  cases V; cases W; cases this; rfl

/-- All homomorphisms with the correct projection arise. -/
theorem of_cabin (ψ : G →ₜ* Cabin S ι) (e : ∀ g, (ψ g).perm = σ g) :
    ∃! V : SheetRep σ ι, V.cabin = ψ := by
  let U : SheetRep σ ι := {
    mat := ⟨fun g => (ψ g).mat, Cabin.continuous_mat.comp ψ.continuous⟩
    mat_one _ := by simp
    mat_mul _ _ _ := by simp [e]
  }
  refine ⟨U, DFunLike.ext _ _ (fun g => Cabin.ext (e g).symm rfl), ?_⟩
  intro V h
  exact ext fun g s => congrArg (fun p => (p g).mat s) h

end SheetRep

theorem SheetBundle.ext {B B' : SheetBundle P ι}
    (e : ∀ {X Y : D.Test} (a : X ⟶ Y) x s, B.mat a x s = B'.mat a x s) : B = B' := by
  cases B with | mk m =>
  cases B' with | mk m' =>
  have : @m = @m' := by funext X Y a; exact ContinuousMap.ext fun x => funext (e a x)
  cases this; rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
