module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Cabin
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Workbook for framed isomorphisms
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

namespace SheetBundle

variable {B B' B'' : SheetBundle P ι}

namespace Hom

@[simp]
theorem comp_val {C : SheetBundle P j} {C' : SheetBundle P n}
    (b : Hom C C') (a : Hom B C) (X) (x) (s) :
    (b.comp a).val X x s = b.val X x s * a.val X x s := rfl

@[simp]
theorem id_val (B : SheetBundle P ι) (X) (x) (s) : (id B).val X x s = 1 := rfl

variable {m : Type} [Fintype m] [DecidableEq m]
  {C : SheetBundle P j} {C' : SheetBundle P n} {C'' : SheetBundle P m}

@[simp]
theorem id_comp (a : Hom B C) : (id C).comp a = a := by ext; simp

@[simp]
theorem comp_id (a : Hom B C) : a.comp (id B) = a := by ext; simp

theorem assoc (c : Hom C' C'') (b : Hom C C') (a : Hom B C) :
    (c.comp b).comp a = c.comp (b.comp a) := by ext; simp [Matrix.mul_assoc]

def pull (a : Hom B C) (F : DisplayMap E D) : Hom (B.pull F) (C.pull F) where
  val X := a.val (F.obj X)
  natural f x s := by
    have e := a.natural (F.map f) x s
    rw [locMap_map] at e
    exact e


def reindex (a : Hom B C) (r : SheetMap Q P) : Hom (B.reindex r) (C.reindex r) where
  val X := ⟨fun x t => a.val X x (r.val X x t),
    continuous_pi fun t => continuous_read (a.val X).continuous ((r.locally X).comp (· t))⟩
  natural _ _ _ := by simp [r.natural, SheetBundle.reindex, a.natural]

-- Both operations preserve identities and composition definitionally.

end Hom

/-- Invertible change of frames. -/
@[ext]
structure Gauge (B B' : SheetBundle P ι) where
  val (X : D.Test) : C(X.base.space, S → FrameGL ι)
  natural {X Y : D.Test} (f : X ⟶ Y) (x s) :
    val X x (P.trans f x s) * B.mat f x s = B'.mat f x s * val Y (locMap f x) s

namespace Gauge

def refl (B : SheetBundle P ι) : Gauge B B where
  val _ := .const _ (fun _ => 1)
  natural _ _ _ := by simp

def comp (b : Gauge B' B'') (a : Gauge B B') : Gauge B B'' where
  val X := b.val X * a.val X
  natural f x s := by
    simp only [ContinuousMap.mul_apply, Pi.mul_apply]
    rw [mul_assoc, a.natural, ← mul_assoc, b.natural, mul_assoc]

def symm (a : Gauge B B') : Gauge B' B where
  val X := (a.val X)⁻¹
  natural _ _ _ := by simp [inv_mul_eq_iff_eq_mul, ← mul_assoc, a.natural]

def hom (a : Gauge B B') : Hom B B' where
  val X := ⟨fun x s => (a.val X x s).val, continuous_pi fun s =>
    Units.continuous_val.comp ((continuous_apply s).comp (a.val X).continuous)⟩
  natural f x s := congrArg Units.val (a.natural f x s)


theorem iso (a : Gauge B B') :
    a.symm.hom.comp a.hom = .id B ∧ a.hom.comp a.symm.hom = .id B' := by
  constructor <;> ext <;> simp [hom, symm]

/-- Aligned cabin frame change. -/
def cabin (a : Gauge B B') : B.cabin.Hom B'.cabin where
  val X := ⟨fun x => .mk 1 (a.val X x), Cabin.continuous_mk continuous_const (a.val X).continuous⟩
  natural _ _ := Cabin.ext (by simp) (by funext s; simp [a.natural])

def ofCabin (b : B.cabin.Hom B'.cabin) (h : ∀ X x, (b.val X x).perm = 1) : Gauge B B' where
  val X := ⟨fun x => (b.val X x).mat, Cabin.continuous_mat.comp (b.val X).continuous⟩
  natural f x s := by
    simpa [h] using congrArg (fun p => p.mat s) (b.natural f x)

end Gauge
end SheetBundle

namespace SheetRep

variable {V V' V'' : SheetRep σ ι}

/-- Invertible intertwiner. -/
def Gauges (V V' : SheetRep σ ι) (a : S → FrameGL ι) : Prop :=
  ∀ g s, a (σ g s) * V.mat g s = V'.mat g s * a s

namespace Gauges

variable {a b : S → FrameGL ι}

theorem intertwines (ha : V.Gauges V' a) : V.Intertwines V' (fun s => (a s).val) :=
  fun _ _ => congrArg Units.val (ha _ _)

theorem symm (ha : V.Gauges V' a) : V'.Gauges V (fun s => (a s)⁻¹) :=
  fun _ _ => by simp [inv_mul_eq_iff_eq_mul, ← mul_assoc, ha _ _]


theorem comp (hb : V'.Gauges V'' b) (ha : V.Gauges V' a) :
    V.Gauges V'' (fun s => b s * a s) :=
  fun _ _ => by rw [mul_assoc, ha, ← mul_assoc, hb, mul_assoc]

def gauge (ha : V.Gauges V' a) (L : TransLaw D G) :
    (V.bundle L).Gauge (V'.bundle L) where
  val _ := .const _ a
  natural _ _ := ha _

end Gauges

namespace Intertwines

variable {W : SheetRep σ j} {a : S → Matrix j ι ℂ}

theorem pull (h : V.Intertwines W a) (φ : H →ₜ* G) :
    (V.pull φ).Intertwines (W.pull φ) a := fun _ => h _

theorem reindex (h : V.Intertwines W a) {f} (hf : SheetEquivariance τ σ f) :
    (V.reindex hf).Intertwines (W.reindex hf) (a ∘ f) :=
  fun _ _ => by dsimp; rw [hf]; exact h _ _

end Intertwines

/-- Reindexing commutes with association (also on Hom definitionally). -/
theorem reindex_bundle (V : SheetRep σ ι) {f} (hf : SheetEquivariance τ σ f)
    (L : TransLaw D G) :
    (V.reindex hf).bundle L = (V.bundle L).reindex (hf.sheet L) := rfl

end SheetRep
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
