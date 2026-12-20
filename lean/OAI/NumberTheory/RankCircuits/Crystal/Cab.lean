/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import OAI.NumberTheory.EllipticRank.Down.Lit
public import OAI.NumberTheory.RankCircuits.Crystal.Neutral

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA

variable {k : NF} {I : Obj.{0}} {p : HPrime}

namespace NF.Iris

/-- High correspondent to a low color. -/
@[internal] def up (i : k.Iris) (σ : k.Gal) : k.Gal := ★(σ * i.frob)
/-- Low correspondent to a high color. -/
@[internal] def down (i : k.Iris) (σ : k.Gal) : k.Gal := ★(σ * i.frob⁻¹)

@[simp] lemma up_down (i : k.Iris) (σ : k.Gal) : i.up (i.down σ) = σ := by standardize; simp
@[simp] lemma down_up (i : k.Iris) (σ : k.Gal) : i.down (i.up σ) = σ := by standardize; simp

end NF.Iris

/-- Family of matrices for lens action.
The arguments are the **focused place** and the **color** (Galois element).
For a (world $v$,color $σ$), pass the place of $v ∘ σ$. -/
abbrev Cab (k : NF) (I : Obj.{0}) : Type := k.irises ⟶ᵢ k.Gal ⟶ᵢ k.mat I I

namespace Cab
variable (w w' : Cab k I) (i : k.Iris) (σ : k.Gal)

lemma ext {w w' : Cab k I} (h : ∀ i σ, w i σ = w' i σ) : w = w' := by
  standardize with h; exact funext (fun i => funext (h i))

@[internal] def hiToLo : Cab k I := opack fun i : k.Iris => opack fun σ => w i (i.up σ)
@[internal] def loToHi : Cab k I := opack fun i : k.Iris => opack fun σ => w i (i.down σ)

@[internal] def branch (A : k.Gal ⟶ᵢ k.mat I I) : Cab k I := opack fun _ => A
@[internal] def rove (u : k.irises ⟶ᵢ k.mat I I) : Cab k I :=
  opack fun i => opack fun _ => u i
@[internal] def vert (A : k.mat I I) : Cab k I :=
  opack fun _ => opack fun _ => A

@[simp] lemma hiToLo_apply : w.hiToLo i σ = w i (i.up σ) := by standardize; rfl
@[simp] lemma loToHi_apply : w.loToHi i σ = w i (i.down σ) := by standardize; rfl
@[simp] lemma hiToLo_loToHi : w.loToHi.hiToLo = w := by
  apply ext
  intro i σ; rw [hiToLo_apply,loToHi_apply,NF.Iris.down_up]
@[simp] lemma loToHi_hiToLo : w.hiToLo.loToHi = w := by
  apply ext
  intro i σ; rw [loToHi_apply,hiToLo_apply,NF.Iris.up_down]

@[simp] lemma branch_apply (A : k.Gal ⟶ᵢ k.mat I I) : branch A i σ = A σ := by standardize; rfl
@[simp] lemma rove_apply (u : k.irises ⟶ᵢ k.mat I I) : rove u i σ = u i := by standardize; rfl
@[simp] lemma vert_apply (A : k.mat I I) : vert A i σ = A := by standardize; rfl

lemma one_apply : (1 : Cab k I) i σ = 1 := by standardize; rfl

@[legal] lemma legal_hiToLo : Legal (@hiToLo k I) := by
  legal_intro J x hx
  obtain ⟨x,rfl⟩ := hx.internal
  apply lit
  standardize
  exact ⟨_,fun _ => rfl⟩

@[legal] lemma legal_loToHi : Legal (@loToHi k I) := by
  legal_intro J x hx
  obtain ⟨x,rfl⟩ := hx.internal
  apply lit
  standardize
  exact ⟨_,fun _ => rfl⟩

@[legal] lemma legal_branch : Legal (@branch k I) := by
  legal_intro J x hx
  obtain ⟨x,rfl⟩ := hx.internal
  apply lit
  standardize
  exact ⟨_,fun _ => rfl⟩

@[legal] lemma legal_rove : Legal (@rove k I) := by
  legal_intro J x hx
  obtain ⟨x,rfl⟩ := hx.internal
  apply lit
  standardize
  exact ⟨_,fun _ => rfl⟩

@[legal] lemma legal_vert : Legal (@vert k I) := by
  legal_intro J x hx
  obtain ⟨x,rfl⟩ := hx.internal
  apply lit
  standardize
  exact ⟨_,fun _ => rfl⟩

variable [HFinite I]

lemma mul_apply : (w * w') i σ = w i σ * w' i σ := by standardize; rfl

@[internal] def back : Cab k I := opack fun i => opack fun σ => (w i σ)⁻¹
@[simp] lemma back_apply : w.back i σ = (w i σ)⁻¹ := by standardize; rfl

@[internal] def Ignites (p : HPrime) :=
  ∀ i : k.Iris, i.p = p → ∀ σ, i.Neutral (w i σ)

@[legal] theorem legal_Ignites : Legal (Ignites (k := k) (I := I)) := by
  legal_intro J w hw hs _hs p hp
  change Plot fun i => (w i).Ignites (p i)
  clear _hs hs
  apply (plot_prop _).mpr
  obtain ⟨w,rfl⟩ := hw.internal
  obtain ⟨p,rfl⟩ := hp.internal
  unfold IsPredicate
  standardize
  exact ⟨_,fun _ => Iff.rfl⟩

namespace Ignites
variable {w w' : Cab k I}

lemma one (p) : (1 : Cab k I).Ignites p := fun _ _ _ => by rw [one_apply]; exact .one

lemma mul (h : w.Ignites p) (g : w'.Ignites p) : (w*w').Ignites p :=
  fun i e σ => by rw [mul_apply]; exact (h i e σ).mul (g i e σ)

lemma back (h : w.Ignites p) : w.back.Ignites p :=
  fun i e σ => by rw [back_apply]; exact (h i e σ).inv

lemma loToHi (h : w.Ignites p) : w.loToHi.Ignites p :=
  fun i e _ => by rw [loToHi_apply]; exact h i e _

lemma hiToLo (h : w.Ignites p) : w.hiToLo.Ignites p :=
  fun i e _ => by rw [hiToLo_apply]; exact h i e _

lemma branch {A : k.Gal ⟶ᵢ k.mat I I} (h : ∀ σ, k.UnitAt p (A σ)) :
    (branch A).Ignites p := by
  rintro i rfl σ; rw [branch_apply]; exact (h σ).neutral

lemma vert {A : k.mat I I} (h : k.UnitAt p A) : (vert A).Ignites p := by
  rintro i rfl σ; rw [vert_apply]; exact h.neutral

end Ignites

end Cab
end OAI.NumberTheory.RankCircuits.Square
