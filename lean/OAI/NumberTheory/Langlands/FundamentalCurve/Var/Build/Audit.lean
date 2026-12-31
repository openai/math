module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Track
public import OAI.NumberTheory.Langlands.Sb.SbPairTensor
public import OAI.NumberTheory.Langlands.TensorSbBasic


/-!
# Lossless printing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac

section
variable {C : Ac.{0}} [Abel C] [Measured C]
  {X Y Z U V : C}

def ExactSize (f : Mor X Y) (s : Sb X) :=
  rk (f.push s) = rk s

namespace ExactSize

lemma iff {f : Mor X Y} {s} :
    ExactSize f s ↔ Disjoint s f.ker := by
  have a : rk (f.push s) + rk (s ⊓ f.ker) = rk s := (len _).sb_push_add ..
  rw [ExactSize, ← a, left_eq_add,disjoint_iff]
  rw [← Sb.rk_bot X]
  exact ⟨fun h ↦ (eq_of_le_of_rk_ge bot_le h.le).symm,congrArg _⟩

lemma mono {f : Mor X Y} {s t : Sb X} (h : ExactSize f s) (l : t ≤ s) :
    ExactSize f t := iff.mpr ((iff.mp h).mono_left l)

lemma monic {f : Mor X Y} (h : f.Monic) (s) : ExactSize f s :=
  (len _).sb_push_monic h _

lemma seq {f : Mor X Y} {g : Mor Y Z} {s} (h : ExactSize f s)
    (l : ExactSize g (f.push s)) : ExactSize (f ≫ₐ g) s := by
  rw [ExactSize,Mor.seq_push,l,h]

lemma tensor [Tensor C] [TensorMeasured C]
    {f : Mor X U} {g : Mor Y V} {s t}
    (h : ExactSize f s) (l : ExactSize g t) : ExactSize (f ⊗ₐ g) (s.tensor t) := by
  rw [ExactSize,Sb.push_tensor,Sb.rk_tensor,Sb.rk_tensor,h,l]

end ExactSize
end

open Filter Topology

variable {R : Arith}
variable {I : Type} [Serre.Available.{0}] {U : UFrame I}
variable {W X Y Z : World R U}

variable {A B : I → R.G}

/-- A record is the image with no rank lost. -/
structure Audit (f : ∀ i, Mor (A i) (gen X i)) (s : ∀ i, Sb (A i)) (S : Sb X) : Prop where
  track : Track S (fun i ↦ (f i).push (s i))
  size : ∀ᶠ i in U.f, ExactSize (f i) (s i)

namespace Audit

variable {f : ∀ i, Mor (A i) (gen X i)} {s : ∀ i, Sb (A i)} {S : Sb X}

lemma rank (h : Audit f s S) :
    Tendsto (fun i ↦ rk (s i)) U.f (𝓝 (rk S)) :=
  h.track.rank.congr' h.size

lemma meet (h : Audit f s S) {V : Sb X} {v} {u : ∀ i, Sb (A i)} (l : Track V v)
    (hu : ∀ᶠ i in U.f, (f i).pull (v i) = u i) :
    Audit f (fun i ↦ s i ⊓ u i) (S ⊓ V) where
  track := (h.track.inf l).congr <| by
    filter_upwards [hu] with i e
    rw [← Mor.push_inf_pull,e]
  size := h.size.mono fun _ g ↦ g.mono inf_le_left

lemma top (X : World R U) :
    Audit (fun _ ↦ aid _) (fun _ ↦ ⊤) (⊤ : Sb X) :=
  ⟨(Track.top X).congr_all (fun _ ↦ (Mor.aid_push _).symm),
    Eventually.of_forall fun _ ↦ ExactSize.monic (IsoA.refl _).hom_monic _⟩

lemma tensor [Arith.NeutralTensor R] (h : Audit f s S) {g : ∀ i, Mor (B i) (gen Y i)}
    {t T} (k : Audit g t T) :
    Audit (fun i ↦ f i ⊗ₐ g i) (fun i ↦ (s i).tensor (t i)) (S.tensor T) where
  track := (h.track.tensor k.track).congr_all fun _ ↦ (Sb.push_tensor ..).symm
  size := (h.size.and k.size).mono fun _ h ↦ h.1.tensor h.2

lemma slide (h : Audit f s S) (g : ∀ i, Mor (B i) (gen Y i)) (e : ∀ i, IsoA (A i) (B i))
    {a : Mor X Y} (d : ∀ i, IsoA (gen X i) (gen Y i))
    (l : Arrow a (fun i ↦ (d i).hom))
    (r : ∀ i, f i ≫ₐ (d i).hom = (e i).hom ≫ₐ g i) :
    Audit g (fun i ↦ (e i).hom.push (s i)) (a.push S) where
  track := (h.track.push l).congr_all fun i ↦ by rw [← Mor.seq_push,r,Mor.seq_push]
  size := by
    filter_upwards [h.size] with i hi
    rw [ExactSize,← Mor.seq_push, ← r,hi.seq (.monic (d i).hom_monic _),
      ExactSize.monic (e i).hom_monic]

end Audit
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
