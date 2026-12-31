module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.AdmitAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Route
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSIndep

/-!
# Naturality of seeing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable {ι : Type} {rel : ι → ι → Prop}
variable [NeutralTensor R] {p : Bank R rel} {S : Cell rel A}

variable {Z : Reg R}

namespace Shot
open Link BS

variable (g : Shot A Z) (F G : BS (B ⊗ᵣ A))

def scale (r : ℝ) : Shot A Z := ⟨g.b.scale r, g.act⟩

lemma scale_view (H : BS A) (r : ℝ) :
    (g.view H).scale r = (g.scale r).view (H.scale r) := by
  rw [view, ← mv_scale, tensor_scale]
  rfl

lemma scale_see (r : ℝ) :
    (g.see F).scale r = (g.scale r).see (F.scale r) := by
  rw [see, ← mv_scale, tensor_scale]
  rfl

lemma mix_see {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    g.see (F.mix G t) = (g.see F).mix (g.see G) t := by
  unfold see
  rw [← mv_mix, tensor_mix, mix_self _ ht]

lemma widen_see (C : Reg R) :
    g.see (F.widen C) = (g.see F).widen C := by
  unfold see widen
  rw [← mv_after, ← mv_before, ← mv_assoc]
  routing

lemma mv_see (e : Link B C) :
    g.see (F.mv (e.after A)) = (g.see F).mv (e.after _) := by
  unfold see
  rw [← mv_after]
  routing

lemma d_see : (g.see F).d (g.see G) = F.d G := by
  rw [see, see, d_mv, d_tensL]

lemma tensor_see (H : BS A) (V : BS B) :
    g.see (V ⊗ₛ H) = V ⊗ₛ g.view H := by
  rw [see, mv_seq, mv_assoc, mv_before, view]

def fleet (ok : g.Ok) (X : Fleet rel A) : Fleet rel (A ⊗ᵣ Z) :=
  (X.tensor (.const _ ok.free ok.simple)).mv g.act

lemma fleet_apply (ok : g.Ok) (X : Fleet rel A) (i : ι) :
    g.fleet ok X i = g.view (X i) := rfl

end Shot
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
