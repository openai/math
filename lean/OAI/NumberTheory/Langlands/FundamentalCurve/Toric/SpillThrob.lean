module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.InletSpill
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Throb
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Inlet.Reset
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Mount
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.Clean
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSTrim
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Dial.Lever

/-!
# Comparing throbs across grids
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link BS
open scoped Ac Reg

variable {R : Arith} [Compatible R] {T : Press R}
variable {G : Type} [CommGroup G]
variable {U V A B C D : Type} {W X Y Z : Reg R}
variable {s : Spin} {H : Axes R}
open ArithmeticIntersections.Toric (DyadRoot)

/-- Halo after tensoring an empty signal. -/
lemma Halo.pad {sh : Shoal} {ι J : Type} {pos : J → ι → ℂ} {f : J → BS W}
    (h : Halo sh pos f) (X : Reg R) :
    Halo sh pos (fun j => (0 : BS X) ⊗ₛ f j) where
  cap j := (h.cap j).zero_tensor
  major t n := by
    obtain ⟨g,c,m,a⟩ := h.major t n
    refine ⟨0 ⊗ₛ g,c.zero_tensor,?_,fun j hj => tensor_mono le_rfl (a j hj)⟩
    simpa only [mean_tensor,mean_zero,zero_add]

variable {k : ℕ} (u : Inlet H k)

/-- Aley: common number to compare throbs to. Positions impose common halo.
The scan watch register may vary with the throb queried. -/
def Aley {J : Type} (z : J → DyadRoot.grid k) (n : ℕ)
    (f : J → u.I → BS X) (l : Link (Z ⊗ᵣ X) (Z ⊗ᵣ X)) (p : Leaf T A Z)
    (c a : ℝ) :=
  ∀ {G U W} [CommGroup G] (d : Dial T G U W) (g : u.I → BS W) (t : A → G),
    (∀ i, (g i).mean = 0) →
    ∀ r : DyadRoot.grid n → J, Function.Injective (z ∘ r) →
      (∀ j, ∃ e : Link W X, (∀ i, (g i).mv e = f (r j) i) ∧
        e.before Z ≫ᵢ l = d.lever p t ≫ᵢ e.before Z) →
      |d.throb (u.mixer.put g) p t - a| ≤ 2*c

lemma aley {J : Type} (z : J → DyadRoot.grid k) (n : ℕ)
    (f : J → u.I → BS X) (l : Link (Z ⊗ᵣ X) (Z ⊗ᵣ X)) (p : Leaf T A Z)
    {sh : Shoal} {width c : ℝ} (room : sh.Room 1 width (width/2^n) c)
    (halo : ∀ i, Halo sh (fun j (_ : Fin 1) => u.pos i (z j)) (fun j => f j i)) :
    ∃ a, Aley u z n f l p c a := by
  obtain ⟨y,m,h⟩ := u.spill room z _ (fun i => (halo i).pad Z)
  simp_rw [u.valid.tensor _ _ free_zero] at h
  refine ⟨y.d₁ (y.mv (l.before _)), ?_⟩
  intro G U W _ d g t mg r inj grids
  choose e move link using grids
  have warm := room.warm
  have mount : Mount (fun j => reset H width (z (r j)) (width/2^n))
      (fun j => (e j).before Z) (0 ⊗ₛ u.mixer.put g) y := by
    intro j a
    rw [mv_before, ← u.valid.mv, show (fun i => (g i).mv (e j)) = _ from funext (move j)]
    exact (h _ _ (by positivity) le_rfl a).1
  have b := mount.shift (u.reset_grid warm inj) link
  rw [mean_tensor,mean_zero,u.valid.mean_zero mg,add_zero,sub_zero] at b
  exact b.trans (by gcongr)

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
