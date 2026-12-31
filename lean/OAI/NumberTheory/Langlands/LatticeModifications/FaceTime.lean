module

public import OAI.NumberTheory.Langlands.LatticeModifications.SunDial

/-!
# Width of the ruler tag
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply PIT Probe _root_.CategoryTheory

namespace PIT

variable {I D : Type} [AddCommGroup D]

def Entry.net : Qty →+ Entry I D where
  toFun w := ⟨w,fun _ => w,0⟩
  map_zero' := rfl
  map_add' _ _ := Entry.ext rfl rfl (add_zero _).symm

variable {σ : Type} [Finite σ]

def Daylot.width (L : Daylot σ) (v : σ → ℚ) : Qty :=
  letI := Fintype.ofFinite σ
  ∑ a, v a • L.ray a

theorem Atlas.tag_net (L : Daylot σ) (v : σ → ℚ) :
    Atlas.tag (0 : Entry I D) (fun a => (L.ray a).path) v = Entry.net (L.width v) := by
  unfold Atlas.tag Daylot.width
  let := Fintype.ofFinite σ
  change 0 + ∑ a, Entry.net (v a • L.ray a) = _
  rw [zero_add, ← map_sum]

theorem Atlas.tag_rays (A : Face) (v : A → ℚ) :
    Atlas.tag (0 : Entry I D) (fun a => (A.rays a).path) v = Entry.net (A.extend v) := by
  unfold Atlas.tag
  let := Fintype.ofFinite A
  change 0 + ∑ a, Entry.net (v a • A.rays a) = _
  simp only [zero_add, ← map_sum, ← Face.extend_axis, ← map_smul, Euler.sum_smul_axis]

end PIT

namespace Emission.Years

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable {x : Years K T} {p : x.Buttons} {s : ℕ → ℕ} {m : T.Records} {A : Face}

theorem Daywheel.tag (z : x.Daywheel p s m A) (a) :
    z.ruler.tag a = Entry.net (A.extend a.level) := Atlas.tag_rays ..

variable {σ : Type} [Finite σ] {L : Daylot σ}

theorem Floatwheel.tag_net (z : x.Floatwheel p m L) (a) :
    z.ruler.tag a = Entry.net (L.width a.level) := Atlas.tag_net ..

theorem Floatwheel.Ready.uses [Forge.DialLaw] {U : UFrame I} {F : Face}
    {d : Deck U} {z : x.Floatwheel p m L}
    (r : z.Ready U F) (h : x.Age U p s d F m)
    {a b} (f : a ⟶ b) :
    (z.ruler.reel.map f).Uses U ⊥ :=
  Forge.DialLaw.uses r h.basic f

end Emission.Years

end OAI.NumberTheory.Langlands.LatticeModifications
