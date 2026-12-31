module

public import OAI.NumberTheory.Langlands.Rack.Defs
public import OAI.NumberTheory.Langlands.LMS.Embedding

/-!
# Surjective isometric image of a Rack test
-/

public section

namespace OAI.NumberTheory.Langlands.Rack

variable {C : Ac} [Tensor C] [Rows C] {S T : LMS C}
  {Ω : Type*} {J : JensenTest Ω} {g : Gens S Ω} {q : Gens T Ω}

variable (f : S.Embedding T)
  (surj : ∀ A, Function.Surjective (f.toFun (A := A)))
  (h : ∀ {A x}, x ∈ q A → ∃ y ∈ g A, x = fun i => f (y i))

include surj h

private lemma preimage_in {A x} (hx : In J T q (A := A) x) :
    ∃ y, In J S g y ∧ x = fun i => f (y i) := by
  induction hx with
  | var hv =>
    obtain ⟨y,hy,e⟩ := h hv
    exact ⟨y, .var hy, e⟩
  | const z =>
    obtain ⟨y,rfl⟩ := surj _ z
    exact ⟨_, .const y, rfl⟩
  | act e _ ih =>
    obtain ⟨_,hy,rfl⟩ := ih
    exact ⟨_, .act e hy, funext fun _ => (f.map_act ..).symm⟩
  | sum p _ _ ih jh =>
    obtain ⟨_,hy,rfl⟩ := ih
    obtain ⟨_,hz,rfl⟩ := jh
    exact ⟨_, .sum p hy hz, funext fun _ => (f.map_sum ..).symm⟩
  | mul _ _ ih jh =>
    obtain ⟨_,hy,rfl⟩ := ih
    obtain ⟨_,hz,rfl⟩ := jh
    exact ⟨_, .mul hy hz, funext fun _ => (f.map_mul ..).symm⟩
  | shift ht _ ih =>
    obtain ⟨_,hy,rfl⟩ := ih
    exact ⟨_, .shift ht hy, funext fun _ => (f.map_shift ..).symm⟩

lemma Joint.image_surj (j : Joint J S g) : Joint J T q where
  bounded hx := by
    obtain ⟨_, hy, rfl⟩ := h hx
    exact HasBound.of_mem ((f.isometry _).lipschitzWith.isBounded_image (j.bounded hy))
      (fun _ => ⟨_, Set.mem_range_self _, rfl⟩)
  rank hx := by
    obtain ⟨_, hy, rfl⟩ := h hx
    simpa only [f.rk_map] using j.rank hy
  test hx z := by
    obtain ⟨_, hy, rfl⟩ := preimage_in f surj h hx
    obtain ⟨x, rfl⟩ := surj _ z
    simpa only [f.gap_map] using j.test hy x

end OAI.NumberTheory.Langlands.Rack
