module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Marking
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Symbol

/-!
# Mark tags on symbols

A tag is a witness to approximation by raw points at a specified mark
limit. Typical tags are harmonic vectors. For comparing tensor costs
with harmonic sections it is essential to work linearly with both
those tags and tags of raw points themselves.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel

open Analysis.Langlands

open CategoryTheory Forms Filter Topology HeckeLFunctions

variable {k : Type} [Field k] [Points k]
  {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
  {B : CommAlgCat.{0} k}

variable (F : Panel K b B) (m : Marking K b)

/-- Raw point on the panel. -/
def cutPoint : K.Raw b →ₗ[ℚ] Phi B :=
  (Phi.map F.cut).comp (K.total b)

noncomputable instance : Module ℚ m.E := Module.compHom m.E (algebraMap ℚ ℝ)

/-- Tag a symbol with a limit of marks. -/
def Tagged {d : Deco B} (x : Symbol d) (v : Legs n m.E) : Prop :=
  ∃ p : ℕ → K.Raw b, (∀ j, F.cutPoint (p j) = x j) ∧
    Tendsto (fun j => m.point (p j)) atTop (𝓝 v)

namespace Tagged

variable {F m} {d : Deco B} {x y : Symbol d} {v w : Legs n m.E}

theorem raw (p : K.Raw b) (hx : ∀ j, x j = F.cutPoint p) :
    F.Tagged m x (m.point p) :=
  ⟨fun _ => p, fun j => (hx j).symm, tendsto_const_nhds⟩

theorem zero : F.Tagged m (0 : Symbol d) 0 := by
  simpa only [map_zero] using raw (m := m) (x := (0 : Symbol d)) (F := F) 0 (by simp)

theorem add (hx : F.Tagged m x v) (hy : F.Tagged m y w) :
    F.Tagged m (x + y) (v + w) := by
  obtain ⟨p,hp,ht⟩ := hx
  obtain ⟨q,hq,hs⟩ := hy
  exact ⟨fun j => p j + q j, by simp [hp,hq], by simp only [map_add]; exact ht.add hs⟩

theorem sub (hx : F.Tagged m x v) (hy : F.Tagged m y w) :
    F.Tagged m (x - y) (v - w) := by
  obtain ⟨p,hp,ht⟩ := hx
  obtain ⟨q,hq,hs⟩ := hy
  exact ⟨fun j => p j - q j, by simp [hp,hq], by simp only [map_sub]; exact ht.sub hs⟩

theorem smul (hx : F.Tagged m x v) (r : ℚ) :
    F.Tagged m (r • x) (r • v) := by
  obtain ⟨p,hp,ht⟩ := hx
  refine ⟨fun j => r • p j, by simp [hp], ?_⟩
  have he j : m.point (r • p j) = r • m.point (p j) := map_rat_smul m.point r (p j)
  simp only [he]
  exact ht.const_smul ((algebraMap ℚ ℝ) r)

end Tagged

/-- Tag relation as a rational subspace. -/
def tags (d : Deco B) : Submodule ℚ (Symbol d × Legs n m.E) where
  carrier := {z | F.Tagged m z.1 z.2}
  zero_mem' := Tagged.zero
  add_mem' := Tagged.add
  smul_mem' r _ hx := Tagged.smul hx r

/-- Symbol projection. -/
abbrev ink (d : Deco B) : F.tags m d →ₗ[ℚ] Symbol d :=
  (LinearMap.fst ..).comp (F.tags m d).subtype

/-- Mark projection. -/
abbrev tag (d : Deco B) : F.tags m d →ₗ[ℚ] Legs n m.E :=
  (LinearMap.snd ..).comp (F.tags m d).subtype

/-- Mark on tag tensors. -/
abbrev tensorTag (d : Deco B) : Square ℚ (F.tags m d) →ₗ[ℚ] Tens n m.E :=
  Square.mapP_rat ℝ (F.tag m d).toAddMonoidHom

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel
