module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel.Tags
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Shift.IsMarked.MarkCompare

/-! # Tagging under substitution -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel

open CategoryTheory Forms Filter Topology HeckeLFunctions

variable {k : Type} [Field k] [Points k]
  {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
  {B : CommAlgCat.{0} k}

variable {n' : ℕ} {L : Kit k} {c : Bunch L.G.Z n'} {C : CommAlgCat.{0} k}
variable {F : Panel K b B} {G : Panel L c C}
variable {m : Marking K b} {m' : Marking L c}
variable {r : Shift K L b c} {g : B ⟶ C} {d : Deco B} {d' : Deco C}

theorem Maps.cutPoint (h : F.Maps G r g) (p : K.Raw b) :
    Phi.map g (F.cutPoint p) = G.cutPoint (r.pullRaw p) := by
  change Phi.map g (Phi.map F.cut (K.total b p)) = Phi.map G.cut _
  rw [r.total_pullRaw, ← Phi.map_comp, ← Phi.map_comp, h]

theorem Tagged.vector_map (hm : r.IsMarked m m')
    (h : F.Maps G r g) (hg : d.Hom d' g)
    {v : K.V n} {x : Symbol d} (hx : F.Tagged m x (m.vector v)) :
    G.Tagged m' (Symbol.map hg x) (m'.vector (r.pullV v)) := by
  obtain ⟨p,hp,ht⟩ := hx
  refine ⟨fun j => r.pullRaw (p j), fun j => by rw [← h.cutPoint, hp, Symbol.map_apply], ?_⟩
  rw [tendsto_iff_dist_tendsto_zero] at ht ⊢
  have hu := (ht.pow 2).const_mul (K.weight r.z)
  rw [zero_pow (by decide), mul_zero] at hu
  have hs := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => sq_nonneg _) (fun j => hm.dist_sq_le (p j) v)
  simpa using hs.sqrt

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel
