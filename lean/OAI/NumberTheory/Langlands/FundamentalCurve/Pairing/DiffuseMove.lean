module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Pencil
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Place.PlaceOps

/-! # Two copies of a diffuse element -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open Shadow
variable {k : Type} [Field k] {W : Type} {P : Pool W} {d : Model k P}
  {I : Finset P.I} {x : d.R}

theorem diffuse_diff (h : d.Diffuse I x) (p q : P.Move)
    (hd : Disjoint (I.map p.emb) (I.map q.emb)) :
    IsUnit (d.move p x - d.move q x) := by
  obtain ⟨e,he⟩ := Place.approximate p I
  let r := e⁻¹.val * q
  have eqn : e.val * r = q := by simp [r]
  have hr : Disjoint I (I.map r.emb) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi'
    rw [Finset.disjoint_left] at hd
    apply hd (a := p (r j))
    · exact Finset.mem_map.mpr ⟨_,hi,rfl⟩
    · refine Finset.mem_map.mpr ⟨j,hj,?_⟩
      change q j = _
      rw [← he (r j) hi]
      change q j = (e.val * r) j
      rw [eqn]
  have hu := (h.diff r hr).map (d.move e.val)
  rw [map_sub, ← d.move_mul, eqn, d.move_congr h.mem he] at hu
  exact hu

theorem diffuse_move (h : d.Diffuse I x) (p : P.Move) :
    d.Diffuse (I.map p.emb) (d.move p x) where
  mem := d.move_mem p h.mem
  diff q hd := by
    rw [← d.move_mul]
    exact diffuse_diff h _ _ (by rwa [Finset.map_map] at hd)

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
