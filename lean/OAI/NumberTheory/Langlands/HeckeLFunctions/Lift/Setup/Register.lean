module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Stamp
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Profile

/-!
# Brackets of order zero are exactly the units
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open CategoryTheory FundamentalCurve Sites Forms Filter Topology

variable {k : Type} [Field k] {D : Display k} {P : Type}
  (U : Setup D P) [AddCommGroup P] [Module ℝ P] [Lattice P] [U.Good]


variable [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]
variable {U} {b : Bool} {X : D.Test} {x : (U.N X)ˣ} {s : U.ord.S}

lemma stroked_twins
    (h : U.Stroked b X x) (j : U.Stroked b X (x⁻¹).val) :
    ∃ s u, U.Quill b s X (body u) ∧ U.Quill b s X (body u⁻¹) ∧ U.crest X s u = x := by
  classical
  obtain ⟨s,a,c,ha,hc,ea,ec⟩ := h.pair j
  have e : U.reel X s (a*c) = U.reel X s 1 := by rw [map_mul,ea,ec,x.mul_inv,map_one]
  obtain ⟨t,g,_,eq⟩ := (reel_eq ..).mp e
  rw [map_mul,map_one] at eq
  let A := thread (U.ord.res g X) a
  let C := thread (U.ord.res g X) c
  let u : U.LineSeq X t := fun i =>
    if h : A i * C i = 1 then ⟨A i,C i,h,(mul_comm ..).trans h⟩ else 1
  refine ⟨t,u,(ha.res g).either .one ?_,(hc.res g).either .one ?_, Units.ext ?_⟩
  · intro i
    unfold body u
    split <;> [exact .inl rfl; exact .inr rfl]
  · intro i
    rw [body,Pi.inv_apply]
    unfold u
    split <;> [exact .inl rfl; exact .inr rfl]
  · change U.reel X t (body u) = _
    rw [← ea, ← reel_res g]
    refine reel_tail (eq.mono fun i hi => ?_)
    unfold body u
    rw [dite_eq_left (show A i * C i = 1 from hi)]


variable [Points k] [HaveOmega k] [IsSite D]

lemma stroked_bracket_zero (h : U.Stroked b X x) (j : U.Stroked b X (x⁻¹).val) :
    U.Bracket b X 0 x := by
  obtain ⟨s,u,r,t,rfl⟩ := stroked_twins h j
  have l := logU_clipped r.height t.height
  have e := Equation.pack r.order (by rw [neg_zero]; exact t.order) l.ok
  have g : U.Seal X 0 (U.crest X s u) (U.watermark X s u) := ⟨_,_,e,rfl,rfl⟩
  exact ⟨_,g.stamp fun b => U.tight.lifted_zero.mpr
    ⟨g.presented.lifted, (U.star.on X).neg_mem (l.star b)⟩⟩

lemma Seal.zero_stroked {d} (g : U.Seal X 0 x d) (h : b = true → U.red.Lifted 0 0 d) :
    U.Stroked b X x := by
  obtain ⟨s,u,r,rfl,rfl⟩ := g
  refine ⟨s,body u,⟨r.forward,paidNib_body ⟨r.ok, fun t => ?_⟩⟩,rfl⟩
  exact (U.star.on X).neg_mem_iff.mp (U.tight.lifted_zero.mp (h t)).2

lemma Bracket.zero_letter (h : U.Bracket b X 0 x) : U.Letter b X x :=
  h.elim fun _ j => j.seals.mono fun _ f g => g.zero_stroked (j.pull f).reduced


/-- Proposition cart:equations, unit criterion. -/
theorem bracket_zero :
    U.Bracket b X 0 x ↔ U.Letter b X x ∧ U.Letter b X (x⁻¹).val := by
  refine ⟨fun h => ⟨h.zero_letter,(show U.Bracket b X 0 x⁻¹ from neg_zero (G:=P) ▸ h.inv).zero_letter⟩,
    fun ⟨h,j⟩ => Bracket.descend ((Locally.and h j).mono fun _ _ z =>
      stroked_bracket_zero z.1 z.2)⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
