module

public import OAI.NumberTheory.Langlands.LatticeModifications.FixedInput.Incidence
public import OAI.NumberTheory.Langlands.LatticeModifications.FixedInput.Frame

/-!
# Two orders with fixed input

Incidence equation from `FixedInput.Incidence`, interpreted on field
points. Cf. §3. Let `Λ=W(k)²`. A first line K (in k²)
determines the down-step lattice Y. The second line is chosen
in Y/pY, read in the frame of `FixedInput.Frame`.

* Minus order: Λ ⊃ Y ⊂ U.
  The second line is pU/pY ⊆ Y/pY.
* Plus order: Λ ⊂ p⁻¹Y ⊃ U.
  The second line is the chosen hyperplane giving the last
  downward step, so again corresponds to pU/pY ⊆ Y/pY.

Thus in each order points on `Center` index chains. We represent
the output lattice by pU.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FixedInput

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
local notation "X₀" => X k (CommAlgCat.of k k)
local notation "C₀" => Center k (CommAlgCat.of k k)
local notation "W" => WittVector p k
local notation "Λ" => W × W

@[expose] public section

variable {k} in
abbrev first (y : X₀) : Submodule k (k × k) := K y

abbrev Frames := (y : X₀) → Frame p (first y)

variable {p k} in
def output (f : Frames p k) (c : C₀) : Submodule W Λ :=
  ((ell c).comap (f c.base).read).map (down p (first c.base)).subtype

structure Exchange : Prop where
  exists_frames : Nonempty (Frames p k)
  return_iff (f : Frames p k) (c : C₀) :
    output f c = LinearMap.ker (red p) ↔ c = (ret k).app c.base
  exchange (f : Frames p k) (c : C₀) (z : X₀) :
    Inc c z ↔ ∃ d : C₀, d.base = z ∧ output f c = output f d
  compare (f : Frames p k) (c d : C₀) :
    output f c = output f d ↔ c = d ∨ (c = (ret k).app c.base ∧ d = (ret k).app d.base)

end

variable {p k} (f : Frames p k)

/-- Here `w` already lies in the down-step lattice. -/
lemma mem_output (c : C₀) (w : down p (first c.base)) :
    w.val ∈ output f c ↔ (f c.base).read w ∈ ell c := by
  constructor
  · rintro ⟨v, hv, he⟩
    have : v = w := Subtype.ext he
    subst v; exact hv
  · exact fun h => ⟨w, h, rfl⟩

lemma output_le (c : C₀) :
    output f c ≤ down p (first c.base) := by
  rintro _ ⟨v, _, rfl⟩; exact v.property

lemma injective_output (c d : C₀) (hb : c.base = d.base) (ho : output f c = output f d) :
    c = d := by
  cases c; cases d
  cases hb
  refine congrArg (AG.Grass.Point.mk _) (QuotientPoint.ext (SetLike.ext ?_))
  rename_i y u v
  intro x
  obtain ⟨w, rfl⟩ := (f y).onto x
  calc
    _ ↔ _ := (mem_output f ⟨y, u⟩ w).symm
    _ ↔ w.val ∈ output f ⟨y, v⟩ := by rw [ho]
    _ ↔ _ := mem_output f ⟨y, v⟩ w

lemma output_ret (y : X₀) :
    output f ((ret k).app y) = LinearMap.ker (red p) := by
  have e (w : down p (first y)) : w.val ∈ output f ((ret k).app y) ↔ red p w.val = 0 := by
    refine (mem_output f ((ret k).app y) w).trans ((ell_ret y _).trans ?_)
    change ((f y).read w).2 = 0 ↔ _
    rw [← (f y).second]
    exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
  apply SetLike.ext
  intro w
  constructor
  · intro h
    exact (e ⟨w, output_le f _ h⟩).mp h
  · intro h
    have : red p w ∈ first y := by
      rw [show red p w = 0 from h]
      exact Submodule.zero_mem _
    exact (e ⟨w, this⟩).mpr h

lemma returns (c : C₀) :
    output f c = LinearMap.ker (red p) ↔ c = (ret k).app c.base := by
  rw [← output_ret f c.base]
  exact ⟨injective_output f _ _ rfl, congrArg _⟩

lemma inc (c d : C₀) (h : output f c = output f d) : Inc c d.base := by
  refine LinearMap.ext fun v => ?_
  suffices v.val.2.val ∈ K d.base from (Submodule.Quotient.mk_eq_zero _).mpr this
  obtain ⟨v, hv⟩ := v
  obtain ⟨w, rfl⟩ := (f c.base).onto v
  change ((f c.base).read w).2.val ∈ _
  rw [(f c.base).second]
  have ho := (mem_output f c w).mpr hv
  rw [h] at ho
  exact output_le f _ ho

variable (p k)

public theorem exchange [CharP k p] [PerfectRing k p] : Exchange p k where
  exists_frames := by
    refine ⟨fun y => (frame_nonempty p (first y) ?_).some⟩
    have hr : HasRank k (first y) 1 := rankK y
    obtain ⟨g, _, hg⟩ := finrank_eq_one_iff'.mp hr.finrank
    exact ⟨g, hg⟩
  return_iff := returns
  exchange f c z := by
    constructor
    · intro h
      rcases ((equations k).fields c z).mp h with rfl | hc
      · exact ⟨c, rfl, rfl⟩
      · exact ⟨(ret k).app z, rfl, ((returns f c).mpr hc).trans (output_ret f z).symm⟩
    · rintro ⟨d, rfl, h⟩; exact inc f c d h
  compare f c d := by
    rw [← returns f, ← returns f]
    constructor
    · intro h
      rcases ((equations k).fields c _).mp (inc f _ _ h) with hb | hc
      · exact .inl (injective_output f c d hb h)
      · exact .inr ⟨(returns f c).mpr hc, h.symm.trans ((returns f c).mpr hc)⟩
    · rintro (rfl | ⟨hc, hd⟩)
      · rfl
      · exact hc.trans hd.symm

end OAI.NumberTheory.Langlands.LatticeModifications.FixedInput
