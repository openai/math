module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Map
import OAI.LinearAlgebra.Langlands.PointedCone.ConeOpen

/-! # Sheltered slabs -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter

open LinearAlgebra.Langlands
open AG Lab Collapse Filter Topology

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ] (Q : Counter S σ)

def Shelter (d : Q.E) (x : Q.ι → ℝ) : Prop :=
  ∃ y, Q.H y ∈ Q.M.special.gd.positive ∧ Q.desk.trivialOn d (x-y)

def Protected (x : Q.ι → ℝ) (d : Q.E) : Prop :=
  Q.Shelter d x ∧ Q.Shelter d (x + Q.desk.v d)

lemma open_shelter (d) : IsOpen {x | Q.Shelter d x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨y,p,e⟩
  have h := (PointedCone.open_algInterior Q.H).mem_nhds p
  have t : Tendsto (fun z => z - (x-y)) (𝓝 x) (𝓝 y) :=
    by simpa using! (continuous_id.sub continuous_const (g := fun _ => x-y)).tendsto x
  refine mem_of_superset (t h) fun z hz => ⟨_,hz,?_⟩
  simpa using e

lemma open_protected (d) : IsOpen {x | Q.Protected x d} :=
  (Q.open_shelter d).inter ((Q.open_shelter d).preimage (continuous_id.add continuous_const))


lemma shelter_translate {x} (p : Q.H x ∈ Q.M.special.gd.positive)
    {d y} (e : Q.desk.trivialOn d y) (t : ℝ) : Q.Shelter d (x + t • y) := by
  refine ⟨x,p,?_⟩
  rw [desk_trivial] at e ⊢
  rw [add_sub_cancel_left,map_smul]
  intro _ _ _ a h k
  rw [map_smul,e a h k,smul_zero]

lemma shelter_of_pos {x} (p : Q.H x ∈ Q.M.special.gd.positive) (d) : Q.Shelter d x := by
  refine ⟨x,p,?_⟩
  rw [sub_self,desk_trivial,map_zero]
  exact fun _ _ _ _ _ _ => map_zero _

lemma protected_of_pos {x} (p : Q.H x ∈ Q.M.special.gd.positive) {d}
    (q : Q.H (x + Q.desk.v d) ∈ Q.M.special.gd.positive) : Q.Protected x d :=
  ⟨Q.shelter_of_pos p _,Q.shelter_of_pos q _⟩

variable {Q}

lemma Shelter.mono (h : Q.Healthy) {x d} (p : Q.Shelter d x) {e} (k : Dom e d) :
    Q.Shelter e x := by
  obtain ⟨y,g,t⟩ := p
  exact ⟨y,g,fun _ _ _ a b c => t a b (fun z =>
    (Q.costs.dom h.good.toRegular h.rows.some _ _).mp k (c z))⟩



omit [Finite σ] in
lemma dom_fraction (d : Q.E) (q : ℚ≥0) : Dom (q • d) d := by
  obtain ⟨n,h⟩ := exists_nat_ge q
  exact ⟨n,(n-q) • d,by rw [← add_smul,add_tsub_cancel_of_le h,Nat.cast_smul_eq_nsmul]⟩

lemma v_fraction (d : Q.E) (q : ℚ≥0) :
    Q.desk.v (q • d) = (q:ℝ) • Q.desk.v d := by
  rw [v_apply,v_apply,map_nnrat_smul,map_nnrat_smul,NNRat.cast_smul_eq_nnqsmul]


/-- Every sufficiently short slab is protected, uniformly near
a sheltered label. -/
lemma Shelter.protected (h : Q.Healthy) {d x} (p : Q.Shelter d x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ y in 𝓝 x, ∀ q : ℚ≥0, (q:ℝ) < δ →
      Q.Protected y (q • d) := by
  have a := (Q.open_shelter d).mem_nhds p
  have b : Tendsto (fun z : (_ × ℝ) => z.1 + z.2 • Q.desk.v d)
      ((𝓝 x) ×ˢ (𝓝 0)) (𝓝 x) := by
    rw [← nhds_prod_eq]
    have c : Continuous (fun z : (_ × ℝ) => z.1 + z.2 • Q.desk.v d) := by fun_prop
    simpa using c.tendsto (x,(0:ℝ))
  obtain ⟨U,u,V,v,k⟩ := mem_prod_iff.mp (b a)
  obtain ⟨δ,g,e⟩ := Metric.mem_nhds_iff.mp v
  refine ⟨δ,g,?_⟩
  filter_upwards [a,u] with y ya yu q hq
  constructor
  · exact mono h ya (dom_fraction ..)
  · rw [v_fraction]
    have hv : (q:ℝ) ∈ V := e (by simpa [Real.dist_eq, abs_of_nonneg] using hq)
    exact mono h (k (a:=(y,(q:ℝ))) ⟨yu,hv⟩) (dom_fraction ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
