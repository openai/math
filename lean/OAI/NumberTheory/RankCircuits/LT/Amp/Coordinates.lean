module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Group

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.GL

open Filter Topology
open XL.Auto GL2
variable {R : Type*} [CommRing R]

/-- Reciprocal determinant, as ring element. -/
def invdet (x : GL2 R) : R := ((det x)⁻¹ : Rˣ)

lemma invdet_eq (x : GL2 R) : invdet x = ↑((det x)⁻¹ : Rˣ) := rfl

lemma det_invdet (x : GL2 R) : (x.a * x.d - x.b * x.c) * invdet x = 1 :=
  Units.mul_inv (det x)

@[simp] lemma invdet_mul (x y : GL2 R) : invdet (x*y) = invdet x * invdet y := by
  simp [invdet, mul_comm]

@[simp] lemma invdet_one : invdet (1 : GL2 R) = 1 := by simp [invdet]
@[simp] lemma invdet_inv (x : GL2 R) : invdet x⁻¹ = det x := by simp [invdet]

@[simp] lemma invdet_map {S : Type*} [CommRing S] (f : R →+* S) (x : GL2 R) :
    invdet (GL2.map f x) = f (invdet x) := by
  simp [invdet, ← map_inv]

def coords (x : GL2 R) := (x.a,x.b,x.c,x.d,invdet x)

lemma exists_coords (a b c d i : R) (h : (a*d-b*c)*i = 1) :
    ∃ x, coords x = (a,b,c,d,i) := by
  let x : GL2 R := ⟨a,b,c,d,⟨⟨_,i,h,(mul_comm ..).trans h⟩,rfl⟩⟩
  have : invdet x = i := Units.inv_eq_of_mul_eq_one_right h
  exact ⟨x,by rw [coords, this]⟩

lemma range_coords :
    Set.range (coords (R := R)) =
    {z | (z.1*z.2.2.2.1-z.2.1*z.2.2.1)*z.2.2.2.2 = 1} := by
  ext ⟨a,b,c,d,i⟩
  refine ⟨?_, exists_coords a b c d i⟩
  rintro ⟨x,h⟩
  rw [← h]
  exact det_invdet x

lemma injective_coords : Function.Injective (coords (R := R)) := by
  intro x y e
  simp only [coords, Prod.mk.injEq] at e
  exact GL2.ext e.1 e.2.1 e.2.2.1 e.2.2.2.1

variable [TopologicalSpace R] [IsTopologicalRing R]

@[fun_prop] lemma continuous_invdet : Continuous (invdet (R := R)) :=
  Units.continuous_val.comp continuous_det.inv

@[fun_prop] lemma continuous_coords : Continuous (coords (R := R)) := by unfold coords; fun_prop

lemma embedding_coords : IsEmbedding (coords (R := R)) := by
  let f := coords (R := R)
  let g := Set.rangeFactorization f
  let v : Set.range f → GL2 R := fun z => z.property.choose
  have w (z : Set.range f) : f (v z) = z := z.property.choose_spec
  have wv : Continuous (fun z => coords (v z)) := by
    simp_rw [show coords = f from rfl, w]
    fun_prop
  simp only [coords, continuous_prodMk] at wv
  obtain ⟨a,b,c,d,i⟩ := wv
  have cv : Continuous v := by
    apply continuous_of_entries a b c d <;> simp only [inv_a, inv_b, inv_c, inv_d, ← invdet_eq]
    · exact i.mul d
    · exact i.mul b.neg
    · exact i.mul c.neg
    · exact i.mul a
  have : IsEmbedding g := .of_leftInverse (fun x => injective_coords (w (g x))) cv
    (continuous_coords.subtype_mk _)
  exact IsEmbedding.subtypeVal.comp this

lemma closedEmbedding_coords [T2Space R] : IsClosedEmbedding (coords (R := R)) := by
  refine ⟨embedding_coords, ?_⟩
  rw [range_coords]
  exact isClosed_eq (by fun_prop) continuous_const

lemma tendsto {ι : Type*} {l : Filter ι} {f : ι → GL2 R} {x : GL2 R} :
    Tendsto f l (𝓝 x) ↔
    Tendsto (fun i => (f i).a) l (𝓝 x.a) ∧
    Tendsto (fun i => (f i).b) l (𝓝 x.b) ∧
    Tendsto (fun i => (f i).c) l (𝓝 x.c) ∧
    Tendsto (fun i => (f i).d) l (𝓝 x.d) ∧
    Tendsto (fun i => invdet (f i)) l (𝓝 (invdet x)) := by
  rw [embedding_coords.tendsto_nhds_iff]
  simp only [Function.comp_def, coords, nhds_prod_eq, tendsto_prod_iff']

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] {f : R →+* S}

omit [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace S] [IsTopologicalRing S] in
lemma coords_comp_map :
    coords ∘ GL2.map f = Prod.map f (Prod.map f (Prod.map f (Prod.map f f))) ∘ coords := by
  ext; all_goals simp [coords]

lemma embedding_map (h : IsEmbedding f) : IsEmbedding (GL2.map f) := by
  apply IsEmbedding.of_comp (GL2.continuous_map h.continuous) continuous_coords
  rw [coords_comp_map]
  exact (h.prodMap (h.prodMap (h.prodMap (h.prodMap h)))).comp embedding_coords

lemma closedEmbedding_map [T2Space R] (h : IsClosedEmbedding f) :
    IsClosedEmbedding (GL2.map f) := by
  apply IsClosedEmbedding.of_comp embedding_coords
  rw [coords_comp_map]
  exact (h.prodMap (h.prodMap (h.prodMap (h.prodMap h)))).comp closedEmbedding_coords

end OAI.NumberTheory.RankCircuits.LT.GL
