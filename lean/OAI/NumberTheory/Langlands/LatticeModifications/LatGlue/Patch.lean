module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatGlue.Frames
public import OAI.NumberTheory.Langlands.GlueDual

/-!
# A lattice by patching

Using the sections for both the bundle and its dual, we now construct
a global lattice inducing each of the local frames. We use the
nondegenerate local pairings and a partition of unity to get a dual
basis.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.LatGlue
open AG _root_.WittVector Matrix

variable {k : Type} [CommRing k] {p n : ℕ} [Fact p.Prime] {A B C : CommAlgCat.{0} k}

lemma mulVec_cols {R : Type} [CommRing R] (x : Mat n R) (v : Fin n → R) :
    ∑ i, v i • x.col i = x *ᵥ v := by
  funext j
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm ..

variable {ι : Type} [Fintype ι] [ZeroCast k p] [PerfectRing A p]

lemma pairing_lat (x y : ι → G p n A)
    (h : ∑ i, x i * y i = 1) (hr : ∀ i j, ∃ d, imb d = y i * x j) :
    ∃ L : Lat p n A, L.sub = Submodule.span _
      (Set.range (fun t : ι × Fin n ↦ (x t.1).col t.2)) := by
  apply Lat.exists_of_pair _ (fun t ↦ LinearMap.proj t.2 ∘ₗ (y t.1).mulVecLin)
  · intro v
    rw [Fintype.sum_prod_type]
    change ∑ i, ∑ j, (y i *ᵥ v) j • (x i).col j = v
    simp only [mulVec_cols, mulVec_mulVec, ← sum_mulVec, h, one_mulVec]
  · rintro ⟨i,a⟩ ⟨j,b⟩
    obtain ⟨d,e⟩ := hr i j
    exact ⟨d a b, congrArg (fun m ↦ m a b) e⟩

omit [ZeroCast k p] [PerfectRing A p] in
lemma adj_pair (x y : G p n A) (d : W p n A) (e : imb d = y * x) (a : WittVector p A) :
    x * (imb (a • d.adjugate) * y) = imb ((a * d.det) • 1) := by
  have sm (a : WittVector p A) (z : W p n A) :
      imb (a • z) = algebraMap _ (Ghost p A) a • imb z :=
    Matrix.ext fun i j ↦ map_mul (algebraMap _ (Ghost p A)) a (z i j)
  rw [sm, sm, map_one, map_mul, RingHom.map_det, ← imb,
    show imb d.adjugate = (imb d).adjugate from RingHom.map_adjugate ..,
    e, smul_mul_assoc, mul_smul_comm, adjugate_mul_distrib]
  rw [mul_assoc x.adjugate, adjugate_mul, ← mul_assoc x, mul_adjugate,
    mul_smul_comm, mul_one, det_mul, mul_smul, mul_smul]

lemma pairing_partition (x y : ι → G p n A) (d : ι → ι → W p n A)
    (e : ∀ i j, imb (d i j) = y i * x j) (a : ι → WittVector p A)
    (ha : ∑ i, a i * (d i i).det = 1) :
    ∃ L : Lat p n A, L.sub = Submodule.span _
      (Set.range (fun t : ι × Fin n ↦ (x t.1).col t.2)) := by
  let b (i) := a i • (d i i).adjugate
  apply pairing_lat x (fun i ↦ imb (b i) * y i)
  · calc
      _ = ∑ i, imb ((a i * (d i i).det) • 1) :=
        Finset.sum_congr rfl fun _ _ ↦ adj_pair _ _ _ (e _ _) _
      _ = 1 := by rw [← map_sum, ← Finset.sum_smul, ha, one_smul, map_one]
  · exact fun i j ↦ ⟨b i * d i j, by rw [map_mul, e, ← mul_assoc]⟩

variable [PerfectRing k p] {s : ι → A}

omit [Fintype ι] in
lemma Cover.mat_regular (hs : Cover s) (x : G p n A)
    (h : ∀ i, ∃ y, imb y = restrict (toAway (s i)) x) : ∃ y, imb y = x := by
  choose y hy using h
  choose z hz using fun a b ↦ hs.regular (x a b) (fun i ↦
    ⟨y i a b, congrArg (fun m ↦ m a b) (hy i)⟩)
  exact ⟨of z, Matrix.ext hz⟩

lemma patch (g : Frames p n s) (hs : Cover s) (hg : Compatible g) :
    ∃ (L : Lat p n A) (x : ι → G p n A) (u : ι → Tuple p n s),
      L.sub = Submodule.span _ (Set.range (fun t : ι × Fin n ↦ (x t.1).col t.2)) ∧
      (∀ i, IsUnit (u i i)) ∧
      ∀ i j, restrict (toAway (s j)) (x i) = (g j).val * imb (u i j) := by
  choose x u hu hx using columns g hs hg
  choose y v hv hy using rows g hs hg
  have h (i j l) : imb (v i l * u j l) = restrict (toAway (s l)) (y i * x j) := by
    rw [map_mul, map_mul, hx, ← mul_assoc, hy]
  choose d e using fun i j ↦ hs.mat_regular _ (fun l ↦ ⟨_,h i j l⟩)
  obtain ⟨a,ha⟩ := hs.partition (fun i ↦ (d i i).det) (by
    intro i
    have := perfectRing_away p (s i)
    have q : res (toAway (s i)) (d i i) = v i i * u i i := by
      apply imb_injective
      rw [← restrict_imb, e, h]
    rw [RingHom.map_det, ← res, q, ← isUnit_iff_isUnit_det]
    exact (hv i).mul (hu i))
  obtain ⟨L,hL⟩ := pairing_partition x y d e a ha
  exact ⟨L,x,u,hL,hu,hx⟩

end OAI.NumberTheory.Langlands.LatticeModifications.LatGlue
