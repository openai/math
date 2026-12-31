module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatGauge
public import OAI.NumberTheory.Langlands.LatticeModifications.LatStandard
import OAI.NumberTheory.Langlands.IsBCExact
import OAI.NumberTheory.Langlands.SpanMap

/-!
# Block-diagonal lattice

This generalizes the construction in `Diagonals`, packing higher-rank
(strips-of-columns) lattices simultaneously.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lat
open AG _root_.OAI.NumberTheory.Langlands.Witt

private lemma pi_rank {R : Type} [CommRing R] {I : Type} [Fintype I]
    {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {n : I → ℕ} (h : ∀ i, HasRank R (M i) (n i)) :
    HasRank R (∀ i, M i) (∑ i, n i) := by
  have aux (m : ℕ) {N : Fin m → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
      {d : Fin m → ℕ} (hn : ∀ i, HasRank R (N i) (d i)) :
      HasRank R (∀ i, N i) (∑ i, d i) := by
    induction m with
    | zero =>
      simpa using (HasRank.pi R (Fin 0)).equiv (N := ∀ i, N i) (.ofSubsingleton ..)
    | succ m ih =>
      rw [Fin.sum_univ_succ]
      exact ((hn 0).prod (ih fun i => hn i.succ)).equiv (Fin.consLinearEquiv R N)
  let e := Fintype.equivFin I
  rw [← Equiv.sum_comp e.symm]
  exact (aux _ (fun i => h (e.symm i))).equiv (LinearEquiv.piCongrLeft' R M e).symm

private lemma bc_post {R S : Type} [CommRing R] [CommRing S]
    {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module S N] [Module S P] {σ : R →+* S}
    {f : M →ₛₗ[σ] N} (e : N ≃ₗ[S] P) (h : IsBC (e.toLinearMap.comp f)) : IsBC f := by
  have he : f = e.symm.toLinearMap.comp (e.toLinearMap.comp f) :=
    LinearMap.ext fun _ => (e.symm_apply_apply _).symm
  rw [he]
  exact (IsBC.equiv _).comp h

/-- A partition of columns into bins. -/
structure Bins {I : Type} (n : I → ℕ) (m : ℕ) where
  col : (Σ i, Fin (n i)) ≃ Fin m

namespace Bins

variable {p : ℕ} [Fact p.Prime] {A B : Type} [CommRing A] [CommRing B]
    {I : Type} {n : I → ℕ} {m : ℕ} (r : Bins n m)

def chop : Vec p m A ≃ₗ[Ghost p A] (∀ i, Vec p (n i) A) where
  toFun v i j := v (r.col ⟨i, j⟩)
  invFun v j := (fun t => v t.1 t.2) (r.col.symm j)
  left_inv v := funext fun _ => congrArg v (r.col.apply_symm_apply _)
  right_inv v := funext fun _ => funext fun _ =>
    congrArg (fun t => v t.1 t.2) (r.col.symm_apply_apply _)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (L : ∀ i, Lat p (n i) A)

def sub : Sub p m A where
  carrier := {v | ∀ i, r.chop v i ∈ (L i).sub}
  zero_mem' i := (L i).sub.zero_mem
  add_mem' h h' i := (L i).sub.add_mem (h i) (h' i)
  smul_mem' a _ h i := (L i).sub.smul_mem a (h i)

def split : r.sub L ≃ₗ[WittVector p A] (∀ i, (L i).sub) :=
  let f : r.sub L →ₗ[WittVector p A] (∀ i, (L i).sub) := {
    toFun v i := ⟨_, v.property i⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  LinearEquiv.ofBijective f ⟨fun _ _ e => Subtype.ext (r.chop.injective
    (congrArg (fun z => fun i => (z i).val) e)), by
      intro v
      obtain ⟨w, hw⟩ := r.chop.surjective (fun i => (v i).val)
      exact ⟨⟨w, fun i => by rw [hw]; exact (v i).property⟩,
        funext fun i => Subtype.ext (congrFun hw i)⟩⟩

variable [Fintype I]

def fill : Lat p m A where
  sub := r.sub L
  rank := by
    have e : ∑ i, n i = m := by simpa using Fintype.card_congr r.col
    exact (e ▸ pi_rank (fun i => (L i).rank) : HasRank _ (∀ i, (L i).sub) m).equiv
      (r.split L).symm
  isBC := by exact bc_post r.chop ((IsBC.piMap (fun i => (L i).isBC)).comp (IsBC.equiv (r.split L)))

lemma mem_fill (v : Vec p m A) : v ∈ (r.fill L).sub ↔ ∀ i, r.chop v i ∈ (L i).sub := Iff.rfl

lemma map_fill [ZeroCast B p] [PerfectRing B p] (f : A →+* B) :
    map f (r.fill L) = r.fill (fun i => map f (L i)) := by
  apply Lat.ext
  rw [map_sub]
  refine IsBC.spanMap_eq (fun v h i => (baseMap f (L i) ⟨_, h i⟩).property) ?_
  exact bc_post (r.split _) ((IsBC.piMap (fun i => isBC_baseMap f (L i))).comp
    (IsBC.equiv (r.split L)))

lemma fill_mono {L M : ∀ i, Lat p (n i) A} (h : ∀ i, L i ≤ M i) :
    r.fill L ≤ r.fill M := fun _ hv i => h i (hv i)

variable [ZeroCast A p] [PerfectRing A p]

lemma shrink_fill (d : ℤ) :
    shrinkBy d (r.fill L) = r.fill (fun i => shrinkBy d (L i)) := by
  apply Lat.ext
  ext v
  rw [mem_shrink, mem_fill, mem_fill]
  exact forall_congr' fun _ => (mem_shrink ..).symm

lemma within_fill {L M : ∀ i, Lat p (n i) A} {d : ℕ}
    (h : ∀ i, Within d (L i) (M i)) :
    Within d (r.fill L) (r.fill M) := by
  constructor
  · rw [shrink_fill]
    exact r.fill_mono fun i => (h i).1
  · rw [shrink_fill]
    exact r.fill_mono fun i => (h i).2

lemma fill_std :
    r.fill (fun i => std p (n i) A) = std p m A := by
  apply Lat.ext
  ext v
  simp only [mem_fill, mem_std]
  refine ⟨fun h l => ?_, fun h i j => h _⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := r.col.surjective l
  exact h i j

lemma gauge_fill (g : MatUnit m (Ghost p A)) (f : ∀ i, MatUnit (n i) (Ghost p A))
    (h : ∀ v i, r.chop (MatUnit.aut g v) i = MatUnit.aut (f i) (r.chop v i)) :
    gauge g (r.fill L) = r.fill (fun i => gauge (f i) (L i)) := by
  have sym v i : r.chop ((MatUnit.aut g).symm v) i = (MatUnit.aut (f i)).symm (r.chop v i) := by
    apply (MatUnit.aut (f i)).injective
    rw [← h, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  apply Lat.ext
  ext v
  simp only [gauge, mem_fill, mem_transport_iff, sym]

end Bins
end OAI.NumberTheory.Langlands.LatticeModifications.Lat
