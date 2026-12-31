module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drop.Roots.Canvas
public import OAI.NumberTheory.Langlands.LatticeModifications.IncSpace

/-!
# The family and the seed
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Drop.Roots

open AG Function
variable {p : ℕ} [Fact p.Prime]
variable {n : ℕ}
variable {d : ℕ}
variable {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
open _root_.CategoryTheory Space _root_.OAI.NumberTheory.Langlands.Witt Witness
local notation "CC" => CommAlgCat.of k
variable {X Y : Space k}

variable (p n d X Y) in
structure Family where
  f : Y ⟶ X
  L : Y ⟶ lat p k n
  box : lat.Box d L
  eq : pb.fst f f ≫ L = pb.snd f f ≫ L
  surj : Surjective (ptMap f)
  uc : UniversallyClosed f

variable {A : CommAlgCat.{0} k}
variable {B : CommAlgCat.{0} k}
variable {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
variable (F : Family p n d X Y)

def seen [PerfectRing A p] (y : Y A) := lat.lattice (F.L.app y)

lemma seen_map [PerfectRing A p] [PerfectRing B p] (y : Y A) (φ : A ⟶ B) :
    (seen F y).map φ.hom.toRingHom = seen F (Y.map φ y) := by
  rw [seen,seen,lat.map_lattice,F.L.naturality]

lemma seen_eq [PerfectRing A p] (y y' : Y A) (e : F.f.app y = F.f.app y') :
    seen F y = seen F y' :=
  congrArg lat.lattice (congrArg (·.app ⟨(y,y'),e⟩) F.eq)

abbrev Index (n d : ℕ) := Option (Fin n × Fin d)

variable (p n d k) in
/-- Constant (base-field) data for root finding. -/
structure Seed where
  v : Fin d → Vec p n k
  E : Mat p n k

section
omit [ZeroCast k p] [PerfectRing k p]
variable (s : Seed p n d k)

def testVec (A : CommAlgCat.{0} k) : Fin d → Vec p n A :=
  Witness.map (algebraMap k A) ∘ s.v

def orig (A : CommAlgCat.{0} k) : Mat p n A := mm (algebraMap k A) s.E

/-- Explicit homogeneous matrix. -/
def step (A : CommAlgCat.{0} k) (v : Index n d → A) : Mat p n A :=
  Matrix.of fun i j =>
    (WittVector.teichmuller p (v none) • (orig s A).col j -
      mix (testVec s A) (fun m => v (some (j,m)))) i

lemma col_step (v : Index n d → A) (j) :
    (step s A v).col j =
    WittVector.teichmuller p (v none) • (orig s A).col j -
      mix (testVec s A) (fun m => v (some (j,m))) := rfl

lemma scale_step (v : Index n d → A) (r : A) (j) :
    (step s A (r • v)).col j =
      WittVector.teichmuller p r • (step s A v).col j := by
  simp only [col_step,Pi.smul_apply,smul_eq_mul,map_mul,mix,mul_smul,smul_sub,Finset.smul_sum]

lemma mm_step (φ : A ⟶ B) (v : Index n d → A) :
    mm φ.hom.toRingHom (step s A v) = step s B (fun i => φ (v i)) := by
  have e (x : WittVector p k) :
      WittVector.map φ.hom.toRingHom (WittVector.map (algebraMap k A) x) =
        WittVector.map (algebraMap k B) x := by
    ext; exact φ.hom.commutes _
  ext i j : 1
  change WittVector.map φ.hom.toRingHom ((step s A v).col j i) = (step s B (fun i => φ (v i))).col j i
  simp only [col_step,orig,mix,testVec,Pi.sub_apply,Pi.smul_apply,
    Finset.sum_apply,map_sub,map_sum,smul_eq_mul,map_mul,WittVector.map_teichmuller,
    col_mm,Witness.map,comp_apply,e]
  rfl

end

variable (s : Seed p n d k)

def Sol [PerfectRing A p] (y : Y A) (v : Index n d → A) : Prop :=
  ∀ i, In (seen F y) ((step s A v).col i)

lemma in_ideal [PerfectRing A p] (y : Y A) (v : Vec p n A) :
    ∃ I : Ideal A, ∀ {B : CommAlgCat.{0} k} [PerfectRing B p] (φ : A ⟶ B),
      In (seen F (Y.map φ y)) (Witness.map φ.hom.toRingHom v) ↔ I ≤ RingHom.ker φ.hom.toRingHom := by
  have h := (Lat.shrink_le (d:ℤ) _ (seen F y)).mp (F.box.above y)
  have std : algebraMap _ _ ∘ v ∈ (Lat.std p n A).sub := Lat.mem_std.mpr fun _ => ⟨_,rfl⟩
  obtain ⟨I,e⟩ := Lat.mem_ideal (h _ std)
  refine ⟨I, fun {B} _ φ => ?_⟩
  rw [← e,seen_map,In,
    show Lat.mapVec φ.hom.toRingHom (algebraMap _ _ ∘ v) =
      algebraMap _ _ ∘ Witness.map φ.hom.toRingHom v from funext fun _ => Ghost.map_witt _ _]

lemma sol_ideal [PerfectRing A p] (y : Y A) (v : Index n d → A) :
    ∃ I : Ideal A, ∀ {B : CommAlgCat.{0} k} [PerfectRing B p] (φ : A ⟶ B),
      Sol F s (Y.map φ y) (fun i => φ (v i)) ↔ I ≤ RingHom.ker φ.hom.toRingHom := by
  choose J e using fun i => in_ideal F y ((step s A v).col i)
  refine ⟨⨆ i, J i, fun φ => ?_⟩
  simp only [Sol,← mm_step,col_mm,e,iSup_le_iff]

lemma sol_field [PerfectRing A p] [PerfectRing B p]
    (y : Y A) (v : Index n d → A) (φ : A ⟶ B) (h : Injective φ.hom.toRingHom) :
    Sol F s (Y.map φ y) (fun i => φ (v i)) ↔ Sol F s y v := by
  obtain ⟨I,e⟩ := sol_ideal F s y v
  have eq := e (𝟙 _)
  rw [Y.map_id, (RingHom.injective_iff_ker_eq_bot _).mp (fun _ _ => id)] at eq
  rw [e, (RingHom.injective_iff_ker_eq_bot _).mp h]
  exact eq.symm

lemma sol_scale [PerfectRing A p]
    (y : Y A) (v : Index n d → A) (r : Aˣ) :
    Sol F s y ((r:A) • v) ↔ Sol F s y v := by
  unfold Sol In
  refine forall_congr' fun j => ?_
  rw [scale_step]
  have e (a : WittVector p A) (x : Vec p n A) :
      algebraMap _ (Ghost p A) ∘ (a • x) = a • (algebraMap _ _ ∘ x) :=
    funext fun _ => (map_mul ..).trans (Algebra.smul_def ..).symm
  rw [e,Submodule.smul_mem_iff_of_isUnit _ (r.isUnit.map (WittVector.teichmuller p))]

end OAI.NumberTheory.Langlands.LatticeModifications.Drop.Roots
