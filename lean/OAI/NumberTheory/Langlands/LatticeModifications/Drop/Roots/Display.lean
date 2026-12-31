module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drop.Roots.Panels
import OAI.NumberTheory.Langlands.LatticeModifications.Drop.Membership

/-!
# Displaying the lattice explicitly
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
variable (F : Family p n d X Y)
variable {A : CommAlgCat.{0} k}
variable {B : CommAlgCat.{0} k}
variable {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]

def Display (a : Spec A ⟶ X) (M : Mat p n A) : Prop :=
  ∀ {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
    [IsAlgClosed K] (r : A ⟶ CC K) (y : Y (CC K)),
    F.f.app y = a.app r → Shows (mm r.hom.toRingHom M) (seen F y)

variable {F} {a : Spec A ⟶ X} {M : Mat p n A}

lemma Display.det [PerfectRing A p] (h : Display F a M) :
    Associated M.det ((p : WittVector p A)^d) := by
  apply associated_of_coeff
  · intro i hi
    apply by_prime F a
    intro K _ _ _ _ _ r y e
    simpa only [coeff_mm] using! ((h r y e).coeff (F.box.colength K y)).1 i hi
  · by_contra nu
    obtain ⟨q,m,le⟩ := Ideal.exists_le_maximal _ (mt Ideal.span_singleton_eq_top.mp nu)
    obtain ⟨K,_,_,_,_,_,r,y,e,ker⟩ := high F a q m.isPrime
    apply ((h r y e).coeff (F.box.colength K y)).2
    rw [coeff_mm]
    exact (ker _).mp (le (Ideal.mem_span_singleton_self _))

lemma Display.pull (h : Display F a M) (i : A ⟶ B) :
    Display F (Spec.map i ≫ a) (mm i.hom.toRingHom M) :=
  fun r y e => h (i ≫ r) y e

lemma Display.same [PerfectRing A p] (h : Display F a M)
    {N} (t : Display F a N) (v) (hv : ∃ w, N.mulVec w = v) :
    ∃ w, M.mulVec w = v := by
  change Belongs M (RingHom.id A) (go (RingHom.id A) v)
  apply (belongs_test M h.det _ _).mpr
  intro i j hj
  apply by_prime F a
  intro K _ _ _ _ _ r y e
  refine (belongs_test M h.det v r.hom.toRingHom).mp ?_ i j hj
  apply ((h r y e).mem _).mp
  apply ((t r y e).mem _).mpr
  obtain ⟨w,rfl⟩ := hv
  exact ⟨_, (go_mulVec _ _ w).symm⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma Display.form [PerfectRing B p] {i : A ⟶ B}
    {N : Mat p n B} (h : Display F (Spec.map i ≫ a) N) :
    letI := i.hom.toRingHom.toAlgebra
    Form A d N := by
  let := i.hom.toRingHom.toAlgebra
  refine ⟨h.det, ?_⟩
  intro K _ _ f g e v hv
  let := (f.comp (algebraMap k B)).toAlgebra
  let f' : B ⟶ CC K := CommAlgCat.ofHom ({f with commutes' := fun _ => rfl} : B →ₐ[k] K)
  have eq (x : A) : f (i.hom x) = g (i.hom x) := DFunLike.congr_fun e x
  let g' : B ⟶ CC K := CommAlgCat.ofHom ({g with
    commutes' := fun c => by
      change g (algebraMap k B _) = f (algebraMap k B _)
      rw [← i.hom.commutes, eq]
  } : B →ₐ[k] K)
  have ee : i ≫ f' = i ≫ g' := by ext x; exact eq x
  have e' : Spec.map f' ≫ Spec.map i ≫ a = Spec.map g' ≫ Spec.map i ≫ a := by
    apply ext_spec; simp [ee]
  have hf : Display F _ _ := h.pull f'
  rw [e'] at hf
  have := ZeroCast.algebra k K p
  have := perfect_geo (p := p) K
  exact Display.same (h.pull g') hf v hv

open ProjSpace QC
local notation "I" => Index n d
local notation "P" => ProjSpace X I
local notation "O" => O1 X I
local notation "o" => (none : Index n d)
local notation "U" => ProjSpace.Chart X o
local notation "j₀" => chart X o
variable {i : A ⟶ B} {v : ProjSpace.Chart X (none : Index n d) B}
variable {s : Seed p n d k} {S : Set (ProjSpace X (Index n d)).Pt}

lemma Over.display (h : Over p S a i v) (hs : Screen F s S)
    (ha : ∀ x, ptMap a x ∈ clearSky s S) :
    Display F (Spec.map i ≫ a) (probe s v) := by
  intro K _ _ _ _ _ r y e
  rw [← probe_map]
  have eu : F.f.app y = ((U).map r v).1 := by
    change _ = X.map r v.1
    erw [h.base, ← a.naturality]
    exact e
  refine shows_of_coeff ?_ (F.box.colength K y)
    ((window_solution hs y _ eu).mp (h.inPt r))
  apply (mem_window ..).mp
  refine clear_mem s (h.inPt r) ?_
  rw [ptMap_point]
  change point ((U).map r v).1 ⊥ ∈ _
  erw [← eu,e,← ptMap_point,ptMap_comp]
  exact ha _

end OAI.NumberTheory.Langlands.LatticeModifications.Drop.Roots
