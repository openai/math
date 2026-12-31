module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drop.Roots.Dawn
public import OAI.NumberTheory.Langlands.AG.Rule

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

variable [PerfectRing A p]

structure Right (x : X A) (L : Lat p n A) : Prop where
  below : L ≤ Lat.std ..
  above : shrinkBy (d:ℤ) (Lat.std ..) ≤ L
  eq : ∀ {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
    [IsAlgClosed K] (φ : A ⟶ CC K) (y : Y (CC K)), F.f.app y = X.map φ x →
    L.map φ.hom.toRingHom = seen F y

variable {F} {x : X A} {L N : Lat p n A}

lemma Right.map (h : Right F x L) [PerfectRing B p] (φ : A ⟶ B) :
    Right F (X.map φ x) (L.map φ.hom.toRingHom) where
  below := by
    simpa only [Lat.map_std] using (Lat.shrinkHom_map φ.hom.toRingHom).mono h.below
  above := by
    simpa only [Lat.map_std, Lat.map_shrink] using (Lat.shrinkHom_map φ.hom.toRingHom).mono h.above
  eq r y e := by
    rw [← Lat.map_comp]
    exact h.eq (φ ≫ r) y (e.trans (X.map_comp ..).symm)

lemma Right.le (h : Right F x L) (t : Right F x N) : L ≤ N := by
  obtain ⟨I,w⟩ := Lat.le_ideal ((shrinkBy_mono _ h.below).trans t.above)
  rw [← Lat.map_id L,← Lat.map_id N,w]
  intro a ha
  apply by_prime F (ofPoint x)
  intro K _ _ _ _ _ r y e
  have eq := (h.eq r y e).trans (t.eq r y e).symm
  exact (w _).mp eq.le ha

lemma seen_right (F : Family p n d X Y) (y : Y A) :
    Right F (F.f.app y) (seen F y) where
  below := F.box.below y
  above := F.box.above y
  eq r z e := by
    refine (seen_map F y r).trans ?_
    exact seen_eq F _ _ ((F.f.naturality ..).trans e.symm)

variable (F)

def rule : PerfectRule p X (lat p k n) :=
  fun x l => Right F x (lat.lattice l)

section
open TopologicalSpace
variable [Witness.API p] [RootProjective k] [IsAlgClosed k]
variable [IsScheme X] [PerfectLocal p X] [NoetherianSpace X.Pt]

set_option backward.isDefEq.respectTransparency.types false in
lemma valid (hk : ∀ x : X.Pt, ∃ y : Y (CC k), x ⤳ point (F.f.app y) ⊥) :
    PerfectRule.Valid (p := p) (rule F) where
  map φ _ _ h := by
    unfold rule
    rw [← lat.map_lattice]
    exact Right.map h φ
  uniq {A} _ {x l m} h t := by
    rw [← lat.pt_lattice l, ← lat.pt_lattice m, le_antisymm (Right.le h t) (Right.le t h)]
  domain x q := by
    obtain ⟨y,e⟩ := hk (point x q)
    obtain ⟨A, _, a, M, d, o, r⟩ := dawn F y
    obtain ⟨L, sh⟩ := shows_exists d.det.dvd
    have h : Right F (a.app (𝟙 A)) L := by
      refine ⟨sh.below,sh.above d.det.dvd, ?_⟩
      intro K _ _ _ _ _ φ z ez
      rw [← a.naturality, show (Spec A).map φ (𝟙 A) = φ from Category.id_comp φ] at ez
      exact (sh.map _).unique (d φ z ez)
    refine (o.near (e.mem_open o.isOpen r)).mono ?_
    rintro B φ ⟨t,et⟩ _
    refine ⟨(L.map (show A ⟶ B from t).hom.toRingHom).pt, ?_⟩
    unfold rule
    rw [lat.lattice_pt, ← et]
    simpa [← a.naturality] using h.map t

end

lemma bound (h : PerfectRule.Valid (p := p) (rule F))
    (loc : ∀ {B : CommAlgCat.{0} k} [PerfectRing B p] (φ : A ⟶ B) z, rule F (X.map φ x) z →
      L.map φ.hom.toRingHom ≤ N.map φ.hom.toRingHom) : L ≤ N := by
  apply (Lat.pt_le (A := A)).mp
  refine lat.le_local ((h.domain x).close ?_)
  rintro B C _ φ ψ ⟨z,r⟩
  rw [Space.map_comp,Space.map_comp]
  apply lat.map_le
  rw [← lat.pt_lattice ((lat p k n).map φ L.pt), ← lat.pt_lattice ((lat p k n).map φ N.pt), Lat.pt_le,
    ← lat.map_lattice,← lat.map_lattice,lat.lattice_pt,lat.lattice_pt]
  exact loc φ z r

lemma housed (h : PerfectRule.Valid (p := p) (rule F))
    [PerfectLocal p X] [PerfectLocal p Y] :
    ∃ M, lat.Box d M ∧ F.f ≫ M = F.L := by
  have eq {A : CommAlgCat.{0} k} [PerfectRing A p] (y : Y A) :
      h.lift.app (F.f.app y) = F.L.app y := h.lift_app (seen_right F y)
  refine ⟨h.lift,⟨?_,?_,?_⟩,PerfectLocal.hom_ext p (fun _ _ y => eq y)⟩
  · intro A _ x
    refine bound F (x := x) h fun φ z hz => ?_
    rw [lat.map_lattice,← h.lift.naturality,h.lift_app hz,Lat.map_std]
    exact Right.below hz
  · intro A _ x
    refine bound F (x := x) h fun φ z hz => ?_
    rw [lat.map_lattice,← h.lift.naturality,h.lift_app hz,Lat.map_shrink,Lat.map_std]
    exact Right.above hz
  · intro K _ _ _ _ x
    obtain ⟨K',_,_,_,_,_,φ,y,e,-⟩ := high F (ofPoint x) ⊥ (Ideal.isPrime_bot)
    change F.f.app y = X.map φ x at e
    rw [← Lat.mass_map φ.hom.toRingHom]
    erw [lat.map_lattice φ,← h.lift.naturality,
      ← e,eq]
    exact F.box.colength K' y

open TopologicalSpace
variable [Witness.API p] [RootProjective k] [IsAlgClosed k]

theorem dropAPI : DropAPI p k where
  desc f hs hf hk _ box w :=
    housed ⟨f,_,box,w,hs,hf⟩ (valid _ hk)

end OAI.NumberTheory.Langlands.LatticeModifications.Drop.Roots
