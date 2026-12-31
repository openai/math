module

public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.Bundle
import OAI.NumberTheory.Langlands.LatticeModifications.Modify
import OAI.NumberTheory.Langlands.HasRankExact

/-! Elementary modification by an equivariant quotient. -/

public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.Rule

open AG LatticeModifications.Lat

private lemma quotient_same {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {r} (q q' : QuotientPoint R M r) (h : q.kernel ≤ q'.kernel) : q = q' := by
  apply QuotientPoint.ext (le_antisymm h ?_)
  have hf := q.hasRank.injective_of_surjective q'.hasRank
    (Submodule.factor_surjective h)
  intro x hx
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply hf
  rw [map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hx

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
  {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p] {X : Space k}
  {G : GD X} [PerfectLocal p X] [PerfectLocal p G.arr] {s : GhostSystem p G n}
  {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
  {L : s.Lat} {E : EQC G} {r : ℕ} (f : L.Rule E)
  (hf : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (x : X A), Function.Surjective (f.app x))
  (hr : E.val.HasRank r)

private def evalRed (x : X A) : (L.atPt x).Red →ₗ[A] E.val.obj x :=
  (f.desc.hom.appL x).comp (L.redEquiv x).toLinearMap

private lemma evalRed_red (x : X A) (v) :
    evalRed f x ((L.atPt x).red v) = f.app x v :=
  (congrArg _ (L.redEquiv_red x v)).trans (f.desc_residue x v)

include hf in
private lemma evalRed_surj (x : X A) : Function.Surjective (evalRed f x) := by
  intro m
  obtain ⟨v,rfl⟩ := hf A x m
  exact ⟨_, evalRed_red f x v⟩

private def seat (x : X A) : QuotientPoint A (L.atPt x).Red r :=
  ⟨LinearMap.ker (evalRed f x), (hr x).equiv
    ((evalRed f x).quotKerEquivOfSurjective (evalRed_surj f hf x)).symm⟩

private lemma mem_seat (x : X A) (v) :
    (L.atPt x).red v ∈ (seat f hf hr x).kernel ↔ f.app x v = 0 := by
  rw [← evalRed_red]
  exact LinearMap.mem_ker

private def seatLat (x : X A) : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lat p n A :=
  (L.atPt x).modify (seat f hf hr x)

private lemma seat_move {x : X A} {y : X B} {φ : A →+* B}
    (u : Move p n φ) (hu : u.act (L.atPt x) = L.atPt y)
    (e : ∀ v, f.app x v = 0 → f.app y (u.restrict hu.le v) = 0) :
    u.act (seatLat f hf hr x) = seatLat f hf hr y := by
  unfold seatLat
  rw [u.act_modify _ hu]
  congr 1
  apply quotient_same
  rw [QuotientPoint.kernel_map]
  apply spanMap_le.mpr
  rintro w
  obtain ⟨v,rfl⟩ := (L.atPt x).surjective_red w
  rw [mem_seat, Submodule.mem_comap, u.redMap_red, mem_seat]
  exact e v

private def door : s.Lat where
  atPt := seatLat f hf hr
  map φ x := by
    have eq := seat_move f hf hr _ (L.base_at (x := x) φ rfl) fun v hv ↦
      (f.map φ rfl v).symm.trans (by simp [hv])
    rw [Move.base_act] at eq
    exact eq
  act a := by
    have e : G.Edge a _ _ := ⟨rfl,rfl⟩
    have eq := seat_move f hf hr _ (L.gauge_at e) fun v hv ↦
      (f.act e v).symm.trans (by rw [hv, map_zero])
    rw [Move.ofAut_act] at eq
    exact eq

include hf hr

/-- Modify by an equivariant quotient. -/
lemma exists_door : ∃ M : s.Lat, Down r L M ∧
    ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (x : X A) (v : (L.atPt x).sub),
      v.val ∈ (M.atPt x).sub ↔ f.app x v = 0 :=
  ⟨door f hf hr, fun _ _ _ ↦ down_modify _,
    fun _ _ x v ↦ (mem_modify ..).trans (mem_seat f hf hr x v)⟩

lemma exists_doorIso (M : s.Lat) (h : Down r L M)
    (hk : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (x : X A) (v : (L.atPt x).sub),
      v.val ∈ (M.atPt x).sub → f.app x v = 0) :
    ∃ e : L.quot M h.le ≅ E,
      ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (x : X A) (v : (L.atPt x).sub),
        e.hom.hom.app x (L.proj M h.le x v) = f.app x v := by
  obtain ⟨g, hg⟩ := L.exists_desc M h.le f hk
  have : IsIso g := by
    refine EQC.isIso_of_perfect p g ?_
    intro A _ x
    have surj : Function.Surjective (g.hom.app x) := by
      intro m
      obtain ⟨v,rfl⟩ := hf A x m
      exact ⟨_, hg A x v⟩
    exact ⟨(h.hasRank x).injective_of_surjective (hr x) (f := g.hom.appL x) surj, surj⟩
  exact ⟨asIso g, hg⟩

end OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.Rule
