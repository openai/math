module

public import OAI.NumberTheory.Langlands.LatticeModifications.Insulation.Insulation
public import OAI.NumberTheory.Langlands.LatticeModifications.ArborInvoice

/-!
# Uniform one-step modifications

A quotient defined on a lower level gives a modification of one
socket lattice. Even though the lattice lives on the upper level,
its values only depend on the point on the lower level, and its
relative Picard class is the determinant of the quotient.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cable.Socket
open CategoryTheory AG GhostSystem.Lat
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  {X Y : Space k} {G : GD X} {H : GD Y}
  {n : ℕ} {E : Type} {a : Socket p G n E} {e : E}

structure Coat (f : X ⟶ Y) (L : (a.system e).Lat) : Prop where
  thin {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) :
    Insulation.Thin (L.atPt x)
  eq {A : CommAlgCat.{0} k} [PerfectRing A p] (x y : X A) :
    f.app x = f.app y → L.atPt x = L.atPt y

lemma coat_std (a : Socket p G n E) (f : X ⟶ Y) (e : E) :
    Coat f (a.std e) where
  thin _ := Insulation.thin_std
  eq _ _ _ := rfl

variable {f : X ⟶ Y}

lemma Coat.near {L : (a.system e).Lat} (h : Coat f L) :
    Near L (a.std e) :=
  ⟨1, fun _ _ x => (h.thin x).within⟩

variable [PerfectRing k p] [PerfectLocal p X] [PerfectLocal p G.arr] [RelPicAPI p k]

lemma coat_quotient (F : G.Map H f) {c : H.Coin (Fin n)}
    (ha : Ink (a.system e) (c.pull F)) {Q : EQC H} {r : ℕ} (hr : Q.val.HasRank r)
    (q : c.eqc ⟶ Q) (hq : QC.Surjective q.hom) :
    ∃ M : (a.system e).Lat, Coat f M ∧
      (a.std e).relPic M = EPic.pullQ F ((1:ℚ) ⊗ₜ[ℤ] (Q.det hr).cls) := by
  have S : Standard (a.std e) := a.standard e
  let g := S.rule ha
  let u := g.postMap ((EQC.pull F).map q)
  have hu (A : CommAlgCat.{0} k) [PerfectRing A p] (x : X A) :
      Function.Surjective (u.app x) :=
    (hq (f.app x)).comp (S.rule_surj ha x)
  obtain ⟨M,d,h⟩ := u.exists_door hu (hr.pull f)
  refine ⟨M,⟨?_,?_⟩,?_⟩
  · intro A _ x
    exact ⟨d.shrink_le x, (d x).le⟩
  · intro A _ x y hxy
    have H (x y : X A) (hxy : f.app x = f.app y) : M.atPt x ≤ M.atPt y := by
      intro v hv
      let w : ((a.std e).atPt x).sub := ⟨v,(d x).le hv⟩
      have e := (h A x w).mp hv
      apply (h A y w).mpr
      let s : Fin n → A := g.app x w
      change q.hom.app (f.app x) s = 0 at e
      rw [hxy] at e
      exact e
    exact le_antisymm (H x y hxy) (H y x hxy.symm)
  · obtain ⟨i,_⟩ := u.exists_doorIso hu (hr.pull f) M d (fun _ _ _ _ => (h ..).mp)
    rw [d.relPic, EQC.det_congr i _ (hr.pull f), EPic.pullQ_tmul]
    rfl

lemma coat_collection [Fintype E] (F : G.Map H f) {c : H.Coin (Fin n)}
    (ha : Ink (a.system e) (c.pull F)) {Q : EQC H} {r : ℕ} (hr : Q.val.HasRank r)
    (q : c.eqc ⟶ Q) (hq : QC.Surjective q.hom) :
    ∃ M : ∀ t, (a.system t).Lat, (∀ t, Coat f (M t)) ∧
      ∑ t, (a.std t).relPic (M t) = EPic.pullQ F ((1:ℚ) ⊗ₜ[ℤ] (Q.det hr).cls) := by
  classical
  obtain ⟨M,h,eq⟩ := coat_quotient F ha hr q hq
  refine ⟨Function.update a.std e M,fun t => ?_, ?_⟩
  · by_cases h' : t = e
    · subst t
      simpa only [Function.update_self]
    · rw [Function.update_of_ne h']
      exact coat_std ..
  · rw [Fintype.sum_eq_single e, Function.update_self, eq]
    intro t ht
    rw [Function.update_of_ne ht, relPic_self]

end OAI.NumberTheory.Langlands.LatticeModifications.Cable.Socket
