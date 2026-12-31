module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Handle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cloak

/-!
# A handle on each side

If a Drape extends to a Cloak, both faces are effective and sum to
the level's scalar. In fact it suffices to multiply the *ideals*,
since touch evaluations see these ideals and detect vertical fees.
A Handle may lose part of the full credit; missing scalar remains
effective with support confined to the opposite face and that loss zone.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.EStamp.Vertical

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X : Space k} {G : GD X} {t : Parameter G}
  {s : EStamp G} (h : s.Vertical t)

lemma exists_ord_imprint (A : ValEnv k) (x : X A.R) (hx : t.val x ≠ 0) :
    ∃ g : A.R, A.ι g ≠ 0 ∧ s.ideal.val x = Ideal.span {g} ∧
      VDivR.eval A x hx h.imprint = A.val (A.ι g) := by
  let b : s.stamp.L.Frame x := Classical.choice (QC.Line.Frame.nonempty _ _)
  let w := b.dual.coeff (s.stamp.sec.eval x)
  refine ⟨w, h.extends_sec.coeff_ne A hx b.dual, ?_, ?_⟩
  · rw [show w = _ from s.stamp.coeff_sec b]
    exact s.stamp.val_frame b
  · unfold imprint
    rw [VDivR.eval_of]
    exact h.extends_sec.height A hx b.dual

lemma eval_imprint (A : ValEnv k) (x : X A.R) (hx : t.val x ≠ 0)
    {w : A.R} (hw : s.ideal.val x = Ideal.span {w}) :
    VDivR.eval A x hx h.imprint = A.val (A.ι w) := by
  obtain ⟨g, hn, hv, he⟩ := h.exists_ord_imprint A x hx
  obtain ⟨u, rfl⟩ := Ideal.span_singleton_eq_span_singleton.mp (hv.symm.trans hw)
  rw [he, A.ι_mul, A.val_mul hn (A.ι_eq_zero.not.mpr u.ne_zero),
    A.val_isUnit u.isUnit, add_zero]

lemma scalar_imprint (n : ℕ) (m : ∀ ⦃B⦄ (x : X B),
    s.ideal.val x = Ideal.span {t.val x ^ n}) (good : t.Good) (rows : t.Rows) :
    h.imprint = n • VDivR.scalar t := by
  apply rows.ext good
  intro i
  let a := rows.row i
  change VDivR.eval a.A a.x a.hx h.imprint = _
  rw [h.eval_imprint _ _ _ (m _), map_nsmul, Parameter.Rows.val_scalar]
  clear m
  induction n with
  | zero => simp [ValEnv.val_one]
  | succ n ih =>
    rw [pow_succ, a.A.ι_mul, a.A.val_mul, ih, a.norm, succ_nsmul]
    · exact a.A.ι_eq_zero.not.mpr (pow_ne_zero _ a.hx)
    · exact a.A.ι_eq_zero.not.mpr a.hx

lemma cls_imprint : VDivR.cls h.imprint = - EPicR.cls s.L := by
  rw [imprint, VDivR.cls_of, h.eq_neg, map_neg, VDiv.cls_div, map_neg]
  rfl

end OAI.NumberTheory.Langlands.AG.EStamp.Vertical

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory VDivR

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {O : Layer S} {l : ℕ} {M : Model (.plain S l) A.T}
  {X : A.Cell O} {q : X.Over M}

lemma Farm.cl_imprint {Y : Farm O} {s : EStamp Y.gd} (h : s.Vertical Y.param) :
    Y.cl h.imprint = - EPicR.cls (s.pull Y.gdSp).L := by
  change EPicR.pull Y.gdSp (cls h.imprint) = _
  rw [h.cls_imprint, map_neg, EPicR.pull_cls]
  rfl

lemma Drape.Handle.cl {D : Drape M} {v} (f : D.Handle q v) :
    X.farm.cl f.fee = - EPicR.cls (f.s.pull X.farm.gdSp).L :=
  Farm.cl_imprint _

lemma Drape.face_eff (D : Drape M) (q : X.Over M) : (D.face q).Eff :=
  (D.total_vertical q).imprint_eff

namespace Cloak

variable {n : ℕ+} (C : Cloak M n)

lemma both (b : A.Body) (q : X.Over M) :
    C.face q + C.swap.face q = (n : ℕ) • scalar _ := by
  rw [Drape.face,Drape.face, ← EStamp.Vertical.imprint_mul]
  refine EStamp.Vertical.scalar_imprint _ _ ?_ (b.day X).good (b.day X).rows.some
  intro B x

  rw [EStamp.mul_ideal, ← q.param x]
  exact C.mul _

variable {v : Set (C.Q.twist O.reed q.le).space.Pt}

lemma loss (b : A.Body) (f : C.Handle q v) :
    (n : ℕ) • scalar _ - f.fee = C.swap.face q + (C.face q - f.fee) := by
  rw [← C.both b q]
  abel

lemma below (b : A.Body) (f : C.Handle q v) :
    Eff ((n : ℕ) • scalar _ - f.fee) := by
  rw [C.loss b]
  exact (C.swap.face_eff q).add (f.portion b).below

lemma loss_supp (b : A.Body) (f : C.Handle q v) :
    X.farm.supp ((n : ℕ) • scalar _ - f.fee) ⊆
      ptMap q.proj ⁻¹' (C.swap.zone Set.univ ∪ C.zone vᶜ) := by
  have add : ∀ {e d}, Eff e → Eff d → X.farm.supp (e + d) = X.farm.supp e ∪ X.farm.supp d := by
    intro e d he hd
    unfold Farm.supp
    rw [he.supp_add hd (b.day X).good.toRegular, Set.preimage_union]
  have p := f.portion b
  rw [C.loss b, add (C.swap.face_eff q) p.below, C.swap.face_supp q b]
  apply Set.union_subset_union (Set.Subset.refl _)
  intro x hx
  have ha := add p.eff p.below
  rw [add_sub_cancel, C.face_supp q b] at ha
  have hz : x ∈ ptMap q.proj ⁻¹' C.zone Set.univ := ha.symm ▸ Or.inr hx
  obtain ⟨y, _, eq⟩ := hz
  exact ⟨y, fun h => p.apart.symm.notMem_of_mem_left hx (by rw [f.fee_supp b]; exact ⟨y, h, eq⟩), eq⟩

end Cloak
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
