module

public import OAI.NumberTheory.Langlands.Term
public import OAI.NumberTheory.Langlands.Corep

/-!
# Rank of PP expressions

Valuation by volume difference respects semantic comparison. This crucial step uses
a universal chase (the inclusion tested in a corepresentable model) and one block
triangular inequality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac

universe u
variable {C : Ac.{u}} [Tensor C] [Rows C] {H : Charts C} {V : H.Volume}
  {A B D E : Row C}

-- For element chases.
attribute [rc_chase]
  Row.obj_sum Row.Iso.refl_toIsoA Row.Iso.symm_toIsoA Row.Iso.trans_toIsoA
  IsoA.refl_hom IsoA.refl_inv IsoA.symm_hom IsoA.symm_inv IsoA.trans_hom IsoA.trans_inv
  bip.assoc bip.swap bip.iso bip.shear
  add_zero zero_add sub_zero zero_sub neg_zero neg_neg sub_self
  add_neg_cancel neg_add_cancel sub_add_cancel add_sub_cancel_right
  and_true true_and imp_true_iff true_implies forall_const
  Charts.Volume.Model.pair_interp_sum

namespace Charts.Volume
open Row.Iso

@[rc_chase] theorem sum_toIsoA (e : A.Iso D) (f : B.Iso E) (h : A.Same B) :
    (e.sum f h).toIsoA = bip.iso e.toIsoA f.toIsoA := rfl

@[rc_chase] theorem sumAssoc_toIsoA (h : A.Same B) (k : B.Same D) :
    (sumAssoc h k).toIsoA = bip.assoc .. := rfl

@[rc_chase] theorem sumComm_toIsoA (h : A.Same B) :
    (sumComm h).toIsoA = bip.swap .. := rfl

@[rc_chase] theorem shear_toIsoA (h : A.Same B) (f : Mor A.obj B.obj) :
    (shear h f).toIsoA = bip.shear f := rfl

@[rc_chase] theorem proj_hom (e : A.Iso B) : e.proj.hom = e.hom := rfl

end Charts.Volume

namespace Row.Proj

theorem ext {p q : A.Proj B} (h : p.hom = q.hom) : p = q := by
  cases p; cases q; congr

@[rc_chase] theorem refl_hom (A : Row C) : (refl A).hom = aid _ := rfl
@[rc_chase] theorem fst_hom (h : A.Same B) : (fst h).hom = bip.fst := rfl
@[rc_chase] theorem snd_hom (h : A.Same B) : (snd h).hom = bip.snd := rfl
@[rc_chase] theorem seq_hom (p : A.Proj B) (q : B.Proj D) :
    (p.seq q).hom = p.hom ≫ₐ q.hom := rfl
@[rc_chase] theorem sum_hom (p : A.Proj D) (q : B.Proj E) (h : A.Same B) (k : D.Same E) :
    (p.sum q h k).hom = bip.map p.hom q.hom := rfl
@[rc_chase] theorem mul_hom (p : A.Proj D) (q : B.Proj E) :
    (p.mul q).hom = p.hom ⊗ₐ q.hom := rfl
@[rc_chase] theorem fold_hom (A : Row C) :
    (fold A).hom = bip.desc (aid _) (aid _) := rfl

end Row.Proj

namespace Charts

theorem Rel.Theory.shear {R : H.Rel} (r : R.Theory) (h : A.Same B) {x : H A} {y : H B} {f}
    (w : R x f y) :
    R (H.sum h x y) (Row.Iso.shear h f).hom (H.sum h x y) :=
  r.lift h h.left.symm (r.fst ..) (r.add h.right.symm (r.snd ..)
    (r.seq h.left.symm h (r.fst ..) w))

namespace Volume

namespace Pres

variable (p : V.Pres A)

@[rc_chase] theorem equation_hom :
    p.equation.hom = p.π.hom ≫ₐ bip.fst := rfl
@[rc_chase] theorem out_hom :
    p.out.hom = p.π.hom ≫ₐ bip.snd := rfl

/-- The subgroup generated from one element of the chart `p.x`, treating
other grades as unrestricted. -/
private def freeGroup (k : Mor p.src.obj p.src.obj) (y : H B) :
    AddSubgroup (Mor p.src.obj B.obj) where
  carrier := {g | p.src.Same B → ∃ f, V.W p.x f y ∧ k ≫ₐ f = g}
  zero_mem' h := ⟨0, V.theory.zero h .., Mor.seq_zero ..⟩
  add_mem' := by
    intro g g' hg hg' h
    obtain ⟨f, w, rfl⟩ := hg h
    obtain ⟨f', w', rfl⟩ := hg' h
    exact ⟨_, V.theory.add h w w', Mor.seq_add ..⟩
  neg_mem' := by
    intro g hg h
    obtain ⟨f, w, rfl⟩ := hg h
    exact ⟨_, V.theory.neg h w, Mor.seq_neg ..⟩

private def free (k : Mor p.src.obj p.src.obj) : V.Model where
  toModelA := .corep p.src.obj
  interp := p.freeGroup k
  respects s := by
    intro y z e w' g hg h
    obtain ⟨f, w, rfl⟩ := hg (h.trans s.symm)
    exact ⟨_, V.theory.seq (h.trans s.symm) s w w', (Mor.seq_assoc ..).symm⟩

variable (q : V.Pres A)

/-- Compare presentations in a corepresentable model, with universal solution
to the first presentation in the form of a kernel projector. This gives a lift
through the second presentation by an actual chart witness modulo equations. -/
theorem lift (h : p.term ≤ q.term) :
    ∃ f, V.W p.x f q.x ∧ ∃ d,
      f ≫ₐ q.π.hom + p.equation.hom ≫ₐ d = p.out.hom ≫ₐ bip.inr := by
  obtain ⟨s, hs⟩ := p.equation.split
  let k := aid _ - p.equation.hom ≫ₐ s
  let M := p.free k
  have a : p.has M (k ≫ₐ p.out.hom) := by
    refine (has_iff ..).mpr ⟨k, fun _ => ⟨_, V.theory.aid p.x, Mor.seq_aid _⟩, ?_, rfl⟩
    change k ≫ₐ p.equation.hom = 0
    simp [k, Mor.sub_seq, hs]
  obtain ⟨g, hg, hg'⟩ := h a
  obtain ⟨f, w, rfl⟩ := hg (p.out.same.trans q.out.same.symm)
  erw [← M.act_inr] at hg'
  have H : k ≫ₐ f ≫ₐ q.π.hom = k ≫ₐ p.out.hom ≫ₐ bip.inr := by
    rw [← Mor.seq_assoc, ← Mor.seq_assoc]; exact hg'
  let d := p.out.hom ≫ₐ bip.inr - f ≫ₐ q.π.hom
  have e : k ≫ₐ d = 0 := by unfold d; rw [Mor.seq_sub, H, sub_self]
  simp only [k, Mor.sub_seq, Mor.aid_seq, Mor.seq_assoc, sub_eq_zero] at e
  refine ⟨f, w, s ≫ₐ d, ?_⟩
  rw [← e]
  exact add_sub_cancel ..

/-- Volume of a presentation (total units). -/
def vol : ℝ := V.val p.x p.π - V.val p.x p.equation

theorem vol_mono (h : p.term ≤ q.term) : p.vol ≤ q.vol := by
  obtain ⟨f, w, d, e⟩ := p.lift q h
  have l := p.out.same.trans q.out.same.symm
  have j := p.same.trans q.same.right
  let r₀ := p.equation.sum q.π l j
  let a := Row.Iso.shear l f
  let r := a.proj.seq r₀
  let b := (Row.Iso.shear j d).trans (((Row.Iso.refl _).sum (.sumComm q.same) j).trans
    (.symm (.sumAssoc p.same q.same.symm)))
  unfold vol
  rw [le_sub_iff_add_le, sub_add_eq_add_sub, sub_le_iff_le_add', ← V.sum p.x q.x _ _ l j]
  apply le_trans (b := V.val (H.sum l p.x q.x) r) _ (V.pre (V.theory.shear l w) _ _ rfl)
  rw [← V.post _ _ b]
  have ei : bip.inl ≫ₐ (r.seq b.proj).hom = p.π.hom ≫ₐ bip.inl := by
    apply Mor.model_ext
    intro M v
    have he := congrArg (fun g => M.act g v) e
    simp only [r, a, b, r₀, rc_chase, pp_chase] at he ⊢
    exact ⟨he.2, he.1⟩
  refine V.tri _ _ _ _ _ _ _ ?_ ?_ ?_
  · rw [← Mor.seq_assoc, ei, Mor.seq_assoc, bip.inl_fst, Mor.seq_aid]
  · apply Mor.model_ext
    simp only [r, a, b, r₀, rc_chase, pp_chase]
  · rw [← Mor.seq_assoc, ei, Mor.seq_assoc, bip.inl_snd, Mor.seq_zero]

end Pres

/-- The initial valuation on terms (total units). -/
def vol (x : V.Term A) := x.rep.vol

@[simp] theorem vol_term (p : V.Pres A) : vol p.term = p.vol :=
  le_antisymm (p.term.rep.vol_mono p (by simp)) (p.vol_mono p.term.rep (by simp))

theorem vol_mono : Monotone (vol (V := V) (A := A)) :=
  fun x y h => x.rep.vol_mono y.rep (by simpa)

end Volume
end Charts
end OAI.NumberTheory.Langlands
