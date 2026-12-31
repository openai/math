module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.TesterCore

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory Limits


namespace Test.Ranked

variable {ι : Type} {S : Test ι} (h : S.Ranked) {a b : S.Packet}

include h

theorem iso (lab : S.label a = S.label b) (r : S.rank a = S.rank b) :
    Nonempty (S.gen.obj a ≅ S.gen.obj b) := by
  obtain ⟨z,l,e⟩ := h.realize (S.label a) 0 le_rfl
  let i := (h.split lab l.symm (by rw [e,add_zero,r])).some
  exact ⟨i ≪≫ (isoBiprodZero (h.zero e)).symm⟩

theorem retract (lab : S.label a = S.label b) (r : S.rank a ≤ S.rank b) :
    Nonempty (Retract (S.gen.obj a) (S.gen.obj b)) := by
  obtain ⟨z,l,e⟩ := h.realize (S.label b) _ (sub_nonneg.mpr r)
  let i := (h.split lab.symm l.symm (by rw [e,add_sub_cancel])).some
  let j : Retract (S.gen.obj a) (S.gen.obj a ⊞ S.gen.obj z) :=
    ⟨biprod.inl,biprod.fst,biprod.inl_fst⟩
  exact ⟨j.trans (.ofIso i.symm)⟩


theorem of_rank_pos {p : S.T.Obj → Prop}
    (ret : ∀ {X Y}, Retract X Y → p Y → p X)
    (add : ∀ {X Y}, p X → p Y → p (X ⊞ Y))
    (lab : S.label a = S.label b) (pos : 0 < S.rank a) (pa : p (S.gen.obj a)) :
    p (S.gen.obj b) := by
  have step (n : ℕ) :
      ∃ x, S.label x = S.label a ∧ S.rank x = n • S.rank a ∧ p (S.gen.obj x) := by
    induction n with
    | zero =>
      rw [zero_smul]
      obtain ⟨x,l,e⟩ := h.realize (S.label a) 0 le_rfl
      exact ⟨x,l,e,ret (h.retract l (e ▸ pos.le)).some pa⟩
    | succ n ih =>
      rw [succ_nsmul]
      obtain ⟨x,l,e,px⟩ := ih
      rw [← e]
      obtain ⟨y,k,r⟩ := h.realize (S.label a) _ (add_nonneg (h.rank_nonneg x) pos.le)
      let i := (h.split (k.trans l.symm) k r).some
      exact ⟨y,k,r,ret (.ofIso i) (add px pa)⟩
  obtain ⟨n,w⟩ := Archimedean.arch (S.rank b) pos
  obtain ⟨x,l,e,px⟩ := step n
  rw [← e] at w
  exact ret (h.retract (l.trans lab).symm w).some px


theorem thick_of_rank_pos {p} (t : S.T.triCat.Thick p)
    (lab : S.label a = S.label b) (pos : 0 < S.rank a) (pa : p (S.gen.obj a)) :
    p (S.gen.obj b) :=
  h.of_rank_pos t.retract (fun x y => t.mid (S.T.triCat.biprod_tri _ _).ext x y) lab pos pa

theorem vanish_of_rank_pos (Y : S.T.Obj)
    (lab : S.label a = S.label b) (pos : 0 < S.rank a)
    (v : Subsingleton (S.gen.obj a ⟶ Y)) :
    Subsingleton (S.gen.obj b ⟶ Y) := by
  refine h.of_rank_pos (p := fun X => Subsingleton (X ⟶ Y)) ?_ ?_ lab pos v
  · intro X Z r z
    constructor
    intro f g
    rw [← Category.id_comp f, ← Category.id_comp g, ← r.retract,Category.assoc,
        Category.assoc,z.allEq (r.r ≫ f) (r.r ≫ g)]
  · intro X Z x z
    constructor
    intro f g
    exact biprod.hom_ext' f g (x.allEq _ _) (z.allEq _ _)

end Test.Ranked
end OAI.NumberTheory.Langlands.LatticeModifications
