module

public import OAI.NumberTheory.Langlands.Stored.Active
public import OAI.NumberTheory.Langlands.Active.ActiveBasic
public import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Synchronizing independently rotated viewer changes

A low-level ingredient for Gallery's bracket argument. The two-slot
kernel transportation test `Swivel` is to be checked only for disjoint
hidden rotations; this allows composing tests, even when kernels are not
known to be passive. But by tiny support patching and cancellation, it
implies transportation in either order without disjointness, with the
intermediate kernel independent of rotations. We can thus obtain an
'asynchronous' kernel with disjoint-slot descriptions.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair
open scoped Ac

private lemma patch {T : Store} {R : Type*}
    (f g : T.Move → R) (r s : T.Region) (hr : T.Tiny r) (hs : T.Tiny s)
    (hf : ∀ ⦃m n⦄, T.Agree r m n → f m = f n)
    (hg : ∀ ⦃m n⦄, T.Agree s m n → g m = g n)
    (h : ∀ m n, Disjoint (T.act m ⊤) (T.act n ⊤) → f m = g n)
    (m n : T.Move) : f m = g n := by
  have step (a b : T.Move) (dj : Disjoint (T.act a r) (T.act b s)) : f a = g b := by
    obtain ⟨i,j,dis,hi,hj⟩ := Store.apart (hr.act a) (hs.act b) dj
    have := h (i*a) (j*b) (by
      rw [T.mul_act, T.mul_act]
      exact dis.mono (T.act_le ..) (T.act_le ..))
    simpa only [hf hi.mul_right, hg hj.mul_right, one_mul] using this

  obtain ⟨i,hi⟩ := T.bank_top.sdiff (hs.act n)
  obtain ⟨j,hj⟩ := T.bank_top.sdiff ((hr.act i).sup (hr.act m))
  refine (step m j ?_).trans ((step i j ?_).symm.trans (step i n ?_))
  · exact disjoint_sdiff_self_right.mono le_sup_right ((T.act_le ..).trans hj)
  · exact disjoint_sdiff_self_right.mono le_sup_left ((T.act_le ..).trans hj)
  · exact disjoint_sdiff_self_left.mono_left ((T.act_le ..).trans hi)

variable {S E : Ac} [Tensor S] [Abel E]
  {F : AF S E} {A : Active F} {T : Store} {d : Stored T A}
  {X Y X' Y' X'' Y'' : S}

structure Swivel (d : Stored T A) (α : IsoA (F X) (F X')) (β : IsoA (F Y) (F Y'))
    (U : Sb (F (X ⊗ₒ Y))) (V : Sb (F (X' ⊗ₒ Y'))) : Prop where
  test (m n : T.Move) (h : Disjoint (T.act m ⊤) (T.act n ⊤)) :
    (A.map (d.move m α.hom) (d.move n β.hom)).push U = V

namespace Swivel

variable {α : IsoA (F X) (F X')} {β : IsoA (F Y) (F Y')}
  {U : Sb (F (X ⊗ₒ Y))} {V : Sb (F (X' ⊗ₒ Y'))}

lemma refl (d : Stored T A) (U : Sb (F (X ⊗ₒ Y))) :
    Swivel d (.refl _) (.refl _) U U where
  test m n _ := by simp [Active.map]

lemma trans (h : Swivel d α β U V)
    {α' : IsoA (F X') (F X'')} {β' : IsoA (F Y') (F Y'')}
    {W : Sb (F (X'' ⊗ₒ Y''))} (h' : Swivel d α' β' V W) :
    Swivel d (α.trans α') (β.trans β') U W where
  test m n hd := by
    simp only [IsoA.trans_hom, Stored.move_seq,
      A.map_seq _ _ _ _ (d.commute_move hd ..), Mor.seq_push,
      h.test _ _ hd, h'.test _ _ hd]

lemma symm (h : Swivel d α β U V) :
    Swivel d α.symm β.symm V U where
  test m n hd := by
    let e := d.moveIso m α
    let f := d.moveIso n β
    have c : A.Commute e.hom f.hom := d.commute_move hd ..
    have hv : (A.mapIso e f).hom.push U = V := h.test _ _ hd
    change (A.map e.inv f.inv).push V = U
    rw [← c.mapIso_inv, ← hv, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]

lemma swap (h : Swivel d α β U V) :
    Swivel d β α ((F.map (tBraid _ _).hom).push U) ((F.map (tBraid _ _).hom).push V) where
  test m n hd := by
    rw [← Mor.seq_push, ← (d.commute_move hd.symm α.hom β.hom).braid,
      Mor.seq_push, h.test _ _ hd.symm]

lemma across (h : Swivel d α β U V) (m n : T.Move) :
    (A.wr (d.move m α.hom) Y).push U = (A.wl X' (d.move n β.inv)).push V := by
  obtain ⟨r,hr,hf⟩ := d.exists_tiny α.hom
  obtain ⟨s,hs,hg⟩ := d.exists_tiny β.inv
  refine patch (fun a => (A.wr (d.move a α.hom) Y).push U)
    (fun b => (A.wl X' (d.move b β.inv)).push V) _ _ hr hs ?_ ?_ ?_ m n
  · intro a b he
    rw [hf he]
  · intro a b he
    rw [hg he]
  · intro a b hd
    let e := A.wlIso X' (d.moveIso b β)
    have hv := h.test _ _ hd
    rw [Active.map, Mor.seq_push] at hv
    rw [← hv]
    change _ = e.inv.push (e.hom.push _)
    rw [← Mor.seq_push, e.hom_inv, Mor.aid_push]

lemma push (h : Swivel d α β U V) (m n : T.Move) :
    (A.map (d.move m α.hom) (d.move n β.hom)).push U = V := by
  let e := A.wlIso X' (d.moveIso n β)
  rw [Active.map, Mor.seq_push, h.across m n]
  change e.hom.push (e.inv.push _) = _
  rw [← Mor.seq_push, e.inv_hom, Mor.aid_push]

lemma transport (h : Swivel d α β U V) :
    (A.map α.hom β.hom).push U = V := by
  simpa only [Stored.move_one] using h.push 1 1

lemma rotate (h : Swivel d α β U V) (m n : T.Move) :
    Swivel d (d.moveIso m α) (d.moveIso n β) U V where
  test i j _ := by
    rw [Stored.moveIso_hom, Stored.moveIso_hom, ← Stored.move_mul, ← Stored.move_mul]
    exact h.push _ _

lemma middle (h : Swivel d α β U V) :
    (A.wr α.hom Y).push U = (A.wl X' β.inv).push V := by
  simpa only [Stored.move_one] using h.across 1 1

lemma left (h : Swivel d α β U V) :
    Swivel d α (.refl _) U ((A.wr α.hom Y).push U) where
  test m n _ := by
    rw [h.middle]
    simpa [Active.map] using h.across m 1

lemma right (h : Swivel d α β U V) :
    Swivel d (.refl _) β ((A.wl X' β.inv).push V) V where
  test m n _ := by
    rw [← h.middle]
    simpa [Active.map, Mor.seq_push] using h.push 1 n

lemma passive (d : Stored T A)
    (a : IsoA X X') (b : IsoA Y Y')
    (h : (F.map (tMap a.hom b.hom)).push U = V) :
    Swivel d (F.iso a) (F.iso b) U V where
  test m n _ := by
    change (A.map (d.move _ (F.map _)) (d.move _ (F.map _))).push _ = _
    rw [Stored.move_passive, Stored.move_passive, A.map_passive, h]

end Swivel
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
