module

public import OAI.NumberTheory.Langlands.StoragePack

/-!
# Exchanges of disjoint battery blocks

Strengthens the slot interpretation of aggregate positions. Any
store rename being used on finitely many supports may be implemented
by **two** exchanges of disjoint blocks, using one temporary fresh
block. Either exchange is exactly the symmetry, under the pack's
identification for that step. It uses no operation on the
surrounding coefficients. If the two blocks are used in different
steps, the identifications need *not* be the same: e.g. a general
store may have a rename of one block onto itself not manifestly
permuting a finite decomposition.

Rank atomic slots do have actual permutations: cf.
`Slots`. Think of larger stores where positions may include
aggregate batteries. Even there only a unitary inner identification
of positions and finite exchanges are needed in a finite
comparison. (“Unitary” here means by isomorphism.)

Only the pack and store addressed here; for the cut/arrow
implementation see `AmpRange`, `Spin`, in particular
`Dances.move_spin`, `spin_prefix`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace Store

variable {S : Store} {r s : S.Region} {m : S.Move}

/-- An exchange symmetry on two disjoint regions. -/
structure Exchange (r s : S.Region) (x : S.Move) : Prop where
  disjoint : Disjoint r s
  square : x * x = 1
  sends : S.act x r = s
  other : S.Agree (r ⊔ s)ᶜ x 1

theorem Exchange.reverse (h : Exchange r s m) : S.act m s = r := by
  rw [← h.sends, ← S.mul_act, h.square, S.one_act]

theorem Exchange.symm (h : Exchange r s m) : Exchange s r m :=
  ⟨h.disjoint.symm, h.square, h.reverse, sup_comm r s ▸ h.other⟩

theorem exists_exchange (hr : S.Tiny r) (h : S.act m r = s) (d : Disjoint r s) :
    ∃ x, Exchange r s x ∧ S.Agree r x m := by
  obtain ⟨a, b, ab, ba, har, ha⟩ := S.extend m hr
  rw [h] at ha
  have ar : S.act a r = s := (har _ le_rfl).trans h
  have bs : S.act b s = r := by rw [← ar, ← S.mul_act, ba, S.one_act]
  have hb : S.Agree (r ⊔ s)ᶜ b 1 := by
    intro t ht
    apply S.act_injective a
    rw [← S.mul_act, ab, S.one_act, ha _ ht, S.one_act]
  have compl : rᶜ = s ⊔ (r ⊔ s)ᶜ :=
    (show s ⊔ (r ⊔ s)ᶜ = rᶜ by
      rw [compl_sup, sup_inf_left, sup_compl_eq_top, inf_top_eq,
        sup_of_le_right (le_compl_iff_disjoint_right.mpr d.symm)]).symm
  have dis : Disjoint (S.act a r) (S.act b rᶜ) := by
    rw [compl, ar, S.act_sup, bs, hb _ le_rfl, S.one_act]
    exact d.symm.sup_right (disjoint_compl_right.mono_left le_sup_right)
  obtain ⟨x, xr, xc⟩ := S.glue dis
  rw [compl] at xc
  have xs : S.Agree s x b := xc.mono le_sup_left
  have xo := (xc.mono le_sup_right).trans hb
  refine ⟨x, ⟨d, ?_, (xr _ le_rfl).trans ar, xo⟩, xr.trans har⟩
  suffices hx : S.Agree ((r ⊔ s) ⊔ (r ⊔ s)ᶜ) (x * x) 1 by
    rw [sup_compl_eq_top] at hx
    exact S.move_ext (funext fun _ => hx _ le_top)
  refine Agree.sup (Agree.sup ?_ ?_) ?_
  · intro t ht
    rw [S.mul_act, xr _ ht, xs _ ((S.act_mono a ht).trans_eq ar), ← S.mul_act, ba]
  · intro t ht
    rw [S.mul_act, xs _ ht, xr _ ((S.act_mono b ht).trans_eq bs), ← S.mul_act, ab]
  · intro t ht
    rw [S.mul_act, xo _ ht, S.one_act, xo _ ht, S.one_act]

theorem two_hops (hr : S.Tiny r) (h : S.act m r = s)
    {c} (hc : S.Bank c) :
    ∃ t ≤ c, ∃ x y,
      Exchange r t x ∧ Exchange t s y ∧ S.Agree r (y * x) m := by
  obtain ⟨k, hk⟩ := hc.sdiff (hr.sup (h ▸ hr.act m))
  let t := S.act k r
  obtain ⟨le, d⟩ := le_sdiff.mp ((S.act_le k r).trans hk)
  obtain ⟨x, hx, -⟩ := exists_exchange hr (show S.act k r = t from rfl)
    (d.symm.mono_left le_sup_left)
  obtain ⟨y, hy, p⟩ := exists_exchange (hr.act k)
    (show S.act (m * x) t = s by rw [S.mul_act, hx.reverse, h])
    (d.mono_right le_sup_right)
  exact ⟨_, le, x, y, hx, hy, by simpa only [mul_assoc, hx.square, mul_one] using
    (show S.Agree (S.act x r) y (m * x) by rw [hx.sends]; exact p).mul_right⟩

/-- Fix markings on a tiny region. Take the union first
(`Agree.sup`) to fix multiple markings. -/
theorem two_hops_fix (hr : S.Tiny r) (h : S.act m r = s) {p}
    (pr : p ≤ r) (fixed : S.Agree p m 1)
    {c} (hc : S.Bank c) :
    ∃ t ≤ c, ∃ x y, Exchange (r \ p) t x ∧ Exchange t (s \ p) y ∧
      S.Agree r (y * x) m ∧ S.Agree p x 1 ∧ S.Agree p y 1 := by
  have q : S.act m p = p := (fixed _ le_rfl).trans (S.one_act _)
  have hop : S.act m (r \ p) = s \ p :=
    (show Split S (S.act m (r \ p)) p s by
      simpa [q, h] using (Split.sdiff pr).act m).eq_diff
  obtain ⟨t, tc, x, y, xh, yh, a⟩ := two_hops (hr.mono sdiff_le) hop
    (hc.sdiff (hr.mono pr))
  obtain ⟨le, d⟩ := le_sdiff.mp tc
  have pd (z : S.Region) : Disjoint p (z \ p) := disjoint_sdiff_self_right
  have fx := xh.other.mono (le_compl_iff_disjoint_right.mpr ((pd _).sup_right d.symm))
  have fy := yh.other.mono (le_compl_iff_disjoint_right.mpr (d.symm.sup_right (pd _)))
  refine ⟨t, le, x, y, xh, yh, ?_, fx, fy⟩
  rw [← (Split.sdiff pr).union]
  refine a.sup (Agree.trans ?_ fixed.symm)
  intro z hz
  rw [S.mul_act, fx _ hz, S.one_act, fy _ hz, S.one_act]

end Store

namespace PackOn

variable {S : Store} {B : ChartBook S} {N : Ac} [Tensor N]
    (K : PackOn B N)
    {i j k : B.Chart} {m : S.Move} (h : Store.Exchange (B.loc i) (B.loc j) m)

include h in
theorem sends_both (g : B.Split i j k) : B.Sends m k k := by
  change S.act m _ = _
  rw [← g.union, S.act_sup, h.sends, h.reverse, sup_comm]

/-- Exchange renaming on the union of the two blocks is the
braiding with identification between them. For larger regions,
pad the rest with the identity (`join_ren` with `ren_agree`). -/
theorem exch (g : B.Split i j k) :
    (K.join g).hom ≫ₐ (K.ren (sends_both h g)).hom =
      (K.ren (i := i) (j := j) h.sends).hom ⊗ₐ (K.ren h.sends).inv ≫ₐ
        (tBraid ..).hom ≫ₐ (K.join g).hom := by
  have u := K.ren_seq (show B.Sends m i j from h.sends) (show B.Sends m j i from h.reverse)
  have inv : (K.ren (i := j) (j := i) h.reverse).hom = (K.ren h.sends).inv := by
    have q : ∀ x (a : B.Sends x i i), x = 1 → (K.ren a).hom = aid _ := by
      rintro _ _ rfl; exact K.ren_one i
    rw [q _ _ h.square] at u
    rw [← Mor.seq_aid (K.ren (i := i) (j := j) h.sends).inv, ← u]
    simp
  rw [K.join_ren g (show B.Sends m i j from h.sends) (show B.Sends m j i from h.reverse),
    inv, K.join_braid g.symm]

end PackOn

end OAI.NumberTheory.Langlands
