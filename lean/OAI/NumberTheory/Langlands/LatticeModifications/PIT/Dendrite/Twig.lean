module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dendrite.Spur
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dendrite
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dendrite.Sheath
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dendrite.Sprig
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Sown after context

Tack the source on to the context before launching the loan.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dendrite

open Supply

variable {I D ι : Type} {M : Machine I}
variable [AddCommGroup D] {e : Edict M D ι} {r : Reader M D}

private def append (x : Context M D) (p : Sheet M.N D) : Context M D :=
  ⟨x.stamp, x.pre * p⟩

private theorem extended {s : Station I} {x : Context M D} {p : Sheet M.N D} {Y}
    (h : x.OK s) (hp : FreeParcel s p) (u : x.Use s p.box.use) (v : x.Use s Y)
    (d : ∀ᶠ i in s.U.f, Disjoint (p.box.use i) (Y i)) :
    (append x p).OK s ∧ (append x p).Use s Y := by
  have sub := h.parcel.clean.use_mul hp.clean
  refine ⟨⟨h.stamp, h.parcel.mul hp u.1, (h.before.union u.2).mono sub⟩, ?_, v.2⟩
  filter_upwards [sub, v.1, d] with i z a b
  exact (Finset.disjoint_union_left.mpr ⟨a, b⟩).mono_left z

theorem planted (z : Record e r) {H : Hedge M} (st : H.st = e.st)
    {T : Turnip M} (j : T.Juicy e)
    {a b} (ha : H.Grown a) (hb : H.Grown b)
    {f : Shoot M a b} (seed : T.Sown H f)
    {x : Context M D} (h : x.OK e.st) (ua : x.Use e.st a.w) (ub : x.Use e.st b.w)
    {d}
    (l : e.head.Live (x.sheet * a.sheet d).tag)
    (n : e.head.Live (x.sheet * b.sheet d).tag) :
    UnitEdge z (x.sheet * a.sheet d) (x.sheet * b.sheet d)
      (f.mx.wl x.sheet.box) := by
  have pa : FreeParcel e.st (a.sheet d) := st ▸ (ha.parcel d).free
  have pb : FreeParcel e.st (b.sheet d) := st ▸ (hb.parcel d).free
  have ua' : x.Use e.st a.box.use := a.box_use.symm ▸ ua
  have ub' : x.Use e.st b.box.use := b.box_use.symm ▸ ub
  have lit := h.lit pa ua' l
  have lit' := h.lit pb ub' n

  cases seed with
  | intro y g f nice fit same =>
    rw [st] at fit same
    let P := a.sheet d
    let w := append x P
    have ⟨hw, use⟩ := extended h pa ua'
      (ub.mono (A := y.w) (.of_forall fun _ => Finset.subset_union_right))
      (show ∀ᶠ i in e.st.U.f, Disjoint (a.box.use i) (y.w i) by rw [a.box_use]; exact fit)
    have tag : w.sheet.tag = (x.sheet * P).tag := by
      rw [Context.tag, Sheet.mul_tag, Context.tag]; rfl

    let fee : Entry I D := ⟨0, y.year, 0⟩
    let v : Pulse M y.w := fun i _ => g i
    have wit := nice.width
    rw [st, nice.blank] at wit
    have wt : WordTag e.st y.w fee := ⟨wit, .of_forall fun _ => rfl⟩
    have usage := nice.usage
    change Usage H.st.U H.st.K H.st.F H.roles y.w at usage
    rw [st] at usage
    obtain ⟨gd, m⟩ := j g nice.green
    have root := sprouted fee v z wt usage gd m w hw use
      (by rw [tag, add_zero]; exact l)
      (by
        rw [tag, Heading.Live, Entry.width_add, Entry.yaw_add,
          show fee.width = 0 from rfl, show fee.yaw = 0 from rfl, add_zero, add_zero]
        exact l)
    refine root.ofRedress lit lit' (.of_eq ?_) ?_ ?_
    · rw [Sheet.mul_tag w.sheet, tag]
      exact (add_zero _).symm
    · rw [Sheet.mul_tag, Sheet.mul_tag, tag, Sheet.mul_tag]
      constructor
      · exact (add_zero _).symm
      filter_upwards [fit] with i di
      change x.sheet.tag.year i + (a.w i ∪ y.w i).width =
        x.sheet.tag.year i + (a.w i).width + (y.w i).width
      change Disjoint (a.w i) _ at di
      rw [Tokens.width_union di, add_assoc]
    · have k := z.good
      have t := (shoots k a y fit g f same).symm.wl k x.pre.box
      have t' := (t.trans k (Redress.assocRight k x.pre.box a.box _).symm).wl k x.stamp.batch
      exact ((Redress.assocRight k _ _ f.mx).trans k t').trans k
        (Redress.assocRight k _ _ (Pulse.shot v)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dendrite
