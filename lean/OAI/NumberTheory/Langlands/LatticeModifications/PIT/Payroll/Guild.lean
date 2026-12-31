module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Upgrade
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RaiseKit
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pier

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I} {s : Station I}
variable {o : Office M D} {h : Heading D ι} {B : Kite.Provider M}
variable [AddCommGroup D] {p q r : Sheet M.N D}


variable {a b c : Sheet M.N D}

section

lemma Patch.mul (e : Patch s a b)
    (ca : c.box.Clean s.U) (ha : a.box.Clean s.U) (hb : b.box.Clean s.U)
    (ja : Fresh s.U c.box a.box) (jb : Fresh s.U c.box b.box) :
    Patch s (c*a) (c*b) where
  tag := congrArg (c.tag + ·) e.tag
  extend := by
    filter_upwards [e.extend, ca.cat ha ja, ca.cat hb jb] with i e f g
    obtain ⟨u,d⟩ := e
    refine ⟨(Equiv.refl _).prodCongr u, fun (k,l) =>
      ⟨congrArg (_ ⊗ₒ ·) (d l).1,?_⟩⟩
    show word ((c.box.mul a.box i).term (k,l)) ⊆ word ((c.box.mul b.box i).term (k,u l))
    rw [(f k l).2.2,(g k (u l)).2.2]
    exact Finset.union_subset_union (Finset.Subset.refl _) (d l).2

variable {n : Stamp M}

lemma stamp_fresh (ok : (Context.mk n a).OK s) :
    Fresh s.U (n.sheet D).box a.box := by
  show Off s n.batch.use a.box.use
  rw [Stamp.use]
  exact ok.before.disjoint.mono fun _ d => d.symm

lemma Patch.stamp (e : Patch s a b)
    (ha : (Context.mk n a).OK s) (hb : (Context.mk n b).OK s) :
    Patch s (Context.mk n a).sheet (Context.mk n b).sheet :=
  e.mul ha.stamp.marked.clean ha.parcel.clean hb.parcel.clean (stamp_fresh ha) (stamp_fresh hb)

end

def Guild {a b} (s : Station I) (g : Tape M a b) :=
  ∀ᶠ i in s.U.f, Gild M i (g.val i)

omit [AddCommGroup D] in
lemma Patch.guild (e : Patch s a b) (rich : Wealth M)
    (ha : a.box.Clean s.U) (hb : b.box.Clean s.U)
    {t} (bk : BankZone s.U t) :
    ∃ g : Tape M a.box b.box, Guild s g ∧ g.Uses s.U t := by
  let R i := Mat (M.R i) (M.bench i).A (a.box i) (b.box i)
  let P i (f : R i) := Gild M i f ∧ Hands M i (t i) f
  have mk : ∀ᶠ i in s.U.f, ∃ f, P i f := by
    filter_upwards [bk, e.extend, ha, hb] with i r d x y
    obtain ⟨u,h⟩ := d
    let l := Dial.basic x
    let z := ((Dial.basic y).reindex u).via
      (fun j => show IsoA ((a.box i).term j).aux ((b.box i).term (u j)).aux from
        by rw [(h j).1]; exact .refl _)
    exact gild_subset (rich i) r l z (fun j => (h j).2)
  have : ∀ i, Nonempty (R i) := fun _ => ⟨0⟩
  obtain ⟨g,v⟩ := (s.U.eventually_exists (P := P)).mp mk
  exact ⟨g,v.mono (fun _ x => x.1),v.mono fun _ x => x.2⟩

lemma Guild.wear {a b} {g : Tape M a b} (m : Guild s g)
    {c : Batch M.N} (hc : c.Clean s.U)
    (fa : Fresh s.U a c) (fb : Fresh s.U b c) : Guild s (g.wr c) := by
  filter_upwards [m,hc,fa,fb] with i m z x y
  exact m.wr _ z (Finset.disjoint_union_right.mpr ⟨x.symm,y.symm⟩)

variable {m : I → Marker}

omit [AddCommGroup D] in
lemma deck (ha : Marked s m a) :
    ∀ᶠ i in s.U.f, Decked M i (a.box i) (s.K i) (a.tag.year i) (m i) := by
  filter_upwards [ha.term,ha.badge] with i x y j using ⟨(x j).1,y.1 j,(x j).2⟩

namespace Firm
variable (v : Firm s o h B)
include v

lemma gild_seal (r : Raisin s o h) (ha : Marked s m a) (hb : Marked s m b)
    (e : a.tag = b.tag) {g : Tape M a.box b.box} (w : Guild s g) :
    Seal s o a.tag.width g := by
  intro y z
  have wh := v.w.rates.white z
  have l := ha.swarm v.w.pad wh
  have u : Swarm s a.tag.width b.box := by rw [e]; exact hb.swarm v.w.pad (e ▸ wh)
  have co : CoMarked s a.tag.width a.box b.box := by
    refine ⟨l,u,_,_,near v.w.toAdjusted ha.approaches,?_,ha.mass⟩
    filter_upwards [deck ha, deck hb,ha.badge] with i x y k
    rw [← e] at y
    exact ⟨x,y,k.2.1.1,k.2.2⟩
  have kit := r.gild g co w
  exact ⟨l,u,kit.1,kit.2 _ z⟩

lemma gild_carries (r : Raisin s o h) {x y : Context M D} (e : x.sheet.tag = y.sheet.tag)
    (same : x.stamp.mark = y.stamp.mark) {g : Tape M x.sheet.box y.sheet.box}
    (w : Guild s g) (l : Feed s x a) (u : Feed s y a) :
    Seal s o (x.sheet*a).tag.width (g.wr a.box) :=
  v.gild_seal r (l.ok.marked_mul l.free l.uses)
    (same.symm ▸ u.ok.marked_mul u.free u.uses) (congrArg (· + a.tag) e)
    (w.wear l.free.clean (l.ok.fresh l.uses) (u.ok.fresh u.uses))

variable [Serre.Available.{0}]

lemma patch_stable (r : Raisin s o h) : PatchStable s o h := by
  intro n _ a b patch p q k f l u l' u'
  obtain ⟨t,z,bk,uf,d⟩ := spread s f
  have stamped := patch.stamp l.ok l'.ok
  obtain ⟨g,w,ug⟩ := stamped.guild v.w.toAnchor.wealth l.ok.marked.clean l'.ok.marked.clean bk
  exact v.span ug uf d stamped.tag (v.gild_carries r stamped.tag rfl w l l')
    (v.gild_carries r stamped.tag rfl w u u')

lemma clear_sky (r : Raisin s o h) : ClearSky s o h :=
  v.upgradeSky (v.patch_stable r)

end Firm

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
