module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dendrite
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Chard
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Challenge
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Guard
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MX
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.AbelBipro
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Pitching trial contexts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Supply
open scoped Ac

namespace Plumb

open Turnip

variable {I : Type} {M : Machine I} (D : Type) [AddCommGroup D]

def tag (x : Aglet I) : Entry I D := ⟨x.width,x.year,0⟩

/-- Short prefix (stamp removed). -/
def root (x : Aglet I) (m : I → Marker) : Term I D :=
  ⟨fun i => x.w i \ (m i).word, tag D x⟩

variable {p : Petition M} {x : Aglet I} {m : I → Marker}
  {H : Hedge M} (t : Trial H p x m)

abbrev key (m : I → Marker) := fun i => (m i).word

section
include t

omit t in
private lemma diff (i : I) :
    (root D x m).text i ⊆ x.w i := Finset.sdiff_subset

lemma key_subset : ∀ᶠ i in H.st.U.f, key m i ⊆ x.w i :=
  t.mark.mono fun _ h => h.2.2.subset

lemma key_usage : H.Using (key m) := t.usage.mono (key_subset t)

lemma prefix_before : H.st.Before (root D x m).text (key m) :=
  t.mark.mono fun _ h => h.2.2.before

lemma recover :
    ∀ᶠ i in H.st.U.f, key m i ∪ (root D x m).text i = x.w i :=
  (key_subset t).mono fun _ => Finset.union_sdiff_of_subset

lemma prefix_ok : (root D x m).OK H.st H.roles where
  approaches := t.width
  usage := t.usage.mono (Eventually.of_forall (diff D))
  width := by
    filter_upwards [recover D t, (prefix_before D t).disjoint] with i h d
    change _ = (x.w i).width
    rw [← h, Tokens.width_union d.symm, key, Marker.width, zero_add]

end

variable {D} {ι : Type} {T : Turnip M} {e : Edict M D ι}

structure Sun (e : Edict M D ι) (H : Hedge M) (T : Turnip M) : Prop where
  station : H.st = e.st
  guard : H.guard = e.guard
  basic : e.Basic
  juicy : T.Juicy e
  alive (z) : H.st.F.White z → e.head.live z 0

/-- Context fit for visiting a grain. -/
structure Visit (e : Edict M D ι) (H : Hedge M) (c : Context M D) (a : Grain M.N) :
    Prop where
  grown : H.Grown a
  use : c.Use H.st a.w
  live : e.head.Live (c.pre.tag + (a.sheet (0:D)).tag)

namespace Sun

variable (s : Sun e H T)
include s
section
variable {a : Grain M.N} {c : Context M D}
include t

lemma pitch
    (pre : c.pre = (root D x m).sheet M) (stamp : c.stamp.mark = m)
    (g : H.Grown a) (pink : Pink H (a.ag+x) m)
    (le : a.w ≤ p.a.w ⊔ p.b.w ⊔ p.c.w) :
    Visit e H c a where
  grown := g
  use := by
    have u : c.pre.box.use = (root D x m).text := by
      rw [pre]
      exact Batch.use_word ..
    constructor
    · rw [u]
      filter_upwards [t.after] with i h
      exact h.disjoint.symm.mono (diff D i) (le i)
    · change H.st.Before a.w (key c.stamp.mark)
      rw [stamp]
      filter_upwards [t.after, key_subset t] with i h k
      exact h.mono (le i) k
  live := by
    rw [pre]
    change e.head.live (x.width + a.width) (0+0)
    rw [zero_add,add_comm]
    exact s.alive _ pink.white

end

lemma coherent : H.Coherent := by
  change H.guard.Good _
  rw [s.station,s.guard]
  exact s.basic.guard.mono fun _ => And.left

end Sun

variable {c : Context M D} {a b : Grain M.N} {f : Shoot M a b}

lemma Visit.active (u : Visit e H c a) : e.head.Live (c.sheet * a.sheet (0:D)).tag := by
  rw [Sheet.mul_tag,Context.tag]
  exact u.live

lemma Visit.seen (u : Visit e H c a) : c.Use H.st a.box.use :=
  a.box_use.symm ▸ u.use

lemma Visit.lit (u : Visit e H c a) (st : H.st = e.st) (ok : c.OK H.st) :
    Lit e.st e.head (c.sheet * a.sheet (0:D)) := by
  rw [← st]
  exact ok.lit (u.grown.parcel 0) u.seen u.active

lemma Sun.growth (s : Sun e H T) (ok : c.OK H.st)
    {r : Passage M D} (rp : r.Admits e)
    (u : Visit e H c a) (w : Visit e H c b) (leg : H.Legal f) :
    r.pass false (c.sheet * a.sheet (0:D)) (c.sheet * b.sheet (0:D))
      (f.mx.wl c.sheet.box) := by
  refine rp.growth _ _ _ (u.lit s.station ok) (w.lit s.station ok) ?_ ?_ ?_
  · rw [← s.station]
    exact leg.width.mono fun i h => add_le_add le_rfl h
  · change e.head.eff ((c.sheet.tag.yaw + 0) - (c.sheet.tag.yaw + 0))
    rw [sub_self]
    exact s.basic.heading.zero
  · rw [← s.station, ← s.guard]
    have a : H.guard.OK H.st.U f.mx :=
      leg.accepts.mono fun _ h _ _ _ => h
    exact a.wl s.coherent _

private lemma mx_id (a : Grain M.N) : (Shoot.id M a).mx = MX.id M a.box := by
  apply MX.ext
  intro i j
  apply Mat.ext
  rintro ⟨⟩ ⟨⟩
  exact (Mat.id_same _ _ (a.box i) ()).symm

lemma Sun.unit [Dendrite] (s : Sun e H T) (ok : c.OK H.st)
    {r : Reader M D} (v : r.Verified e)
    (u : Visit e H c a) (w : Visit e H c b)
    (fwd : Identity f ∨ T.Sown H f) :
    Mor.IsIso (r.map (c.sheet * a.sheet (0:D)) (c.sheet * b.sheet (0:D))
      (f.mx.wl c.sheet.box)) := by
  rcases fwd with id|k
  · cases id
    obtain ⟨_,_,read⟩ := v.via
    erw [mx_id, MX.wl_id, (read.id _ (u.lit s.station ok)).2]
    exact Mor.IsIso.aid _
  · exact Dendrite.context c 0 s.basic v s.station s.guard s.juicy
      k u.grown w.grown (s.station ▸ ok)
      (s.station ▸ u.use) (s.station ▸ w.use)
      u.active w.active

private lemma socket {C : Ac} [Abel C] {ι κ : Type} [Fintype ι] [Fintype κ]
    [Subsingleton ι] [Subsingleton κ] {X : ι → C} {Y : κ → C}
    {f : ∀ j i, Mor (X i) (Y j)} (i j) (h : (f j i).IsIso) :
    (bipro.matrix f).range = ⊤ := by
  have u : (bipro.entry (bipro.matrix f) j i).IsIso := by rwa [bipro.entry_matrix]
  unfold bipro.entry at u
  have u' := u.of_seq_right (bipro.singleton X i).inv_isIso
  exact (u'.of_seq_left (bipro.singleton Y j).hom_isIso).epic.range

variable (D)

def lead (p : Petition M) : Term I D := ⟨p.a.w, tag D p.a⟩

def brace (p : Petition M) : Challenge M (lead D p) where
  src := .one
  tgt := .one
  port _ := p.c.sheet 0
  dest _ := p.b.sheet 0
  via _ _ := p.d.mx
  aim _ := p.f.mx

variable {D}

def Full {d : Term I D} (ch : Challenge M d) (r : Reader M D)
    (c : Context M D) : Prop :=
  (bipro.matrix fun k j =>
    r.map (c.sheet * ch.port j) (c.sheet * ch.dest k) ((ch.via j k).wl c.sheet.box)).range = ⊤

/-- Bundle of pitch checks. -/
structure Checked (e : Edict M D ι) (H : Hedge M) (p : Petition M) (c : Context M D) :
    Prop where
  start : Visit e H c (p.a.root M)
  port : Visit e H c p.c
  dest : Visit e H c p.b
  full (r : Reader M D) : c.OK H.st → r.Verified e → Full (brace D p) r c
  second : H.Legal p.d

lemma Sun.check [Dendrite] {peel : Prop} (s : Sun e H T)
    (pre : c.pre = (root D x m).sheet M) (stamp : c.stamp.mark = m)
    (a : T.Asks H peel p) (tr : Trial H p x m) :
    Checked e H p c := by
  have u := s.pitch tr pre stamp a.c (tr.pink_c a) le_sup_right
  have w := s.pitch tr pre stamp a.b (tr.pink_b a) (le_sup_right.trans le_sup_left)
  have r : Identity p.d ∨ T.Sown H p.d := a.d.imp And.right And.right
  refine ⟨s.pitch tr pre stamp a.a.root (tr.pink_a a) (le_sup_left.trans le_sup_left),
    u,w,?_,r.elim (fun i => i.legal s.coherent) Sown.legal⟩
  intro rd ok v
  let : Subsingleton (brace D p).src := inferInstanceAs (Subsingleton Unit)
  let : Subsingleton (brace D p).tgt := inferInstanceAs (Subsingleton Unit)
  exact socket () () (s.unit ok v u w r :)

end Plumb

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
