module

public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Tack
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Nocturne
public import OAI.NumberTheory.Langlands.LatticeModifications.Solstice

/-! # Attaching observations on narrow bills

We witness retakes via `Tack`: a reading (on live vertices), included monically
into the value ultraproduct, with range prescribed by a sequence of subobjects.
Use year-local definitions (dummy unit index) to make locality manifest,
avoiding excessive unfolding.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply PIT Emission

variable {I J : Type}

namespace PIT

variable {M : Machine I} {U : UFrame I} {D : Type}

/-- Unit-year convention for literal reindexing. -/
def Office.dayFile (M : Machine I) (i : I) (w : Tokens) : Slip M i :=
  let e := file (M.retake (fun _ => i)) () w
  ⟨e.root,e.rest,e.fee⟩

def Office.dayForms (M : Machine I) (a : Batch M.N) : Receipts M a :=
  fun i j => dayFile M i (word ((a i).term j))

def noonCut (M : Machine Unit) (p : Lamps M) (q : Plate p) (b : Batch M.N) :=
  q.claim (Office.forms M b) ()

abbrev Office.dayRoom (o : Office M D) (p : Sheet M.N D) (i) :=
  noonCut (M.retake (fun _ => i)) (fun _ => o.lamp i)
    (fun _ => (o.rate p false).cut i) (fun _ => p.box i)

def sunshine (M : Machine Unit) (v : Viewer M) (p : Batch M.N) := v.obj p ()
def rainbow (M : Machine Unit) (v : Viewer M) (p q : Batch M.N) (f : MX M p q) :=
  v.map f ()
abbrev Viewer.glare (v : Viewer M) (p : Batch M.N) (i) :=
  sunshine (M.retake (fun _ => i)) ⟨fun _ => v.lamp i, fun _ => v.mask i⟩ (fun _ => p i)
abbrev Viewer.shine (v : Viewer M) {p q} (f : MX M p q) (i) :=
  rainbow (M.retake (fun _ => i)) ⟨fun _ => v.lamp i, fun _ => v.mask i⟩
    (fun _ => p i) (fun _ => q i) (fun _ => f.val i)

lemma Office.dayRoom_eq (o : Office M D) (p : Sheet M.N D) :
    o.dayRoom p = (o.rate p false).claim (Office.dayForms M p.box) := rfl

lemma Wealth.dayFile_valid (h : Wealth M) (i : I) {w : Tokens} (pos : 0 ≤ w.width) :
    (Office.dayFile M i w).Valid w :=
  let v := Office.file_valid (M := M.retake (fun _ => i)) (i := ()) (h i) pos
  ⟨v.principal,v.rest,v.mint⟩

lemma Wealth.dayForms_valid (h : Wealth M) {a : Batch M.N} (g : OnBook U a) :
    Receipts.Valid U (Office.dayForms M a) :=
  g.mono fun i e j => h.dayFile_valid i (e j)

end PIT

namespace XP.Torches

open _root_.CategoryTheory Lab DG Probe

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {U : UFrame I} {V : UFrame J}
    {S : Theme I} {x : Years K S} {p : x.Buttons} {s : ℕ → ℕ}
    {t : Narrow x} {F : Face} {a : ℚ} {m : S.Records}
    {σ : Type} [Finite σ] {d : σ → ℕ} {l : Stencil σ (Option F)}
    {r : ℝ} {z : Abacus (x.machine m) ℚ (Line ℚ d)}

abbrev dyes (x : Years K S) (i : I) := (x i).lamp.H
abbrev lampHouse (U : UFrame I) (x : Years K S) := Heart.step U (dyes x)
abbrev ambient (x : Years K S) (m : S.Records) (w : Sheet (x.machine m).N ℚ) :=
  (x.viewer m).glare w.box

structure Beacon (t : Narrow x) (U : UFrame I) (F : Face) (a : ℚ) (m : S.Records)
    (L : AF (t.bill U F a m).reader.heart.C (lampHouse U x).C) where
  scales : L.Scales 1
  pin (w) : Valuable (M := x.machine m) (m.station U F) (head F a) w →
    Heart.Tack U (dyes x) (L ((t.bill U F a m).reader.obj w)) (ambient x m w)
      ((t.office F a m).dayRoom w)
  square (w w' h h' f) : (((t.office F a m).lease (m.station U F)).pass false w w' f) →
    (pin w h).Sq (pin w' h') (L.map ((t.bill U F a m).reader.map _ _ f)) ((x.viewer m).shine f)

abbrev Effect (t : Narrow x) (U : UFrame I) (F : Face) (a : ℚ) (m : S.Records) :=
  AF (t.bill U F a m).reader.heart.C (lampHouse U x).C

abbrev pane (t : Narrow x) (U : UFrame I) (F : Face) (a : ℚ) (m : S.Records)
    (L : t.Effect U F a m) (z : Abacus (x.machine m) ℚ (Line ℚ d)) :=
  (z.roll (t.bill U F a m)).post L.inRoll

structure Wick (t : Narrow x) (U : UFrame I) (F : Face) (a : ℚ) (m : S.Records)
    (z : Abacus (x.machine m) ℚ (Line ℚ d)) (L : t.Effect U F a m)
    extends t.Beacon U F a m L where
  lease : z.Leased (t.bill U F a m) (.id _) (t.office F a m)
  value {c v} : (t.pane U F a m L z).live c v →
    Valuable (M := x.machine m) (m.station U F) (head F a) (z.plate (t.bill U F a m) c v)

namespace Wick
variable {L : t.Effect U F a m} (w : t.Wick U F a m z L)

abbrev beam {c v} (h : (t.pane U F a m L z).live c v) := w.pin _ (w.value h)

omit [Finite σ]

lemma map {c v v'} (f : v ⟶ v') (h h') :
    (w.beam h).Sq (w.beam h')
      ((t.pane U F a m L z).map c f)
      ((x.viewer m).shine (z.nav (t.bill U F a m) c f)) :=
  w.square _ _ _ _ _ (w.lease.nav c f h h')

lemma stroke {c c'} (e : (t.bill U F a m).seeds.edge c c') (v h h') :
    (w.beam h).Sq (w.beam h')
      ((t.pane U F a m L z).stroke e v)
      ((x.viewer m).shine (z.stroke (t.bill U F a m) e v)) :=
  w.square _ _ _ _ _ (w.lease.stroke e v h h')

end Wick
namespace Backed

variable [Service] [OpenWater] [HarborCore] [Bare.Hand] (g : t.Backed U F a m p s)

def beacon : t.Beacon U F a m g.mono.see where
  scales := g.mono.scales
  pin _ h :=
    ⟨g.mono.ok h, g.mono.ι h, g.mono.monic h,
      by rw [Office.dayRoom_eq]
         exact g.mono.claim h _ (g.choose_spec.aboard.toFoundation.wealth.dayForms_valid h.swarm.onBook)⟩
  square _ _ h h' f := g.mono.lease_natural h h' f

include g in
lemma wick [SwitchgearAPI] (v : z.Valid (t.bill U F a m) l r (.id _)) :
    ∃ L, Nonempty (t.Wick U F a m z L) :=
  let o := g.monitor v
  ⟨_,⟨g.beacon,⟨fun c _ _ f => o.nav c f,o.edge⟩,o.valuable⟩⟩

end Backed

section

variable {ν : V.Reindex U} {L : t.Effect U F a m} (w : t.Wick U F a m z L)
    {R : (t.pull ν).Effect V F a (m.pull ν)}
    (v : (t.pull ν).Wick V F a (m.pull ν) (z.retake ν) R)

def reprisePane :
    (((t.pull ν).pane V F a (m.pull ν) R (z.retake ν)).pre
      ((x.reprise ν F m).seeds (head F a).eff)).Match
      ((t.pane U F a m L z).post (ν.ranked fun i => (dyes x i).C).inRoll) where
  live h := h
  iso c k h :=
    let d := ((x.reprise ν F m).seeds (head F a).eff).obj c
    let e := (v.beam (c := d) (v := k) h).iso ((w.beam (c := c) (v := k) h).rank ν)
    ⟨e.hom,e.inv,e.hom_inv,e.inv_hom⟩
  test c _ _ f i j :=
    let d := ((x.reprise ν F m).seeds (head F a).eff).obj c
    (v.map (c := d) f i j).iso ((w.map (c := c) f i j).rank ν)
  edge e k i j := by
    have h := v.stroke (((x.reprise ν F m).seeds (head F a).eff).map e) k i j
    have r := (w.stroke e k i j).rank ν
    cases e <;> exact h.iso r

include w v
omit [Finite σ] in
lemma again_fair :
    Fairs (t := t) (u := t.pull ν) (n := m.pull ν)
      ((x.reprise ν F m).seeds (head F a).eff) z (z.retake ν) 1 1 1 :=
  ⟨lampHouse V (x.pull ν),_,_,1,1,w.scales.one_seq (ν.ranked_scales _),v.scales,
    one_pos,one_pos,⟨reprisePane w v⟩,by norm_num⟩

end
end XP.Torches

namespace XP

lemma riseLaw [Service] [SwitchgearAPI] [HarborCore] [OpenWater]
    [LoginLaw] [Bare.Hand] [CanvasLaw] [CastLaw] [Test.RFLaw] [Forge.DialLaw] :
    RiseLaw where
  wide h g s z := Torches.Wide.lift h g s z
  echo c h g z := Torches.echo_pair c h g (by
    intro σ _ d f b u v
    obtain ⟨_,⟨a⟩⟩ := h.wick u
    obtain ⟨_,⟨a'⟩⟩ := g.wick v
    exact Torches.again_fair a a') z

end XP
end OAI.NumberTheory.Langlands.LatticeModifications
