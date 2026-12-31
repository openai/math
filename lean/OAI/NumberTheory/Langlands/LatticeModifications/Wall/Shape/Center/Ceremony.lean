module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.FestivalProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Tiara
public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment.API
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Beacon

/-!
# Service criterion for a marker
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

variable {R : Roster} {S : Shape R}

open AG Space Reservoir Rialto
open scoped Flume

variable {c : S.Center} {z : c.Quill} {s : c.Pavilion} {q : c.Ink}
  [Flume] [TileOrientation R.p R.k R.n R.E]
  [ChainOrientation R.p R.k R.n R.E] [JetOrientation R.p R.k R.n R.E]
  [MarkerOrientation R.p R.k R.n R.E] [ChernAPI R.k]
  [ReelBase R] [ReelLegend R]
  {l : ℕ} (d : c.Radium l) (t : c.Tiara z q) (j : c.Jamboree z s q)

/-- Marker service compatible with a bare chronicle. -/
structure Ceremony (k : c.Chronicle) : Prop where
  braided : j.flare.Braided t.B
  form : j.flare.form = t.pattern.form k.market.form
  tour : j.flare.Tour
  pos : 0 < j.flare.aperture
  serve {A : Ordnance S} :
    A.Usable → A.Epoch → ∀ u n, k.market.Trade A () n →
      j.flare.toBrocade.Trade A u n ∧
      ∀ {σ : Type} [Finite σ] (y : Dial S σ), y.Valid → ∀ v, y.Lifts v →
        j.flare.toBrocade.Inset k.market A y () u n v t.B ∧
        j.flare.toBrocade.Thin A y u n v z.m ∧
        j.flare.Crested A y u n v j.flare.base.readTint

variable [MarkActionLaws R.p R.k R.n R.E] [WTProgram R]
  [AmberAPI R] [Moment.ReelAPI S]

lemma Radium.marked (tr : d.chronicle.Treasure) (h : Ceremony t j d.chronicle)
    {r} (w : wellspring.Fits r) :
    j.flare.Festival r ∧ j.flare.BlueAmber d.chronicle := by
  have blue := h.braided.blueAmber (d.twilled tr.blue)
  have lace : j.flare.Laced d.chronicle t.B := by
    intro A u a i n
    have tw := d.twilled_of_usable tr.blue A n u a
    obtain ⟨trade,earn⟩ := h.serve u a i n tw.trade
    refine ⟨tw, trade, ?_⟩
    intro _ _ y hy v hv
    obtain ⟨x,_,z⟩ := earn y hy v hv
    exact ⟨x,.inr z⟩
  obtain ⟨y,hy,v,hv⟩ := full_dial S
  have kit {A : Ordnance S} (u : A.Usable) (a : A.Epoch) (i n) :
      Moment.Kit t.pattern d.chronicle.market j.flare.toBrocade A y v () i n := by
    have tw := d.twilled_of_usable tr.blue A n u a
    obtain ⟨trade,earn⟩ := h.serve u a i n tw.trade
    obtain ⟨inset,thin,_⟩ := earn y hy v hv
    exact ⟨t.sound,h.form,hy,hv,tw.trade,trade,
      AmberAPI.folded tw u.portrait a hy hv,inset,(by rw [t.m]; exact thin)⟩
  exact ⟨{
    tour := h.tour
    weave_homog := h.braided.weave_homog
    amber := AmberAPI.amber h.braided lace
    blue := ⟨_,tr.blue,blue⟩
    ready := {
      pos := h.pos
      trade A i n u a := (kit u a i n).trade
      prize {A} i n {ν} {a} u acc X := by
        obtain ⟨forge,eq⟩ := w.takes acc
        rw [eq]
        have bal := (w.average acc).toBalanced
        exact Moment.ReelAPI.prize (kit u a i n) a forge bal
          (tr.prize (.inl u.solid) a.body forge bal) X
    }
    jets := by
      intro A u a _ ν bal pos g F vv pen lift i n
      exact Moment.ReelAPI.burst (kit u a i n) a F vv pen lift bal
        (tr.burst pos (.inl u.solid) bal F vv)
  },blue⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
