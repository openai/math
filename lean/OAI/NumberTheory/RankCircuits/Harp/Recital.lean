/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Register
public import OAI.NumberTheory.RankCircuits.Harp.Fall
public import OAI.NumberTheory.RankCircuits.Harp.PaysRow
public import OAI.NumberTheory.RankCircuits.Flags.Drop

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096

namespace Arena.Loss

theorem Exposed.up {G g g' : Scale} {A : Arena G} {V : A.Obj}
    {L M : Loss V} {S : Set V.Aut} (e : Exposed g S L M) (h : g ≤ g') :
    Exposed g' S L M :=
  let ⟨a,_,p⟩ := e
  ⟨a,by rtrop,p⟩

end Arena.Loss

namespace Archive

open Arena Dynamo Harp
variable (z : Archive) [z.Ukulele]

open ScaleSeq Stencil MatTrop
variable {g : Scale} {r : Row} {t : ℝˢ} {X Y : z.Z.Pt}
  {Z : Pin → z.Z.Pt} {L : Loss z.Z}
  {v : Cols} {q : ℝˢ} {T : Pick z.E} {s : Stencil} {x y : Vec}

/-- State supporting a row form. -/
structure Recital (g : Scale) (r : Row) (t : ℝˢ) (X : z.Z.Pt) : Prop
    extends z.Resonates g (register z.E r t) X where
  zone : Zone g
  clock : |t| ≤ clockCap

/-- The range of recitals at a paid node, with exact peg pass. -/
structure StageRow (r : Row) (t : ℝˢ) (X : z.Z.Pt) : Prop where
  plays {g : Scale} : Zone g → z.Recital g r t X
  pen : z.penLoss r X = 0

abbrev rowBank (r : Row) (t : ℝˢ) := z.harp.dense (bank z.E r t)
abbrev rowSum (r : Row) (t : ℝˢ) := z.harp.dense (j z.E r t)
abbrev rowAx (r : Row) (t : ℝˢ) (x : Vec) := z.harp.dense (axial z.E r t x)
abbrev rowQuery (r : Row) (v : Cols) (T : Pick z.E) (q : ℝˢ) :=
  z.peep (oneRow z.E r v) T q

@[legal] theorem legal_rowBank : Legal z.rowBank := by unfold rowBank Instrument.dense; legal
@[legal] theorem legal_rowSum : Legal z.rowSum := by unfold rowSum Instrument.dense; legal
@[legal] theorem legal_rowAx : Legal z.rowAx := by unfold rowAx Instrument.dense; legal
@[legal] theorem legal_rowQuery : Legal z.rowQuery := by unfold rowQuery; legal

theorem register_plunk (r t) (u : Query z.E Col) :
    z.plunk (register z.E r t) u = z.rowQuery r u.vec u.test u.rate := by
  rw [plunk,register_rod]

theorem register_load (r) (ht : |t| ≤ clockCap) :
    z.poolLoad (register z.E r t) = (2 : topS.R) • z.rowBank r t := by
  rw [poolLoad_eq,rowBank,bank,Instrument.dense,Instrument.band_sum]
  congr 2; funext i
  simp only [register_rate,register_root]
  rw [← axis_rate,← axis_rod]
  exact (z.dense_stem r ht (axis_sized i)).symm

variable {z}

theorem Venue.up (v : z.Venue registerScale Z) (c : Zone g) : z.Venue g Z :=
  let ⟨_,m,b,r⟩ := v.studio
  let ⟨a,p,_,d⟩ := b
  ⟨⟨by trop,m.mono c.1,⟨a,p,by trop,d⟩,r⟩,v.gentle⟩

theorem Venue.recital [z.PitchEngine] (v : z.Venue g Z) (c : Zone g) (ht : |t| ≤ clockCap)
    (e : Loss.Exposed g z.sounds (z.rowBank r t) L) (w) :
    z.Recital g r t (L.prox w Z) := by
  refine ⟨v.resonates (register_ready c ht) ?_ w,c,ht⟩
  rw [z.register_load _ ht]; exact e.scale_left (by rtrop)

theorem PaysRow.stage [z.PitchEngine] (h : z.PaysRow r t L)
    (v : z.Venue registerScale Z) (w) :
    z.StageRow r t (L.prox w Z) := by
  refine ⟨fun c => (v.up c).recital c h.clock (h.exposed.up c.1) w,h.pen w ?_⟩
  obtain ⟨_,_,_,b⟩ := v.studio.box
  exact fun i => (b i).mono (by rtrop)

theorem Recital.response (h : z.Recital g r t X) (s : Spans z.E g r t v q) (p : Priced T) :
    Loss.Responsive g z.sounds (z.rowQuery r v T q) X := by
  have a := h.plays ((register_valid h.zone (Query.mk v T q)).mpr (by simpa using And.intro s p))
  simpa only [register_plunk,Query.vec_mk,Query.test_mk,Query.rate_mk] using a

namespace StageRow

theorem recital (h : z.StageRow r t X) : z.Recital gS r t X := h.plays zone_gS

theorem clock (h : z.StageRow r t X) : |t| ≤ clockCap := h.recital.clock

theorem railed (h : z.StageRow r t X) : X.box rail := by
  obtain ⟨_,_,b⟩ := (h.plays (show Zone registerScale by trop)).fits
  exact b.mono (by rtrop)

private theorem bassTiny {u : ℝˢ} (h : u ≺ₐ[S] 1) : bass.Tiny u := by trop

theorem bassRow (h : z.StageRow r t X) :
    z.Bass (register z.E r t) X := by
  refine ⟨h.recital.toResonates,fun i => ?_,fun i => ?_⟩
  · rw [register_rate,← axis_rate]; exact bassTiny (rate_bounds (axis_sized _) _ _ h.clock).2
  rw [register_root]
  exact (z.penLoss_zero _ _).mp h.pen i

theorem leash [z.RichHarp] (h : z.StageRow r t X) (b : BassMod v) :
    gS.Tiny (z.leash (oneRow z.E r v) X).val := by
  simpa only [register_rod] using h.bassRow.leash b

end StageRow

end Archive
end OAI.NumberTheory.RankCircuits
