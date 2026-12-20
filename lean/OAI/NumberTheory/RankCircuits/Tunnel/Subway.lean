/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Tunnel.Gantry
public import OAI.NumberTheory.RankCircuits.Backpost.Couples

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Tunnel
open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {κD : HX.Sig G} {D : HX G κD} {V : C.View g} {W : D.View g}

namespace Bar
open Arena

def track (b : Bar V W) (k : b.Good) : Track V W where
  Ticket := b.Ticket
  nonneg := k.nonneg
  zero := b.zero
  shift := k.shift
  add e e' := ⟨_,k.ticket_add e e',le_rfl⟩
  scale e _ p := k.scale e p.le
  sort := k.ticket_sort
  owe_zero e e' := (k.owe0 e e').symm

variable [C.FullStock] [D.Wealth] [Fact (g < G)]

section
variable {I : NSA.Obj.{3}} {v : I → C.View g} {w : I → D.View g}
    {b : ∀ i, Bar (v i) (w i)}

theorem forward (r : Ready b) (k : ∀ i, (b i).Good)
    {p : ∀ i, (v i).Pt} (l : Legal p) :
    (Testable I → Track.Runs (fun i => ((b i).track (k i))) p) ∧
    (Richly p → Track.Pays (fun i => ((b i).track (k i))) p) := by
  suffices rich_case : Richly p → (Testable I → Track.Runs (fun i => ((b i).track (k i))) p) ∧
      Track.Pays (fun i => ((b i).track (k i))) p from
    ⟨fun t => (rich_case (by rich [r.left])).1 t, fun h => (rich_case h).2⟩
  intro hp
  obtain ⟨a,n,e⟩ := Pt.bounded_large r.left.legal l
  have h := optimize Fact.out r k
    (fun i x _ => x.d (p i)^2 /2) (by rich) n (fun i x _ => by
      have := x.d_clip (p i) a; rw [(e i).clip] at this; cash) (by rich)
  constructor
  · intro _
    obtain ⟨_,_,_,lx,ly,lc,h⟩ := h.solved
    exact ⟨_,_,_,lx,ly,lc,fun i => ⟨(h i).ticket,fun t => (h i).le t⟩⟩
  · exact fun _ _ _ u => h.penalty _ _ _ (fun i => ⟨(u i).ticket,fun t => (u i).le t⟩)

theorem backward (r : Ready b) (k : ∀ i, (b i).Good)
    {p : ∀ i, (w i).Pt} (l : Legal p) :
    (Testable I → Track.Runs (fun i => ((b i).track (k i)).symm) p) ∧
    (Richly p → Track.Pays (fun i => ((b i).track (k i)).symm) p) := by
  suffices rich_case : Richly p → (Testable I → Track.Runs (fun i => ((b i).track (k i)).symm) p) ∧
      Track.Pays (fun i => ((b i).track (k i)).symm) p from
    ⟨fun t => (rich_case (by rich [r.right])).1 t, fun h => (rich_case h).2⟩
  intro hp
  obtain ⟨a,n,e⟩ := Pt.bounded_large r.right.legal l
  have h := optimize Fact.out r k
    (fun i _ x => x.d (p i)^2 /2) (by rich) n (fun i _ x => by
      have := x.d_clip (p i) a; rw [(e i).clip] at this; cash) (by rich)
  constructor
  · intro _
    obtain ⟨_,_,_,lx,ly,lc,h⟩ := h.solved
    exact ⟨_,_,_,ly,lx,lc,fun i => ⟨(h i).ticket,fun t => (h i).le t⟩⟩
  · exact fun _ _ _ u => h.penalty _ _ _ (fun i => ⟨(u i).ticket,fun t => (u i).le t⟩)

end

def tube (b : Bar V W) (k : b.Good) (r : Ready (fun _ : Probe.solo => b)) : Tube V W where
  toTrack := b.track k
  forward _ _ l := (forward (r.pull (fun _ => std .unit)) (fun _ => k) l).1 inferInstance
  backward _ _ l := (backward (r.pull (fun _ => std .unit)) (fun _ => k) l).1 inferInstance
  pays _ _ h := (forward (r.pull (fun _ => std .unit)) (fun _ => k) h.legal).2 h
  pays' _ _ h := (backward (r.pull (fun _ => std .unit)) (fun _ => k) h.legal).2 h

theorem plot_tube {I : Probe} {v : I → C.View g} {w : I → D.View g}
    {b : ∀ i, Bar (v i) (w i)} (h : Ready b)
    {k : ∀ i, (b i).Good} {r : ∀ i, Ready (fun _ : Probe.solo => b i)} :
    Plot (fun i => (b i).tube (k i) (r i)) :=
  Tube.plot _
    (fun _ u _ l => (forward (h.pull u) (fun j => k (u j)) l).1 inferInstance)
    (fun _ u _ l => (backward (h.pull u) (fun j => k (u j)) l).1 inferInstance)
    (fun _ u _ m => (forward (h.pull u) (fun j => k (u j)) m.legal).2 m)
    (fun _ u _ m => (backward (h.pull u) (fun j => k (u j)) m.legal).2 m)

end Bar
end OAI.NumberTheory.RankCircuits.Tunnel
