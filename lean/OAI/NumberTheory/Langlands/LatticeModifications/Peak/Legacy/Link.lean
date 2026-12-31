module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Legacy

/-!
# Legacy honoring: generated relations lift too
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Filter Cube


namespace Legacy

variable {I : Type} {B : Machine I} {D D' : Type} [AddCommGroup D] [AddCommGroup D']
  {R : Turret} {n : ℕ} (l : Legacy R B D D')

-- Retag a board while preserving boxes and edges.
@[instance_reducible]
private def tagged (x : Board B D n) (t : Vtx n → Entry I D) : Board B D n where
  obj s := ⟨(x.obj s).box,t s⟩
  map := x.map

theorem board_convoy (c : Convoy B D n) :
    l.board c.board = (l.convoy c).board :=
  congrArg (tagged (l.board c.board)) (show
    (fun s : Vtx n => l.entry (c.base.tag + level s • c.fee)) =
     fun s => l.entry c.base.tag + level s • l.entry c.fee by
       funext s; rw [map_add,map_nsmul])

theorem board_wl (p) (x : Board B D n) :
    l.board (x.wl p) = (l.board x).wl (l.sheet p) :=
  congrArg (tagged (l.board (x.wl p)))
    (funext (fun s => map_add l.entry p.tag (x.obj s).tag))

theorem board_relief (d : Fin n → D) :
    l.board (reliefBoard B d) = reliefBoard _ (l.yaw ∘ d) := by
  suffices t : (fun s => l.entry (((reliefBoard B d).obj s).tag)) =
    fun s => ((reliefBoard (R.machine B) (l.yaw ∘ d)).obj s).tag from
    congrArg (tagged (l.board (reliefBoard B d))) t
  funext s
  refine Entry.ext rfl rfl ?_
  change l.yaw (-∑ j, if s j then d j else 0) =
    -∑ j, if s j then l.yaw (d j) else 0
  simp [apply_ite l.yaw]

namespace Link
variable {l} {ι ι' : Type} {e : Edict B D ι} {E : Edict (R.machine B) D' ι'}
  (h : l.Link e E)
include h

theorem tendsto : Tendsto Prod.snd E.st.U.f e.st.U.f := by
  rw [h.frame]; exact (UFrame.prodSnd _ _).tendsto

theorem same {p q} {f g : MX B p q} (a : f.Same e.st.U g) :
    (l.act f).Same E.st.U (l.act g) :=
  (h.tendsto.eventually a).mono fun _ k _ => k _

theorem rank (p : Batch _) :
    PIT.rank _ E.st.U (R.parcel B p) = PIT.rank B e.st.U p := by
  unfold PIT.rank limUnder
  have eq : Filter.map Prod.snd E.st.U.f = e.st.U.f := e.st.U.ultra.unique h.tendsto
  rw [← eq, Filter.map_map]
  rfl

theorem candidate (c : Convoy B D n) (a : e.loom.Candidate c) :
    E.loom.Candidate (l.convoy c) where
  ok s := by rw [← board_convoy]; exact h.obj (a.ok s)
  legal e := by rw [← board_convoy]; exact h.legal (a.legal e)
  motion := h.motion c a
  sound := (h.tendsto.eventually a.sound).mono fun _ k j =>
    let h0 := (k j).1
    ⟨⟨h0.rank,h0.bot,fun _ => h0.id _,fun _ => h0.seq _⟩, (k j).2⟩

theorem extr {b p q f} (a : e.Extra b p q f) (hq : e.program.ok q) :
    E.Extra b (l.sheet p) (l.sheet q) (l.act f) := by
  cases a with
  | shot a =>
    change E.Extra _ ⟨_,l.entry 0⟩ _ _
    rw [map_zero]
    exact .shot (h.shot hq a)
  | @relief d a =>
    change E.Extra _ ⟨_,l.entry 0⟩ ⟨_,Entry.pure (l.yaw (-d))⟩ _
    rw [map_zero,map_neg]
    exact .relief (h.relief a)

theorem invite {b p q f} (a : e.program.inv b p q f) (hq : e.program.ok q) :
    E.program.inv b (l.sheet p) (l.sheet q) (l.act f) := by
  refine ⟨?_,h.legal a.2⟩
  cases a.1 with
  | static t v =>
    exact .static (congrArg l.entry t)
      ((h.tendsto.eventually v).mono fun _ k _ => k _)
  | @convoy _ c g s t u =>
    change E.loom.Inv false ((l.board c.board).obj s) ((l.board c.board).obj t)
      ((l.board c.board).map u)
    rw [board_convoy]
    exact .convoy _ (h.candidate c g) u
  | extra a => exact .extra (h.extr a hq)

/-- Inclusion of generated traffic (on packets; only target ok needed). -/
theorem go {b p q f} (a : e.program.Go b p q f) (hq : e.program.ok q) :
    E.program.Go b (l.sheet p) (l.sheet q) (l.act f) := by
  induction a with
  | invited a => exact .invited (h.invite a hq)
  | soft _ ih => exact .soft (ih hq)
  | id => exact Program.Go.id _
  | zero a => exact .zero (h.same a)
  | add _ _ i j => exact .add (i hq) (j hq)
  | smul c _ i => exact .smul c (i hq)
  | seq ok _ _ i j => exact .seq (h.obj ok) (i ok) (j hq)
  | @wl _ p q f r x y z _ i =>
    change E.program.Go _ ⟨_,l.entry (r.tag+p.tag)⟩ ⟨_,l.entry (r.tag+q.tag)⟩ _
    rw [map_add,map_add]
    exact .wl (h.obj x) (h.obj y) (h.obj z) (i y)

theorem runs {x : Board B D n} (a : e.program.Runs x) :
    E.program.Runs (l.board x) where
  ok s := h.obj (a.ok s)
  go b := h.go (a.go b) (a.ok _)
  comm := ⟨fun s => h.same (a.comm.id s),fun p q => h.same (a.comm.seq p q)⟩

theorem cube {x : Board B D n} (a : e.program.cube x) :
    E.program.cube (l.board x) := by
  rcases a with ⟨w,v⟩ | ⟨c,g,rfl⟩ | ⟨d,g,rfl⟩
  · exact .inl ⟨w, (h.rank (x.obj ⊥).box).trans v⟩
  · exact .inr (.inl ⟨l.convoy c,h.candidate c g,l.board_convoy c⟩)
  · exact .inr (.inr ⟨_,h.apart g,l.board_relief d⟩)

/-- Inclusion of generated tiles. -/
theorem tile {x : Board B D n} (a : e.program.Tile x) : E.program.Tile (l.board x) := by
  induction a with
  | root r c => exact .root (h.runs r) (h.cube c)
  | wl r o _ i =>
    rw [board_wl]
    exact .wl (h.runs r) (h.obj o) i

end Link
end Legacy
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
