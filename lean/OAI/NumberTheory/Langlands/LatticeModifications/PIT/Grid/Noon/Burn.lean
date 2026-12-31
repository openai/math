module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon.Net
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Program.Pack
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MX
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Packet
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage

/-!
# The Burn certificate and tensor stability

Part of the grid construction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon

open Supply Filter
open scoped Ac Topology

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {e : Edict M D ι} {n : ℕ}

/-- Tile relations, transported across trimming equivalences. The key invariant
for tensoring cubes: these transports survive any further fresh left whiskering. -/
inductive Burn (e : Edict M D ι) : Board M D n → Prop where
  | tile {X} : e.program.Tile X → Burn e X
  | via {X Y} (runs : e.program.Runs X) (burn : Burn e X)
      (f : ∀ s, MX M (X.obj s).box (Y.obj s).box)
      (trim : ∀ s, Trim e (X.obj s) (Y.obj s) (f s))
      (square : ∀ {s t} (le : s ≤ t),
        ((X.map le).seq (f t)).Same e.st.U ((f s).seq (Y.map le))) :
      Burn e Y

variable {p q z : Sheet M.N D}

theorem parcel (hp : e.program.ok p) : Parcel M e.st e.roles p :=
  (show e.loom.OK p from hp).toParcel

theorem ok_mul (hp : e.program.ok p) (hq : e.program.ok q)
    (fr : Fresh e.st.U p.box q.box) :
    e.program.ok (p*q) :=
  ⟨(parcel hp).mul (parcel hq) fr, trivial⟩

theorem rank_mul (hp : e.program.ok p) (hq : e.program.ok q) :
    rank M e.st.U (p*q).box = rank M e.st.U p.box * rank M e.st.U q.box :=
  (parcel hp).rank_mul (parcel hq)

theorem fresh_symm {p q : Batch M.N} {U : UFrame I} (fr : Fresh U p q) :
    Fresh U q p := fr.mono fun _ d => d.symm

omit [AddCommGroup D] in
theorem Trace.fresh (t : Trace e p q) (fr : Fresh e.st.U z.box q.box) :
    Fresh e.st.U z.box p.box := by
  filter_upwards [t, fr] with i hi d
  apply d.mono_right
  apply Batch.use_subset
  intro x
  obtain ⟨y,hy⟩ := hi x
  unfold word
  rw [hy]
  exact q.box.subset_use i y

theorem Trace.wl (t : Trace e p q) (z) : Trace e (z*p) (z*q) := by
  filter_upwards [t] with i hi
  rintro ⟨w,x⟩
  obtain ⟨y,hy⟩ := hi x
  exact ⟨(w,y), congrArg (((z.box i).term w).g + ·) hy⟩

theorem Trim.wl {f} (t : Trim e p q f)
    (hp : e.program.ok p) (hq : e.program.ok q)
    (hz : e.program.ok z) (fr : Fresh e.st.U z.box q.box) :
    Trim e (z*p) (z*q) (f.wl z.box) := by
  obtain ⟨g, go, fg, gf⟩ := t.inverse
  refine ⟨t.trace.wl z, t.go.wl hp hq hz, g.wl z.box, go.wl hq hp hz, ?_, ?_⟩
  · have eq := fg.wl z.box
    rwa [MX.wl_seq, MX.wl_id] at eq
  rcases gf with gf | ⟨r,a,b,hr,tr,zero,ag,bg,gf⟩
  · have eq := gf.wl z.box
    rw [MX.wl_seq, MX.wl_id] at eq
    exact .inl eq
  · have eq := gf.wl z.box
    rw [MX.wl_add, MX.wl_seq, MX.wl_seq, MX.wl_id] at eq
    exact .inr ⟨z*r, a.wl z.box, b.wl z.box, ok_mul hz hr (tr.fresh fr), tr.wl z,
      by rw [rank_mul hz hr, zero, mul_zero], ag.wl hq hr hz, bg.wl hr hq hz, eq⟩

variable {X : Board M D n}

theorem runs_wl (run : e.program.Runs X)
    (hz : e.program.ok z) (fr : ∀ s, Fresh e.st.U z.box (X.obj s).box) :
    e.program.Runs (X.wl z) :=
  run.wl hz fun s => ok_mul hz (run.ok s) (fr s)

theorem Burn.wl (h : Burn e X) (run : e.program.Runs X)
    (hz : e.program.ok z) (fr : ∀ s, Fresh e.st.U z.box (X.obj s).box) :
    Burn e (X.wl z) := by
  induction h with
  | tile b => exact .tile (.wl run hz b)
  | @via A B runs _ f trim square ih =>
    have fr' (s) := (trim s).trace.fresh (fr s)
    refine .via (runs_wl runs hz fr') (ih runs fr') (fun s => (f s).wl z.box)
      (fun s => (trim s).wl (runs.ok s) (run.ok s) hz (fr s)) ?_
    intro s t le
    have eq := (square le).wl z.box
    rwa [MX.wl_seq, MX.wl_seq] at eq

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon

open Supply Filter
open scoped Ac Topology

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {e : Edict M D ι} {n : ℕ}

open Cube

/-- External product arrow. -/
@[instance_reducible]
def pair {p q r s : Batch M.N} (f : MX M p q) (g : MX M r s) :
    MX M (p.mul r) (q.mul s) :=
  (f.wr r).seq (g.wl q)

lemma pair_same {p q r s : Batch M.N} {f f' : MX M p q} {g g' : MX M r s} {U}
    (hf : f.Same U f') (hg : g.Same U g') :
    (pair f g).Same U (pair f' g') :=
  (hf.wr _).seq (hg.wl _)

lemma pair_id (p r : Batch M.N) : pair (MX.id M p) (MX.id M r) = MX.id _ _ := by
  rw [pair, MX.wr_id, MX.wl_id, MX.id_seq]

/-- External product board. -/
@[instance_reducible]
def join (X Y : Board M D n) : Board M D n where
  obj s := X.obj s * Y.obj s
  map le := pair (X.map le) (Y.map le)

/-- Idle board: literally constant on objects, identity arrows up to eventual equality. -/
inductive Idle (e : Edict M D ι) : Board M D n → Prop where
  | stop (p : Sheet M.N D) (f : ∀ {s t : Vtx n}, s ≤ t → MX M p.box p.box)
      (same : ∀ {s t} (le : s ≤ t), (f le).Same e.st.U (.id _ _)) :
      Idle e ⟨fun _ => p, f⟩

variable {X Y : Board M D n}

lemma Idle.join (hx : Idle e X) (hy : Idle e Y) : Idle e (join X Y) := by
  obtain ⟨p,f,fx⟩ := hx
  obtain ⟨q,g,gy⟩ := hy
  refine .stop (p*q) (fun le => pair (f le) (g le)) ?_
  intro s t le
  have h := pair_same (fx le) (gy le)
  rwa [pair_id] at h

private lemma trim_id (p : Sheet M.N D) : Trim e p p (.id _ _) :=
  ⟨Eventually.of_forall (fun _ x => ⟨x,rfl⟩), .id _, .id _ _, .id _,
    by rw [MX.id_seq], .inl (by rw [MX.id_seq])⟩

lemma burn_join_right (hx : Idle e X) (hy : Burn e Y)
    (xr : e.program.Runs X) (yr : e.program.Runs Y)
    (fr : ∀ s, Fresh e.st.U (X.obj s).box (Y.obj s).box) :
    Burn e (join X Y) := by
  obtain ⟨p, f, fx⟩ := hx
  have hp : e.program.ok p := xr.ok ⊥
  refine .via (runs_wl yr hp fr) (hy.wl yr hp fr) (fun _ => .id _ _) (fun _ => trim_id _) ?_
  intro s t le
  change (((Y.map le).wl p.box).seq (MX.id _ _)).Same e.st.U
    ((MX.id _ _).seq (pair (f le) (Y.map le)))
  rw [MX.seq_id, MX.id_seq]
  have h := pair_same (fx le).symm (.refl (Y.map le))
  rwa [pair, MX.wr_id, MX.id_seq] at h

private lemma trim_braid (a : e.Basic) (p q : Sheet M.N D) :
    Trim e (p*q) (q*p) (Rib.braid p.box q.box).hom := by
  have pass := Loom.braid a.good p q
  let d := Rib.braid p.box q.box
  have tr : Trace e (p*q) (q*p) :=
    Eventually.of_forall fun _ xy => ⟨(xy.2,xy.1), add_comm _ _⟩
  have f : (d.hom.seq d.inv).Same e.st.U (.id _ _) := by rw [Rib.hom_inv]
  have g : (d.inv.seq d.hom).Same e.st.U (.id _ _) := by rw [Rib.inv_hom]
  exact ⟨tr,pass.1,_,pass.2,f,.inl g⟩

lemma burn_join_left (a : e.Basic) (hx : Burn e X) (hy : Idle e Y)
    (xr : e.program.Runs X) (yr : e.program.Runs Y)
    (fr : ∀ s, Fresh e.st.U (X.obj s).box (Y.obj s).box) :
    Burn e (join X Y) := by
  obtain ⟨p,g,gy⟩ := hy
  have hp : e.program.ok p := yr.ok ⊥
  have fp (s) : Fresh e.st.U p.box (X.obj s).box := fresh_symm (fr s)
  refine .via (runs_wl xr hp fp) (hx.wl xr hp fp)
    (fun s => (Rib.braid p.box (X.obj s).box).hom)
    (fun s => trim_braid a p (X.obj s)) ?_
  intro s t le
  have h := pair_same (.refl (X.map le)) (gy le).symm
  rw [pair, MX.wl_id, MX.seq_id] at h
  have h' := (MX.Same.refl (Rib.braid p.box _).hom).seq h
  rwa [Rib.braid_right] at h'

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon
