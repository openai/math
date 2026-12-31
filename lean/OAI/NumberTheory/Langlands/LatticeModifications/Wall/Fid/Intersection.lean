module

public import OAI.NumberTheory.Langlands.FidVisible
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Point
public import OAI.NumberTheory.Langlands.AG.GD.TilePort
import OAI.NumberTheory.Langlands.AG.Cup.TallyBuild

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open _root_.CategoryTheory AG Space

variable {R : Roster} [ChartDimAPI R.k] {S : Shape R} {O : Layer S}
  {X : Space R.k} {H : GD X} {f : X ⟶ O.sp} {n : ℤ}

lemma Present.sub {Y : Space R.k} {I : GD Y} {j : Y ⟶ X} {F : I.Map H j} {m}
    (h : Present n H f)
    (hj : ClosedImm j) (hF : Cup.Cart F) (hy : Charted Y) (hd : DimLE Y m) :
    Present m I (j ≫ f) :=
  ⟨Cup.Stage.comp ⟨hy,.of_closedImm hy h.charted hj, F,hF⟩ h.toStage,hd⟩

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [ECyAPI R.k] [GD.TileAPI R.k] [Cup.API R.k]
  [NeZero O.level] [R.Valid] [Reading.Steam R.k] [WeightAtlasAPI R] [RiseAPI R]
  [S.BedAPI] [S.Canvas] [S.OrbitLaw]


omit [Orientation R.k] [Good (pt R.k)] [ECyAPI R.k] [Cup.API R.k] [R.Valid]
    [Reading.Steam R.k] [WeightAtlasAPI R] [S.Canvas] [S.OrbitLaw] in
lemma Present.port (p : Present n H f) (ho : O.Valid) (ht : H.Tiled) (x : H.lineR) : x ∈ Cup.port H := by
  have h := p.toStage.fresh ho.bed.fresh
  exact ht.mem_port ⟨p.charted,fun t ht => ((h.base t ht).1).reduced⟩ x

variable {D : Setting R} {C : Cadastre S} (hv : C.Valid)
  (ho : O.Valid) {r : Reading D O} {ν} {μ} (hr : r.Rated ν μ)

include hv ho hr

omit [GD.TileAPI R.k] in
lemma Computes.sound {z : ECy X n} {ls} {w} (h : Computes C r ν H f z ls w)
    (p : Present n H f) :
    w = μ.cup.app H f ls z := by
  induction h with
  | point hi t b x hb c hc _ he =>
    have ht := t.perch ho p.toStage p.dim hi
    exact (Fid.point hv hr p (Display.visible ht hv) hb hc he).symm
  | zero => rw [map_zero]
  | add _ _ a b => rw [map_add,a p,b p]
  | smul _ _ a => rw [map_smul,a p]
  | perm _ e a => rw [a p,μ.cup.perm _ e]
  | headZero => rw [μ.cup.zero]
  | linear _ _ _ a b => rw [a p,b p,μ.cup.add,μ.cup.smul,smul_eq_mul]
  | restrict _ F hj hf hy hd port _ a =>
    rw [hr.valid.laws.push p.toStage p.dim hy hd (.of_closedImm hy p.charted hj) F hf
      port,a (p.sub hj hf hy hd)]
  | cut j F hj hf hy hd hn d hs port _ a =>
    rw [hr.valid.laws.cut p.toStage p.dim hy hd hn hj F hf d hs (port _ List.mem_cons_self)
      (fun x hx => port x (List.mem_cons_of_mem _ hx))]
    exact a (p.sub hj hf hy hd)

omit [GD.TileAPI R.k] in
lemma from_tally {z : ECy X n} {ls} {w}
    (h : Cup.Tally μ H f ls z w) (p : Present n H f) :
    Computes C r ν H f z ls w := by
  induction h with
  | @base X f H _ a z =>
    obtain ⟨t⟩ := Display.nonempty (f := f) (S.bed _).charted ho.bed.charted p.charted
    have v := Display.visible (r := r) (t.perch ho p.toStage p.dim a.irred) hv
    obtain ⟨x⟩ := v.points
    obtain ⟨b,hb⟩ := v.through x
    obtain ⟨c,hc⟩ := (v.rooted hb).calibrated.exists
    obtain ⟨q,hq⟩ := ((v.rooted hb).proportional hc z).exists
    rw [point hv hr p v hb hc hq]
    exact .point a.irred t b x hb c hc q hq
  | zero => exact .zero
  | add _ _ a b => exact .add (a p) (b p)
  | firstZero => exact .headZero
  | first u _ _ _ a b => exact .linear (a p) (b p) u
  | push t _ hj F hf s a =>
    exact .restrict _ F hj hf s.ticket.charted s.ticket.dim t.port
      (a (p.sub hj hf s.ticket.charted s.ticket.dim))
  | cut d t _ hn hj hd F hf s a =>
    exact .cut _ F hj hf s.ticket.charted s.ticket.dim hn d hd.ge t.port
      (a (p.sub hj hf s.ticket.charted s.ticket.dim))

omit [GD.TileAPI R.k] in
public lemma computes (z : ECy X n) (ls) (p : Present n H f)
    (h : n = S.overhead O.level + ls.length)
    (port : ∀ x ∈ ls, x ∈ Cup.port H) :
    Computes C r ν H f z ls (μ.cup.app H f ls z) :=
  from_tally hv ho hr
    (hr.valid.tally ⟨p.toStage,p.dim,h,port⟩ z) p

public lemma facts : RecipeFacts C r ν where
  level := NeZero.pos _
  sub p := p.sub
  port p := p.port ho
  tiled ht hj hc := ht.closed _ hc hj
  leaf p hi :=
    ⟨Display.nonempty (S.bed _).charted ho.bed.charted p.charted,
      fun t => Display.visible (t.perch ho p.toStage p.dim hi) hv⟩
  degree z ls p h port := ⟨_,computes hv ho hr z ls p h port, fun _ a => Computes.sound hv ho hr a p⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
