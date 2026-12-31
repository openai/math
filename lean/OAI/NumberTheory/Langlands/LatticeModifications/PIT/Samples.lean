module

import OAI.NumberTheory.Langlands.ULPlan.Eventually
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Truss
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FusingFilmback

/-!
# Samples comparison for offices

Retake along rows, with bind reindexing back to the original year.
Rates etc need only agree in the corresponding fog. Comparison
of readers via bind and truss.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter
open scoped Ac
variable [Serre.Available.{0}]
variable {I J : Type} {L : I → Type} {U : UFrame I}

section

open Heart
variable {H : I → Heart} {G : Ac.{0}} {E : AF G (step U H).C}
variable {X Y Z : G} {X' Y' Z' : ∀ i, (H i).C}
variable {x : Clasp E X X'} {y : Clasp E Y Y'} {z : Clasp E Z Z'}

theorem rel_cancel
    {f : Mor X Y} {f' : ∀ i, Mor (X' i) (Y' i)}
    {g : Mor X Z} {g' : ∀ i, Mor (X' i) (Z' i)}
    {h : Mor Y Z} {h' : ∀ i, Mor (Y' i) (Z' i)}
    (he : (E.map f).Epic) (hf : x.Rel y f f') (hg : x.Rel z g g')
    (e : f ≫ₐ h = g) (e' : ∀ᶠ i in U.f, f' i ≫ₐ h' i = g' i) :
    y.Rel z h h' := by
  have eq : x.map z (fun i => f' i ≫ₐ h' i) = x.map z g' := ULPlan.map_congr_ae _ x.obj z.obj e'
  rw [Clasp.rel_iff] at hf hg ⊢
  rw [← he.cancel, ← Mor.seq_assoc, ← AF.map_seq, e, hg,
    ← Mor.seq_assoc (E.map f), hf, Mor.seq_assoc, ← Clasp.map_seq, eq]

variable {D : Ac.{0}} {P : AF D G} {a b : D}

def clasp_pre (e : IsoA (P a) X) (x : Clasp E X X') :
    Clasp (P.seq E) a X' :=
  ⟨x.ok, (E.iso e).trans x.iso⟩

theorem rel_pre
    {e : IsoA (P a) X} {e' : IsoA (P b) Y}
    {h : Mor a b} {f : Mor X Y} {f' : ∀ i, Mor (X' i) (Y' i)}
    (he : P.map h ≫ₐ e'.hom = e.hom ≫ₐ f)
    (hf : x.Rel y f f') :
    (clasp_pre e x).Rel (clasp_pre e' y) h f' := by
  rw [Clasp.rel_iff] at hf ⊢
  change E.map (P.map h) ≫ₐ E.map e'.hom ≫ₐ y.iso.hom =
    (E.map e.hom ≫ₐ x.iso.hom) ≫ₐ x.map y f'
  rw [← Mor.seq_assoc, ← AF.map_seq, he, AF.map_seq, Mor.seq_assoc, hf, Mor.seq_assoc]

end

open Heart

namespace Ports

variable {V : ∀ i, UFrame (L i)}
variable {q : Sigma L → Film}
variable {a b : Ports q}

abbrev shorts (q : Sigma L → Film) : Sigma L → Heart :=
  fun z => (q z).Short

abbrev BindTruss (U : UFrame I) (V : ∀ i, UFrame (L i)) (q : Sigma L → Film) :=
  Truss U V (U.bind V) (shorts q) Sigma.mk

variable (T : BindTruss U V q)

def bind_clasp (ha : a.Good (U.bind V)) :
    Clasp T.E (pixel (U.bind V) a) (fun i => pixel (V i) (a.row i)) :=
  T.clasp _ ha.ok

theorem bind_rel (ha : a.Good (U.bind V)) (hb : b.Good (U.bind V))
    {f : ∀ z, Mor (a z).X (b z).X}
    (s : a.Sends (U.bind V) b f)
    (r : ∀ᶠ i in U.f, (a.row i).Good (V i) ∧ (b.row i).Good (V i) ∧
      (a.row i).Sends (V i) (b.row i) (fun j => f ⟨i,j⟩)) :
    (bind_clasp T ha).Rel (bind_clasp T hb) (flash (U.bind V) a b f)
      (fun i => flash (V i) (a.row i) (b.row i) (fun j => f ⟨i,j⟩)) := by
  let x : Clasp T.E (a.peak (U.bind V) b f)
      (fun i => (a.row i).peak (V i) (b.row i) (fun j => f ⟨i,j⟩)) :=
    T.clasp _ (ha.peak_ok hb f)
  have hl : x.Rel (bind_clasp T ha) (a.low (U.bind V) b f)
      (fun i => (a.row i).low (V i) (b.row i) (fun j => f ⟨i,j⟩)) :=
    T.rel _ _ _ _ (fun z => (a z).low (b z) (f z))
  have hh : x.Rel (bind_clasp T hb) (a.high (U.bind V) b f)
      (fun i => (a.row i).high (V i) (b.row i) (fun j => f ⟨i,j⟩)) :=
    T.rel _ _ _ _ (fun z => (a z).high (b z) (f z))
  obtain ⟨he, heq, -⟩ := ha.span hb f s.hi s.lo
  exact rel_cancel (T.scales.exact.map_epic he) hl hh heq (r.mono fun i ⟨u,v,w⟩ =>
    (u.span v _ w.hi w.lo).2.1)

end Ports

namespace Filmback

namespace PortSample

open Ports

variable {V : ∀ i, UFrame (L i)} {W : UFrame J}
variable (r : (U.bind V).Reindex W)
  {p : J → Film} (T : BindTruss U V (fun z => p (r z)))
variable {a b : Ports p} {c : Recut (a.pull r)} {d : Recut (b.pull r)}

abbrev af := (echo r p).seq T.E

theorem scales : (af r T).Scales 1 := by
  simpa using (echo_scales r).seq T.scales

def clasp (ha : a.Good W) (hc : c.Agrees (U.bind V)) :
    Clasp (af r T) (pixel W a) (fun i => pixel (V i) (c.ports.row i)) :=
  clasp_pre (echoIso r ha hc) (bind_clasp T (echo_good r ha hc))

theorem rel (ha : a.Good W) (hb : b.Good W)
    (hc : c.Agrees (U.bind V)) (hd : d.Agrees (U.bind V))
    {f : ∀ j, Mor (a j).X (b j).X} (h : a.Sends W b f)
    (h' : ∀ᶠ i in U.f, (c.ports.row i).Good (V i) ∧ (d.ports.row i).Good (V i) ∧
      (c.ports.row i).Sends (V i) (d.ports.row i) (fun j => f (r ⟨i,j⟩))) :
    (clasp r T ha hc).Rel (clasp r T hb hd) (flash W a b f)
      (fun i => flash (V i) (c.ports.row i) (d.ports.row i) (fun j => f (r ⟨i,j⟩))) :=
  rel_pre (echo_flash r ha hb hc hd h)
    (bind_rel T _ _ (echo_sends r hc hd h) h')

end PortSample

variable {D : Type} {D' : I → Type} {M : Machine J}
  {o : Office M D} {s : Station J}
  {p : ∀ i, L i → J}
  {x y : Sheet M.N D} {t u : ∀ i, Entry (L i) (D' i)}
  (e : ∀ i, Print o (p i) (D' i))

abbrev frames (i) := (e i).st.U

abbrev fuseCut (x : Sheet M.N D) (t : ∀ i, Entry (L i) (D' i)) :
    Ports.Recut ((o.ports x).pull (fun z : Sigma L => p z.1 z.2)) :=
  ⟨fun k z => ((e z.1).recut x (t z.1)).cut k z.2⟩

abbrev Samples (s : Station J) (U : UFrame I) :=
  Tendsto (fun z : Sigma L => p z.1 z.2) (U.bind (frames e)).f s.U.f

namespace Samples

variable {e} (r : Samples e s U)

abbrev reindex : (U.bind (frames e)).Reindex s.U :=
  ⟨_,r⟩

include r in
omit [Serre.Available] in
theorem fresh (hx : o.Rules s x) :
    ∀ᶠ i in U.f, (e i).Fresh x := by
  have hf := r.eventually hx.auth
  rw [UFrame.eventually_bind] at hf
  exact hf.mono fun i h => h.mono fun _ g _ => slip_valid (p i) (g _)

include r in
theorem agrees (hx : o.Rules s x)
    (a : ∀ᶠ i in U.f, (e i).Pose x (t i)) :
    (fuseCut e x t).Agrees (U.bind (frames e)) :=
  Ports.Recut.agrees_of_row ((a.and (r.fresh hx)).mono fun _ h => h.1.agrees h.2)

include r in
theorem bind_good (hx : o.Rules s x)
    (a : ∀ᶠ i in U.f, (e i).Pose x (t i)) :
    (fuseCut e x t).ports.Good (U.bind (frames e)) :=
  echo_good r.reindex hx.good (r.agrees hx a)

abbrev rail (e : ∀ i, Print o (p i) (D' i)) (U : UFrame I) :=
  Ports.BindTruss U (frames e) (fun z => o.ink (p z.1 z.2))

variable (T : rail e U)

abbrev af : AF (o.reader s.U).heart.C (step U (fun i => (e i).reader.heart)).C :=
  PortSample.af r.reindex T

theorem scales : (r.af T).Scales 1 := PortSample.scales r.reindex (p := o.ink) T

def clasp (hx : o.Rules s x) (a : ∀ᶠ i in U.f, (e i).Pose x (t i)) :
    Clasp (r.af T) ((o.reader s.U).obj x)
      (fun i => (e i).reader.obj (cell (p i) x (t i))) :=
  PortSample.clasp r.reindex (p := o.ink) T (a := o.ports x) (c := fuseCut e x t)
    hx.good (r.agrees hx a)

theorem rel (hx : o.Rules s x) (hy : o.Rules s y)
    (a : ∀ᶠ i in U.f, (e i).Pose x (t i))
    (b : ∀ᶠ i in U.f, (e i).Pose y (u i))
    {f : MX M x.box y.box} (h : (o.lease s).pass false x y f)
    (h' : ∀ᶠ i in U.f, (e i).lease.pass false
      (cell (p i) x (t i)) (cell (p i) y (u i)) (fun j => f (p i j))) :
    (r.clasp T hx a).Rel (r.clasp T hy b) ((o.reader s.U).map x y f)
      (fun i => (e i).reader.map (cell (p i) x (t i)) (cell (p i) y (u i)) (fun j => f (p i j))) := by
  refine PortSample.rel r.reindex (p := o.ink) T (a := o.ports x) (b := o.ports y)
    (c := fuseCut e x t) (d := fuseCut e y u) hx.good hy.good (r.agrees hx a) (r.agrees hy b)
    (hx.port_sends hy h) ?_
  filter_upwards [a,b,h'] with i hi hj hf
  exact ⟨hi.rules.good, hj.rules.good, hi.rules.port_sends hj.rules hf⟩

end Samples
end Filmback
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
