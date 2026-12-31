module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal.BatchDeal
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Bill
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RectPipe
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cylinder

/-!
# Arch between halls

For the applications it helps to do overlap comparisons *atom by atom*.
For example, one has a hall at a mixer between two star palettes. An
arch from the mixer to a palette lets us match certain observations of
that palette with observations of the mixer. This criterion is designed
to work before batching.

We explicitly handle shifts to avoid requiring any stronger notion of
exactness here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

universe u v w

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]

structure Arch (q r : House S) where
  send : AF q.cat.ac r.cat.ac
  seed : AI (q.w.seq send) r.w
  coeff : AF q.coeff r.coeff

namespace Arch

variable {q r : House S} (a : Arch q r)

def obj (X : q.cat) : r.cat := r.cat.unpack (a.send (q.cat.pack X))

structure Good : Prop where
  scale : a.coeff.Scales 1
  shift (X j) : Nonempty
    (IsoA (r.cat.pack (a.obj (q.cat.shift X j))) (r.cat.pack (r.cat.shift (a.obj X) j)))

abbrev Square (i : Atom q) (k : Atom r) :=
  AI (i.view.seq a.coeff) (a.send.seq k.view)

variable {i : Atom q} {k : Atom r}

def run (c : a.Square i k) (B : S) :
    IsoA (a.coeff (q.real (i.wire ⊗ₒ B))) (k.view (r.w B)) :=
  (a.coeff.iso (i.run B)).trans ((c.app _).trans (k.view.iso (a.seed.app B)))

def chart (c : a.Square i k) (B : S) :
    IsoA (a.coeff (q.real (i.wire ⊗ₒ B))) (r.real (k.wire ⊗ₒ B)) :=
  (a.run c B).trans (k.run B).symm

/-- Recognition of corresponding wire kernels. -/
def Match (c : a.Square i k) {B : S}
    (U : Sb (i.wire ⊗ₒ B)) (V : Sb (k.wire ⊗ₒ B)) : Prop :=
  a.coeff.sub (q.real.sub U) = (a.chart c B).hom.pull (r.real.sub V)

end Arch

variable {x : Hall.{u} S} {y : Hall.{v} S} {z : Hall.{w} S}
  {M : Type}

namespace Arch

variable (a : Arch x.toHouse z.toHouse)

/-- A match of a target atom across each passive partner and mask.
Use a battery in the test to be able to compare programs downstream. -/
def Holds (d : Deal x y M) (e : Deal z y M) (k : z.ix) : Prop :=
  ∃ i, ∃ c : a.Square (x.atom i) (z.atom k), ∀ j ω B, len S B = 1 →
    a.Match c (amp B (d.ker i j ω)) (amp B (e.ker k j ω))

variable {a}

lemma overlap {d : Deal x y M} {e : Deal z y M} {g : Booth z}
    (hg : g.Good) (ha : a.Good)
    (holds : ∀ i, a.Holds d e (g.idx i)) :
    ∃ p : Port x g.here, (∀ X, p.obj X = a.obj X) ∧ Overlap d e g p g.localPort := by
  choose k c h using holds
  let p : Port x g.here := ⟨a.send,a.seed,k,fun _ => a.coeff,c⟩
  refine ⟨p,fun _ => rfl,hg.projects,⟨fun _ => ha.scale, ha.shift⟩,g.localPort_good,
    fun i => ⟨i,rfl⟩,fun i j ω B hB => ?_⟩
  let w := z.atom (g.idx i)
  let T := B ⊗ₒ y.wire j
  let U := amp B (d.ker (k i) j ω)
  let V := amp B (e.ker (g.idx i) j ω)
  have left : (a.run (c i) T).hom =
      (a.chart (c i) T).hom ≫ₐ (w.run T).hom := by
    change _ = (_ ≫ₐ (w.run T).inv) ≫ₐ _
    rw [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
  have right : (g.localPort.run i T).hom = (w.run T).hom := by
    change (w.run T).hom ≫ₐ aid _ ≫ₐ w.view.map (aid _) = _
    rw [Mor.aid_seq, AF.map_aid, Mor.seq_aid]
  have m : a.Match (c i) U V := h i j ω B hB
  unfold Match at m
  change (a.run (c i) T).hom.push (a.coeff.sub (x.real.sub U)) =
    (g.localPort.run i T).hom.push ((AF.id _).sub (z.real.sub V))
  rw [m, left, Mor.seq_push, (a.chart _ _).hom_epic.push_pull, right]
  rw [AF.id_sub]

end Arch

namespace Deal

variable [GeneralizedBooleanAlgebra M] {bank : Bank S}

/-- An exit across an arch to a star where we can quote an endpoint charge. -/
structure Exit (d : Deal x y M) (e : Deal z y M) (bank : Bank S) (χ : z.cat → ℂ)
    (a : Arch x.toHouse z.toHouse) : Prop where
  good : e.Good bank
  accounts : e.Accounts bank
  arch : a.Good
  via : ∃ g : Booth z, g.Good ∧ (∀ i, a.Holds d e (g.idx i)) ∧ ∃ K, CQuotes bank g χ K

private lemma Plot.edge {d : Deal x y M} {e : Deal z y M} {h : Booth y}
    {ψ : y.cat → ℝ} {Ω : M} {χ : z.cat → ℂ} {a : Arch x.toHouse z.toHouse} {f}
    (plot : d.Plot.{u,v,w} bank h ψ Ω f)
    (hh : h.Good) (q : Quoted bank h ψ) (exit : d.Exit e bank χ a) :
    f (cr (χ ∘ a.obj)) = e.bill bank Ω (cr χ) ψ ∧
    f (ci (χ ∘ a.obj)) = e.bill bank Ω (ci χ) ψ := by
  obtain ⟨g,hg,holds,K,qg⟩ := exit.via
  obtain ⟨p,hp,o⟩ := Arch.overlap hg exit.arch holds
  suffices ∀ (v : z.cat → ℝ), Quoted bank g v → f (v ∘ a.obj) = e.bill bank Ω v ψ from
    ⟨this (cr χ) ⟨_,qg.1⟩, this (ci χ) ⟨_,qg.2⟩⟩
  intro v qv
  rw [(exit.accounts.account Ω).eq hg hh qv q, ← funext hp]
  obtain ⟨L,qv⟩ := qv
  have bound : g.here.Bounded v := ⟨qv.range.1,_,qv.range.2⟩
  exact plot.pair exit.good hg o bound qv

/-- Compare across a star mixer by plotting on the mixer.
No quote or power in the mixed scene is needed. -/
lemma across [TensorMeasured S] [PlotAPI.{u,v,w}]
    {d : Deal x y M} {e : Deal z y M} {z' : Hall.{w} S} {e' : Deal z' y M}
    {χ : z.cat → ℂ} {χ' : z'.cat → ℂ} {a : Arch x.toHouse z.toHouse}
    {a' : Arch x.toHouse z'.toHouse}
    (good : d.Good bank) (cover : x.Covers)
    (exit : d.Exit e bank χ a) (exit' : d.Exit e' bank χ' a')
    (eq : χ ∘ a.obj = χ' ∘ a'.obj)
    {h : Booth y} (hh : h.Good) {ψ K} (q : CQuotes bank h ψ K) (Ω : M) :
    e.ink bank Ω χ ψ = e'.ink bank Ω χ' ψ := by
  have one (v : y.cat → ℝ) (q : Quotes bank h.station v K) :
      e.bill bank Ω (cr χ) v = e'.bill bank Ω (cr χ') v ∧
      e.bill bank Ω (ci χ) v = e'.bill bank Ω (ci χ') v := by
    obtain ⟨_,plot⟩ := PlotAPI.exists_plot.{u,v,w} Ω good cover hh q
    obtain ⟨l,r⟩ := plot.edge hh ⟨_,q⟩ exit
    rw [← l, ← r, eq]
    exact plot.edge hh ⟨_,q⟩ exit'
  apply Complex.ext
  · exact congrArg₂ (· - ·) (one _ q.1).1 (one _ q.2).2
  · exact congrArg₂ (· + ·) (one _ q.2).1 (one _ q.1).2

lemma Accounts.ink_swap {d : Deal x y M} {g : Booth x} {h : Booth y} {χ ψ K L}
    (a : d.Accounts bank) (b : d.swap.Accounts bank)
    (hg : g.Good) (hh : h.Good)
    (qx : CQuotes bank g χ K) (qy : CQuotes bank h ψ L)
    (Ω : M) :
    d.swap.ink bank Ω ψ χ = d.ink bank Ω χ ψ := by
  have one {v w} (q : Quotes bank g.station v K) (r : Quotes bank h.station w L) :
      d.swap.bill bank Ω w v = d.bill bank Ω v w :=
    a.bill_swap b ⟨g,v,hg,_,q⟩ ⟨h,w,hh,_,r⟩ _
  apply Complex.ext
  · exact congrArg₂ (· - ·) (one qx.1 qy.1) (one qx.2 qy.2)
  · exact (congrArg₂ (· + ·) (one qx.2 qy.1) (one qx.1 qy.2)).trans (add_comm ..)

end Deal

namespace Arch

open CategoryTheory.Langlands

section naturality

variable {q r : House S} {a : Arch q r} {i : Atom q} {k : Atom r}

lemma chart_nat (c : a.Square i k) {B B' : S} (f : Mor B B') :
    a.coeff.map (q.real.map (i.wire ◁ₐ f)) ≫ₐ (a.chart c B').hom =
      (a.chart c B).hom ≫ₐ r.real.map (k.wire ◁ₐ f) := by
  let m := (i.compare.post a.coeff).trans ((AI.pre q.w c).trans (a.seed.post k.view))
  exact (m.trans k.compare.symm).natural f

lemma Match.pull {c : a.Square i k} {B B' : S}
    {U : Sb (i.wire ⊗ₒ B')} {V : Sb (k.wire ⊗ₒ B')} (h : a.Match c U V)
    (ex : q.real.Exact) (ey : r.real.Exact) (ec : a.coeff.Exact) (f : Mor B B') :
    a.Match c ((i.wire ◁ₐ f).pull U) ((k.wire ◁ₐ f).pull V) := by
  rw [Match, ex.sub_pull, ey.sub_pull, ec.sub_pull, h, ← Mor.seq_pull, ← Mor.seq_pull, chart_nat]

lemma match_meet {c : a.Square i k} {B : S} {I : Type} [Finite I]
    (ex : q.real.Exact) (ey : r.real.Exact) (ec : a.coeff.Exact)
    {U : I → Sb (i.wire ⊗ₒ B)} {V : I → Sb (k.wire ⊗ₒ B)}
    (h : ∀ j, a.Match c (U j) (V j)) :
    a.Match c (meet U) (meet V) := by
  rw [Match, sub_meet ex, sub_meet ey, sub_meet ec, pull_meet]
  exact congrArg meet (funext h)

end naturality

section sum

variable {q r : House S} {a : Arch q r}
  {I : Type} [Finite I] {i : I → Atom q} {k : I → Atom r}
  (c : ∀ j, a.Square (i j) (k j))

def sum_iso (X : q.cat.ac) :
    IsoA (a.coeff (bipro fun j => (i j).view X))
      (bipro fun j => (k j).view (a.send X)) :=
  (a.coeff.biproIso _).trans (bipro.iso fun j => (c j).app X)

lemma sum_proj (X) (j : I) :
    (sum_iso c X).hom ≫ₐ bipro.proj _ j =
      a.coeff.map (bipro.proj (fun j => (i j).view X) j) ≫ₐ ((c j).app X).hom := by
  change ((a.coeff.biproIso _).hom ≫ₐ bipro.map _) ≫ₐ _ = _
  rw [Mor.seq_assoc, bipro.map_proj, ← Mor.seq_assoc, AF.biproIso_hom_proj]

def sum_square : a.Square (Atom.sum i) (Atom.sum k) where
  app := sum_iso c
  natural := by
    intro X Y f
    change a.coeff.map (bipro.map fun j => (i j).view.map f) ≫ₐ (sum_iso c Y).hom =
      (sum_iso c X).hom ≫ₐ bipro.map (fun j => (k j).view.map (a.send.map f))
    refine bipro.ext_in fun j => ?_
    rw [Mor.seq_assoc, sum_proj, ← Mor.seq_assoc, ← AF.map_seq,
      bipro.map_proj, AF.map_seq, Mor.seq_assoc,
      Mor.seq_assoc (sum_iso c X).hom, bipro.map_proj,
      ← Mor.seq_assoc (sum_iso c X).hom, sum_proj, Mor.seq_assoc]
    exact congrArg (_ ≫ₐ ·) ((c j).natural f)

lemma run_proj (B : S) (j : I) :
    (a.run (sum_square c) B).hom ≫ₐ bipro.proj _ j =
      a.coeff.map (q.real.map (bipro.proj (fun l => (i l).wire) j ▷ₐ B)) ≫ₐ
        (a.run (c j) B).hom := by
  change (a.coeff.map (Atom.weigh i B).hom ≫ₐ
      (sum_iso c (q.w B)).hom ≫ₐ bipro.map _) ≫ₐ _ = _
  rw [Mor.seq_assoc, Mor.seq_assoc, bipro.map_proj,
    ← Mor.seq_assoc (sum_iso c _).hom, sum_proj, Mor.seq_assoc,
    ← Mor.seq_assoc, ← AF.map_seq, Atom.weigh_proj, AF.map_seq, Mor.seq_assoc]
  rfl

lemma chart_proj (B : S) (j : I) :
    (a.chart (sum_square c) B).hom ≫ₐ r.real.map (bipro.proj (fun l => (k l).wire) j ▷ₐ B) =
      a.coeff.map (q.real.map (bipro.proj (fun l => (i l).wire) j ▷ₐ B)) ≫ₐ
        (a.chart (c j) B).hom := by
  have h := Atom.weigh_proj k B j
  change ((a.run (sum_square c) B).hom ≫ₐ (Atom.weigh k B).inv) ≫ₐ _ = _
  replace h := congrArg (fun f => (Atom.weigh k B).inv ≫ₐ f ≫ₐ ((k j).run B).inv) h
  simp only [Mor.seq_assoc, IsoA.hom_inv, IsoA.inv_hom_seq, Mor.seq_aid] at h
  rw [Mor.seq_assoc, ← h, ← Mor.seq_assoc, run_proj, Mor.seq_assoc]
  rfl

lemma match_proj (ex : q.real.Exact) (ez : r.real.Exact) (ec : a.coeff.Exact)
    {B : S} (j : I)
    {U : Sb ((i j).wire ⊗ₒ B)} {V : Sb ((k j).wire ⊗ₒ B)}
    (m : a.Match (c j) U V) :
    a.Match (sum_square c) ((bipro.proj (fun l => (i l).wire) j ▷ₐ B).pull U)
      ((bipro.proj (fun l => (k l).wire) j ▷ₐ B).pull V) := by
  rw [Match, ex.sub_pull, ez.sub_pull, ec.sub_pull, m, ← Mor.seq_pull,
    ← Mor.seq_pull, chart_proj]

end sum

variable {a : Arch x.toHouse z.toHouse} {d : Deal x y M} {e : Deal z y M}
  [TensorExact S]

lemma Holds.batchR (ex : x.real.Exact) (ez : z.real.Exact) (ec : a.coeff.Exact)
    {k : z.ix} (h : a.Holds d e k) :
    a.Holds d.batchR e.batchR k := by
  obtain ⟨i,c,m⟩ := h
  refine ⟨i,c,fun b ω B hB => ?_⟩
  cases b with
  | unit j => exact m j ω B hB
  | sum f =>
    change a.Match c (amp B (meet _)) (amp B (meet _))
    rw [amp_meet, amp_meet]
    refine match_meet ex ez ec fun j => ?_
    rw [← pull_amp, ← pull_amp]
    exact (m _ ω B hB).pull ex ez ec _

omit [Measured S] in
lemma pull_amp_left (B : S) {X X' Y : S} (U : Sb (X ⊗ₒ Y)) (f : Mor X' X) :
    (f ▷ₐ (B ⊗ₒ Y)).pull (amp B U) = amp B ((f ▷ₐ Y).pull U) := by
  rw [amp_eq, amp_eq, left_pull, ← Mor.seq_pull, cross_left, Mor.seq_pull]

lemma holds_batchL (ex : x.real.Exact) (ez : z.real.Exact) (ec : a.coeff.Exact)
    {b : Batch z} (h : ∀ j, a.Holds d e (b.term j)) :
    a.Holds (x := x.batch) (z := z.batch) d.batchL e.batchL b := by
  cases b with
  | unit k =>
    obtain ⟨i,c,m⟩ := h ()
    exact ⟨Batch.unit i,c,m⟩
  | sum f =>
    change ∀ j, a.Holds d e (f j) at h
    choose i c m using h
    refine ⟨Batch.sum i, sum_square c, fun j ω B hB => ?_⟩
    change a.Match (sum_square c) (amp B (meet _)) (amp B (meet _))
    rw [amp_meet, amp_meet]
    refine match_meet ex ez ec fun k => ?_
    rw [← pull_amp_left, ← pull_amp_left]
    exact match_proj c ex ez ec k (m k j ω B hB)

/-- Arch criterion needs checking only atomwise. -/
lemma holds_batch (ex : x.real.Exact) (ez : z.real.Exact) (ec : a.coeff.Exact)
    {b : Batch z} (h : ∀ j, a.Holds d e (b.term j)) :
    a.Holds (x := x.batch) (z := z.batch) d.batch e.batch b :=
  holds_batchL ex ez ec fun j => (h j).batchR ex ez ec

end Arch
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
