module

public import OAI.NumberTheory.Langlands.Law.Comparison
public import OAI.NumberTheory.Langlands.Law.Gate
public import OAI.NumberTheory.Langlands.ATQuot
public import OAI.NumberTheory.Langlands.BiATBasic

/-!
# Stable splitting criterion (neutral:pure)

Projection form (no kernel diagram needed). Compare two arrows
`F⊕G → G`: projection via `q`, and ordinary projection.
For pure q both have the canonical pure-arrow law.
By comparison they are stably isomorphic and thus split.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law

open CategoryTheory.Langlands

open scoped Ac

variable {C A : Ac.{0}}

namespace Duo

variable (F G : AF C A)

def fst : AT (F.bipTwo G) F :=
  ⟨fun _ => bip.fst,fun _ => bip.map_fst ..⟩
def snd : AT (F.bipTwo G) G :=
  ⟨fun _ => bip.snd,fun _ => bip.map_snd ..⟩
def inl : AT F (F.bipTwo G) :=
  ⟨fun _ => bip.inl,fun _ => (bip.inl_map ..).symm⟩
def inr : AT G (F.bipTwo G) :=
  ⟨fun _ => bip.inr,fun _ => (bip.inr_map ..).symm⟩

end Duo

variable {F G H : AF C A}

abbrev Edge (C : Ac.{0}) := Gate (.id C)
abbrev track (q : AT F G) : AF (Edge C) A := Gate.eval F G q

def Sectioned (q : AT F G) : Prop :=
  ∃ s : AT G F, ∀ x, s.app x ≫ₐ q.app x = aid _

namespace Sectioned

theorem of_seq {u : AT F G} {v : AT G H} (h : Sectioned (u.seq v)) : Sectioned v :=
  let ⟨s,e⟩ := h
  ⟨s.seq u,fun x => (Mor.seq_assoc ..).trans (e x)⟩

variable {B : Ac.{0}}

theorem post {u : AT F G} (h : Sectioned u) (j : AF A B) : Sectioned (u.post j) :=
  let ⟨s,e⟩ := h
  ⟨s.post j,fun x => by rw [AT.post_app,AT.post_app,← j.map_seq,e,j.map_aid]; rfl⟩

theorem transfer {u v : AT F G} (j : AF A B) (e : AI ((track u).seq j) ((track v).seq j))
    (h : Sectioned u) : Sectioned (v.post j) := by
  let a : AI (F.seq j) (F.seq j) := e.pre (Gate.L _)
  let b : AI (G.seq j) (G.seq j) := e.pre (Gate.R _)
  obtain ⟨s,hs⟩ := h.post j
  refine ⟨b.inv.seq (s.seq a.hom),fun x => ?_⟩
  have z : (u.post j).app x ≫ₐ (b.app x).hom = (a.app x).hom ≫ₐ (v.post j).app x :=
    e.natural (Gate.edge _ x)
  simp only [AT.seq_app,AI.hom_app,AI.inv_app,Mor.seq_assoc]
  rw [← z, ← Mor.seq_assoc (s.app x), hs,Mor.aid_seq,IsoA.inv_hom]

end Sectioned

variable [Tensor A]

abbrev openBi (F : AF C A) : BiAF C A A := (tensorBi A).pre F (.id A)
abbrev Test.apply (t : Test C A) (F : AF C A) := t.pair (openBi F)

theorem Test.apply_nat (t : Test C A) (u : AT F G) :
    t.apply F ≫ₐ u.app t.left.tgt ▷ₐ t.right.tgt =
      u.app t.left.src ▷ₐ t.right.src ≫ₐ t.apply G :=
  Fmt.pair_nat ((tensorBi A).preAT u (.id _)) ..

variable [Abel A]

theorem Test.apply_ker (t : Test C A) (u : AT F G) :
    (u.app t.left.src ▷ₐ t.right.src).push (t.apply F).ker ≤ (t.apply G).ker := by
  rw [Mor.push_le_iff,← Mor.ker_seq,← t.apply_nat,Mor.ker_seq]
  conv_lhs => rw [← Mor.pull_bot]
  exact Mor.pull_mono _ bot_le

def OntoTests (u : AT F G) : Prop :=
  ∀ t : Test C A, (u.app t.left.src ▷ₐ t.right.src).push (t.apply F).ker = (t.apply G).ker

theorem Sectioned.ontoTests {u : AT F G} (h : Sectioned u) : OntoTests u := by
  obtain ⟨s,hs⟩ := h
  intro t
  apply le_antisymm (t.apply_ker _)
  have e := Mor.push_mono (u.app t.left.src ▷ₐ t.right.src) (t.apply_ker s)
  rwa [← Mor.seq_push, ← wr_seq,hs,tMap_aid,Mor.aid_push] at e

namespace OntoTests

theorem seq {u : AT F G} {v : AT G H} (h : OntoTests u) (k : OntoTests v) :
    OntoTests (u.seq v) := fun t => by rw [AT.seq_app,wr_seq,Mor.seq_push,h,k]

variable [Measured A]

theorem own_eq {u v : AT F G} (h : OntoTests u) (k : OntoTests v) :
    own (track u) = own (track v) := by
  funext t
  obtain ⟨c⟩ := Gate.form t.left
  let red : Test C A := ⟨_,c.red,t.right⟩
  let blue : Test C A := ⟨_,c.blue,t.right⟩
  let z : Test C A := ⟨_,c.bridge,t.right⟩
  have e (r : AT F G) (hr : OntoTests r) :
      own (track r) t = (len A).rk (red.apply F) + (len A).rk (blue.apply G) +
        gap ((z.apply G).push (red.apply G).ker) (blue.apply G).range := by
    rw [← hr red, ← Mor.seq_push, ← tri.rk]
    exact c.rank (openBi (track r)) t.right
  exact (e u h).trans (e v k).symm

end OntoTests

variable [Measured A]
variable [TensorMeasured A] [Serre.Available.{0}]

/-- The two stable operations: passing to step, then amplifying. -/
abbrev via {I : Type} (U : UFrame I) (W : Step U A) :=
  (U.rankedDiag A).seq (tRight W)


def StableSection (u : AT F G) : Prop :=
  ∃ (I : Type) (U : UFrame I) (W : Step U A), len _ W = 1 ∧ Sectioned (u.post (via U W))

theorem OntoTests.stable [QLinear A] [AllLengths A] (hs : HasSeed A)
    [ComparisonAPI] {u : AT F G} (h : OntoTests u) :
    StableSection u := by
  have v : Sectioned (Duo.fst F G) := ⟨Duo.inl ..,fun _ => bip.inl_fst ..⟩
  have w : Sectioned (Duo.snd F G) := ⟨Duo.inr ..,fun _ => bip.inr_snd ..⟩
  obtain ⟨I,U,W,b,⟨e⟩⟩ := ComparisonAPI.compare hs (w.ontoTests.own_eq (v.ontoTests.seq h))
  obtain ⟨s,p⟩ := Sectioned.transfer (via U W) (v := (Duo.fst F G).seq u) e w
  refine ⟨I,U,W,b,s.seq ((Duo.fst F G).post (via U W)),fun x => ?_⟩
  rw [AT.seq_app, Mor.seq_assoc,AT.post_app, AT.post_app, ← AF.map_seq]
  exact p x

omit [Serre.Available] in

/-- Rank additivity on the tests implies purity. Here the arrows i, p
present a short exact sequence. -/
theorem ontoTests_of_add {i : AT H F} {p : AT F G}
    (he : ∀ x, ShortExactA (i.app x) (p.app x))
    (ha : ∀ t, own F t = own H t + own G t) : OntoTests p := by
  intro t
  have hh x a : ShortExactA (i.app x ▷ₐ a) (p.app x ▷ₐ a) := tRight_exact a (he x)
  have z := hh t.left.src t.right.src
  suffices hker :
      (t.apply F).ker ⊓ (p.app t.left.src ▷ₐ t.right.src).ker =
        (i.app t.left.src ▷ₐ t.right.src).push (t.apply H).ker by
    have b : (len A).rk (t.apply F) = (len A).rk (t.apply H) + (len A).rk (t.apply G) := ha t
    have s := (len A).sb_push_add (p.app t.left.src ▷ₐ t.right.src) (t.apply F).ker
    rw [hker,Length.sb_push_monic _ z.monic] at s
    have c : len A (F t.left.src ⊗ₒ t.right.src) =
        len A (H t.left.src ⊗ₒ t.right.src) + len A (G t.left.src ⊗ₒ t.right.src) := (len A).add z
    apply (len_faithful A).sb_eq (t.apply_ker _)
    linarith! only [s,b,c,(len A).ker_add_rk (t.apply F),
      (len A).ker_add_rk (t.apply H),(len A).ker_add_rk (t.apply G)]
  rw [← z.exact.range, ← Mor.push_pull, ← Mor.ker_seq, ← t.apply_nat]
  exact congrArg _ ((hh t.left.tgt t.right.tgt).monic.ker_seq _)

end OAI.NumberTheory.Langlands.Law
