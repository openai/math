module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio.Key
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.ClearLow
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Seed.SeedBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid.GridBill

/-!
# Low accounting on requests
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio.Key

open Gauge
open scoped Ac

variable {I : Type} {g : Gauge I} {v : I → Venue} {s : Format}
  [Serre.Available.{0}] {x : Orchestra g v s}
variable {a b : house v} (f : Key x a)

abbrev pre (j : Mor b a) : Key x b :=
  ⟨f.tgt,fun i => (x.p i).w.map (j.coord i) ≫ₐ f.map i⟩

lemma pre_arrow (j : Mor b a) :
    (f.pre j).arrow = x.seed.w.map j ≫ₐ f.arrow :=
  Air.arrow_seq _ (x.root a) f.tgt _ _

abbrev post (Z : g.Air x.P) (q : ∀ i, Mor (f.tgt.component i) (Z.component i)) :
    Key x a :=
  ⟨Z,fun i => f.map i ≫ₐ q i⟩

lemma post_arrow (Z : g.Air x.P) (q) :
    (f.post Z q).arrow = f.arrow ≫ₐ f.tgt.arrow Z q :=
  Air.arrow_seq _ f.tgt Z _ _


abbrev low := (x.root a).low f.tgt f.map

abbrev Reads (q : ∀ i, Mor (f.tgt.component i) (f.low.component i)) :=
  ∀ i, IsLow (x.P i) (f.map i) (q i)

lemma reading : ∃ q, f.Reads q :=
  ⟨_, fun i => (exists_isLow (x.P i) (f.map i)).choose_spec⟩

abbrev Clears := (x.root a).Clears f.tgt f.map

abbrev Cleared := x.scope.Cleared (x.root a) f.tgt f.map

structure Post (j : Mor b a) (U : x.L.Mask a) : Prop where
  cleared : (f.pre j).Cleared
  presents {q} : (f.pre j).Reads q → (f.post (f.pre j).low q).Presents U

variable [BUP.Law]

lemma cleared {Z : x.C.ac} {h : Mor f.tgt.obj Z}
    (hc : x.G.Coker f.arrow h) : f.Cleared :=
  x.sound.cleared _ _ _ hc.dom hc.source
    ((x.grid_good.accepts_iff hc.dom hc.source).mpr ⟨_,_,hc⟩)

lemma cleared_iso {Z : x.C.ac} {h : Mor f.tgt.obj Z}
    (hc : x.G.Coker f.arrow h) :
    f.Clears ∧ Nonempty (IsoA f.low.obj Z) := by
  have hl := f.cleared hc
  obtain ⟨q,hq⟩ := f.reading
  obtain ⟨e,_⟩ := x.grid_good.coker_iso (hl.coker hq) hc
  exact ⟨hl.clears,⟨e⟩⟩

theorem adjoin (j : Mor b a) {U V : x.L.Mask a}
    (hf : f.Presents U) (hv : ∀ i, V i = U i ⊔ (x.L.wire i ◁ₐ j).range)
    (test : ∀ t : s.Test, (tempo g v).ℓ.NExactMod
      (fun n => x.L.edge t n ▷ₐ a) (fun n => V (s.atTerm t n))) :
    f.Post j V := by
  obtain ⟨Z,h,hc,hv⟩ := x.good.adjoin j hf _ hv test
  rw [← f.pre_arrow] at hc
  have hl := (f.pre j).cleared hc
  refine ⟨hl,?_⟩
  intro q hq
  have hk := hl.coker hq
  unfold Presents
  rw [post_arrow]
  refine ⟨hf.epi.seq hk.toEpi,fun i => ?_⟩
  rw [← hv.ker,Seed.output_seq,Seed.output_seq,Mor.ker_seq,Mor.ker_seq]
  exact congrArg (x.seed.output f.arrow i).pull
    ((hk.exact i).range.symm.trans (hc.exact i).range)

theorem sensor (j : Mor b a) {U : x.L.Mask a}
    (hf : f.Presents U) (hl : (f.pre j).Cleared)
    (z : Key x a) (pz : z.Pos)
    (ker : ∀ i, (x.seed.output z.arrow i).ker = x.seed.real.sub (U i))
    {χ M} (b : Bound x.P χ M) :
    z.Clears ∧ (z.pre j).Clears ∧
      g.bar (fun i => |χ i ((f.pre j).low.1 i) -
        (χ i ((z.pre j).low.1 i) - χ i (z.low.1 i))|) = 0 := by
  have k i : ((x.G.eval i).map f.arrow).ker = ((x.G.eval i).map z.arrow).ker := by
    apply (x.seed.run i a).hom_epic.pull_injective
    rw [← Mor.ker_seq,← Mor.ker_seq]
    exact (hf.ker i).trans (ker i).symm
  obtain ⟨q,hq⟩ := (f.pre j).reading
  have hc : x.G.Coker (x.seed.w.map j ≫ₐ f.arrow)
      (f.tgt.arrow (f.pre j).low q) := by
    rw [← pre_arrow]
    exact hl.coker hq
  obtain ⟨L,T,_,_,hc₁,hc₂,t,_,u,v⟩ := x.grid_good.sensor hf.epi hc z.arrow pz k
  rw [← z.pre_arrow] at hc₂
  obtain ⟨a₁,⟨e₁⟩⟩ := z.cleared_iso hc₁
  obtain ⟨a₂,⟨e₂⟩⟩ := (z.pre j).cleared_iso hc₂
  refine ⟨a₁,a₂,?_⟩
  have h := g.clear x.P
  rw [bar_abs,abs_eq_zero,bar_sub,bar_sub,← (f.pre j).low.value b,
    ← h.reads b z.low e₁.untri,← h.reads b (z.pre j).low e₂.untri]
  have cancel {z f l t c w : g.K} (p : z = f+l) (q : f = w+c) (r : z = w+t) :
      c - (t - l) = 0 := by linarith only [p,q,r]
  exact cancel (h.charge b t) (h.charge b u) (h.charge b v)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio.Key
