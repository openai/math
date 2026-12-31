module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio.Symphony
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cable.Live.Transmit
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Validity of the gathered program
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio.Symphony

open Gauge
open scoped Ac

variable {I : Type} {g : Gauge I} {v : I → Venue} {s : Format}
  [Serre.Available.{0}] [BUP.Law]
  {x : Orchestra g v s} (r : Symphony x)

abbrev cert := r.cable.cert
abbrev val (T : x.C.ac) := g.value x.P r.χ (x.C.unpack T)

omit [BUP.Law] in
lemma bound : Bound x.P r.χ 4 :=
  ⟨fun i => (r.sound i).charge, fun i => (r.sound i).charge_bound⟩

lemma cert_iff {a : house v} {U : Sb (x.L.wire s.box ⊗ₒ a)} {u} (hu : Coords U u) :
    r.cert U ↔ g.bar (fun i => (r.run i).score (u i)) = 0 := by
  unfold cert Cable.cert
  rw [r.internal hu,r.literal hu]
  exact g.sub_eq _ _

lemma amplify {B a : house v} {U : Sb (x.L.wire s.box ⊗ₒ a)}
    (hb : (tempo g v).bat B) :
    r.cert U → r.cert (amp B U) := by
  rw [r.cert_iff (coords_self U),r.cert_iff ((coords_self U).amp B)]
  exact fun h => (g.congr (.of_forall fun i => (r.sound i).amplify _ (hb i))).trans h


open Filter

omit [BUP.Law] in
private lemma narrow {T : x.C.ac} (p : x.G.Pos T) :
    ∃ A : g.Air x.P, Nonempty (IsoA A.obj T) ∧
      ∀ᶠ i in g.f, (x.P i).Icc (-1/8) (1/8) (A.1 i) := by
  obtain ⟨A,⟨e⟩,w⟩ := x.sound.narrow (Y := x.C.unpack T) p
  exact ⟨A,⟨⟨x.C.packMor e.hom,x.C.packMor e.inv,e.hom_inv_id,e.inv_hom_id⟩⟩,
    w.mono fun i h => ⟨fun _ lt => (x.P i).high_mono h.1 lt.le,h.2⟩⟩

lemma value {T : x.C.ac} (p : x.G.Pos T) : r.val T = g.cost _ (r.cable.mu T) := by
  obtain ⟨A,⟨e⟩,w⟩ := narrow p
  refine ((g.clear x.P).reads r.bound A e.untri).trans ?_
  refine Eq.trans ?_ ((g.cost _).iso (r.relay.mu.iso e))
  refine Eq.trans ?_ (r.relay.collect.cost A).symm
  exact g.congr (w.mono fun i h => (r.sound i).value h)

private lemma loss (A : g.Air x.P) (p : x.G.Pos A.obj) :
    g.bar (fun i => (x.X i).loss (A.1 i)) = 0 := by
  unfold Station.loss
  rw [bar_sum]
  exact Finset.sum_eq_zero (fun j _ => (x.scope.pos_iff A).mp p s.box _ (by omega))


lemma epic {T : x.C.ac} (p : x.G.Pos T) : (r.cable.d.app T).Epic := by
  obtain ⟨A,⟨e⟩,w⟩ := narrow p
  have epi : (r.cable.d.app A.obj).Epic := by
    refine (r.relay.recipe A).epic.mpr (le_antisymm ?_ (g.nonneg (fun _ => (len _).nonneg _)))
    exact (g.mono (w.mono fun i h => (r.sound i).defect h)).trans_eq
      (loss A (x.grid_good.of_iso p e.symm))
  have t : (r.cable.d.app A.obj ≫ₐ r.cable.mu.map e.hom).Epic :=
    epi.seq (r.cable.mu.iso e).hom_epic
  rw [← r.cable.d.natural] at t
  exact t.of_seq

lemma short {T U V : x.C.ac} {f : Mor T U} {h : Mor U V} (t : x.C.tri f.untri h.untri)
    (p : x.G.Pos T) (q : x.G.Pos V) :
    ShortExactA (r.cable.mu.map f) (r.cable.mu.map h) := by
  have m : r.val U = r.val T + r.val V :=
    (g.clear x.P).charge r.bound t.ext
  rw [r.value p,r.value q,r.value (x.grid_good.ext p q t.ext)] at m
  have e : ExactA (r.cable.mu.map f) (r.cable.mu.map h) := r.relay.cohom.pair t
  have plus {a b c d : g.K} (eq : a + b = c + d) (l : a ≤ c) (m : b ≤ d) :
      a = c ∧ b = d := by constructor <;> linarith only [eq,l,m]
  obtain ⟨a,b⟩ := plus (((g.cost _).rk_add e).trans m) ((g.cost _).rk_le_src _)
    ((g.cost _).rk_le_tgt _)
  exact ⟨(g.cost_faithful _).monic_iff.mpr a,e,(g.cost_faithful _).epic_iff.mpr b⟩

lemma live : r.cable.Live (tempo g v) (g.cost _) r.val where
  seed := x.good
  loc := g.move_exact r.loc_scale
  raw := g.castDetector r.raw_scale
  length := g.castCost r.raw_scale
  value := r.value
  battery := r.battery
  kernel := r.kernel
  amplify := r.amplify
  epic := r.epic
  short := r.short

theorem valid : x.seed.Valid (tempo g v) r.val r.prog r.cert := r.live.valid

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio.Symphony
