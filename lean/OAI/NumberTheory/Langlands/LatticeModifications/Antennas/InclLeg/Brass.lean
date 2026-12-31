module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.HornLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Whistle.Huff
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Single

/-! # Inclusion beats are backed -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open _root_.CategoryTheory DG Emission Supply PIT

open Cache Cache.Freight Filter Probe
open scoped Ac

namespace InclLeg

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m n : S.Records}
    {α : house x U F m ⟶ house x U F n}
    {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}
variable (g : InclLeg α) (l : InclDial x U F m n d s)
variable (k : Whistle x U F n (stamp x U F m n))

lemma echo_lit : (g.echo l).Lit := AF.scales_id _

include l in
lemma ready (v : (net x U F m).Obj) :
    Whistle.ready x U F n (stamp x U F m n) (g.inc.graph.obj v) :=
  (g.placed l).seed (v,0)

variable {k} (w : k.Blow l.tgt)

abbrev hit : g.RightKnock l :=
  w.knock (g.echo_lit l)

abbrev solo : Solo g.inc.graph (g.pole l) (g.echo l) :=
  (Reel.refl _).yoke (g.hit l w).reel (fun _ => trivial) (g.ready l) (g.yoke l)

lemma chord (v : (net x U F m).Obj) (t : σ → ℚ) (h j) :
    ((g.solo l w).iso v (bundle d t) h j).hom =
    g.fee l v t ≫ₐ (g.echo l).echo k v.val t := by
  refine (congrArg Iso.hom (g.contact_iso l (g.hit l w) (g.ready l) v _ h j)).trans ?_
  exact congrArg (fun f => g.fee l v t ≫ₐ f) (w.echo (g.echo_lit l) (g.ready l v) t j)

lemma backed : Backed (g.solo l w) (g.beat l k) := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩ i h
  cases h with
  | hear v _ h =>
    exact Licensed.ok (z := g.solo l w) v _ <|
      h.mono fun t e _ _ => e.trans (g.chord l w v t ..).symm

variable [MintLaw] [PricingAPI] [ScannerLaw] [PrismLaw] [Bare.Hand]

theorem music {p t} {c : Carriers α}
    (yn : x.Grown U p t F n) (e : Sunny s) (hk : k.ok) (hc : g.Allows c)
    (a : Powered x U F m) (b : Powered x U F n) (u : LengthComplete g.common.C) :
    Music α c (g.beat l k) := by
  have v := k.blow yn.choose_spec hk (Whistle.seated _ _ (g.placed l))
  obtain ⟨i,hi⟩ := hc
  exact Antennas.solo _ e a b (g.lit l) (g.echo_lit l) g.linked.reach u
    (g.solo l v) i hi (g.backed l v)

end InclLeg

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
