module

public import OAI.NumberTheory.Langlands.LatticeModifications.StageRight.Act
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Chorus
import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Spectator.Sum
import OAI.NumberTheory.Langlands.StockVault

/-!
# Working at a new actor

* `pin_static`: static lifts when measuring at a seed pinned to the
  object of a vertex of the rig, simultaneously even across
  different grids.
* `live_sum`: erasures on spectator sources are heard at sums of
  packets. For the battery convention, compare Paper 4, `pairing`
  lines 325–330.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Spectator

open scoped Ac
open StageRight Pair Encore DG

/- Can transport a static lift through pin from y to the seed.
Along pin even the frames match; thus we don't change wires and
don't need any commutation condition on the active arrow.
-/
private lemma read_pin {A C E : Ac.{0}} [Tensor A] [Abel E] [Measured E]
    {F : AF A E} {d : Active F} {rank : A → ℝ} (z : d.Zoom rank)
    {x : ActionA C A} {seed y : C}
    (t : Periscope F x z.act seed)
    (pin : IsoA seed y)
    (i : IsoA (t.view y) (F t.wire))
    (eqn : t.read.inv = t.view.map pin.hom ≫ₐ i.hom)
    {a b} {f : Mor (F a) (F b)} {u : Mor (x y a) (x y b)}
    (h : Note t.act z.zip d i.hom f u) :
    (t.go z.zip a).hom ≫ₐ t.view.map
        (((x.right a).iso pin).hom ≫ₐ u ≫ₐ ((x.right b).iso pin).inv) =
      d.wl t.wire f ≫ₐ (t.go z.zip b).hom := by
  have inv (a) : (t.go z.zip a).inv = overtone t.act z.zip t.read.inv a :=
    Mor.seq_assoc ..
  rw [IsoA.hom_seq_eq_iff]
  apply (t.go z.zip b).inv_isIso.cancel_right.mp
  rw [Mor.seq_assoc, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid, inv, inv]
  apply h.pull z.as_active (f := pin.hom) (g := aid _)
  · rw [Mor.seq_aid, eqn]
  · exact ⟨_, Mor.seq_aid _⟩
  · exact .aid_left ..
  · change _ = _ ≫ₐ ((x.right b).iso pin).hom
    rw [Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]; rfl

set_option backward.isDefEq.lazyProjDelta false

variable [Db.Law]
  {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
  {S : Store} {W : Stock A S}
  {ι : Type} {U : Studio ι} {J : Graph} {j : J.Map U.seed}
  {L : Lab ι} {m : Seal.Mode}
  {r : Rig W j} {z : W.A.Zoom (len A)}
  {s : r.Start L m} {k : Key z} {P : StageRight.Player s k}

local notation "G" => r.gauge L m
local notation "X" => fun x => Graph.Rep.obj (Scene.gen (U.stage L) m) (j.obj x)

/-- When the naked readings match the raw frames at a pinned seed,
we obtain the static lifts for its action. -/
theorem pin_static (act : P.Anchors) (x : J.Obj)
    {seed : ((U.stage L).sec m).C.triCat.ac} (pin : IsoA seed (X x))
    {I : Type*} (p : I → U.test.Packet)
    (h : ∀ i, U.roll.live (j.obj x) (p i))
    (e : ∀ i, IsoA (W.F (r.wire x (p i) (h i))) ((G).Γ (p i) seed))
    (match_frame : ∀ i,
      (e i).inv = ((G).Γ (p i)).map pin.hom ≫ₐ (s.frame x (p i) (h i)).hom) :
    Periscope.Static (x := P.act) (seed := seed)
      (fun i => ⟨(G).Γ (p i), r.wire x (p i) (h i), e i, P.mod (p i)⟩)
      z.zip W.stored r.bank := by
  intro a b f hf
  obtain ⟨u, seen⟩ := act.static x f hf
  refine ⟨_, fun i => read_pin z _ pin _ (match_frame i) (u := u) ?_⟩
  exact seen (p i) (h i)

/-- Erasures as heard on a sum of packet readings.
We allow any identification of the observation with a wire. -/
theorem live_sum
    {a b} {spark : Spark W r.bank a b}
    {u : S.Region → Tie P.showpiece a b}
    (tuned : P.Tuned spark u)
    (x : J.Obj) {I : Type} [Finite I] (p : I → U.test.Packet)
    (h : ∀ i, U.roll.live (j.obj x) (p i))
    {y c} (e : IsoA y (P.act (X x) c)) {d}
    (wire : IsoA (W.F d) (afSum (fun i => (G).Γ (p i)) y)) :
    ∀ᶠ t in S.tails, Note (choirMod (fun i => P.mod (p i))) z.zip W.A wire.inv
      (spark.arc t).hom (u t y).hom := by
  -- Compare with a wire frame given by a sum. In contrast
  -- to static lifts, here we do have commutation (eventually),
  -- thus can extend to any choice of wire.
  let atCell (i : I) :=
    (((G).Γ (p i)).iso e).trans (P.grow x (p i) (h i) c)
  let canonical := multi W.F (fun i => (atCell i).symm)
  let δ := wire.trans canonical.symm
  obtain ⟨r₀, small, support⟩ := W.stored.exists_tiny δ.hom
  filter_upwards [spark.fresh r₀ small, Filter.eventually_all.mpr
    fun i => tuned.live (h i) e (atCell i)] with t fresh cell
  apply Note.smaller z.as_active (g := δ.hom)
    ⟨_, δ.hom_inv⟩ (support.commute fresh disjoint_sdiff_self_right)
  erw [IsoA.trans_hom, wire.inv_hom_seq]
  exact sum_note (e := fun i => (atCell i).symm) cell

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Spectator
