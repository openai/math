module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Tick
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Threads
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof

/-!
# Lift scalars to seed edges
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stern

open _root_.CategoryTheory DG Lab Probe Filter
open Supply PIT Emission Oriel
open scoped Ac

section Read

variable {B : Bench} (p : Lamp B) (τ : Scalar p.C)

-- Scalar compatibility is stated for right spectators; aprons use left.
lemma compat_wl (h : p.Compatible τ) (X Y : B.N) :
    p.eye.active.wl X (τ.app (p.eval Y)) = τ.app (p.eval (X ⊗ₒ Y)) := by
  apply (p.eval.map_isIso (tBraid X Y).hom_isIso).cancel_right.mp
  rw [p.eye.active.wl_braid, ← h]
  exact τ.natural _

-- Viewing a seed edge in an apron. Apply 'Sees', compatibility and naturality
-- around the approximation-free identification of the spectator product.
lemma eye_plug (h : p.Compatible τ) (a : Apron B.N)
    {X : B.N} {f : B.Arr X X} {g : B.Arr (a.plug X) (a.plug X)}
    (see : a.Sees B.A f g)
    (hf : p.eye.map f = τ.app (p.eval X)) :
    p.eye.map g = τ.app (p.eval (a.plug X)) := by
  have k := congrArg p.eye.map see
  rw [p.eye.map_seq, p.eye.map_seq, p.eye.map_passive, p.eye.map_wl, hf,
    compat_wl p τ h] at k
  apply (p.eval.map_isIso (a.fit X).hom_isIso).cancel_left.mp
  exact (τ.natural _ |>.trans k).symm

end Read

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} (U : UFrame I) (F : Face) (m : T.Records) (c : Seal.Mode)
  (w : (x.scene U F m).seed.Obj)

local notation "b" => bare x U F m
local notation "M" => x.machine m

-- Witnessing condition on a seed edge: for all packets, yearwise view of the
-- stamped seed edge equals the scalar. Thus on passing to the year's roll the
-- stroke agrees with the scalar, through actual 'totalIso'.
def Fires (τ : Scalars (x.lamp m)) (d : (b).seeds.edge w w) :=
  ∀ (p : (b).test.Packet) (i : I),
    (x.viewer m).map ((b).stampMX ((b).grove.mx _ d) p.val) i = (τ i).app _

lemma exists_firing (τ : Scalars (x.lamp m))
    (compat : ∀ i, (x.lamp m i).Compatible (τ i))
    (lift : ∀ i (X : (M).N i), ∃ f : Mor X X, (x.lamp m i).eval.map f = (τ i).app _) :
    ∃ d, Fires U F m w τ d := by
  -- Lift to passive arrows on the auxiliary part, year by year.
  choose f hf using fun i => lift i (((b).grove.grain w.1).aux i)
  have free : (b).grove.hedge.Open := rfl
  let g := fun i => ((M).bench i).F.map (f i)
  refine ⟨free.static _ w.1 w.1 rfl g
    (.of_forall fun i => ((M).bench i).s.supports_passive _ _) w.2, ?_⟩
  intro p i
  -- Whiskering by stamp and packet views this arrow in an apron.
  let := Rollout.tools
  let s := (b).stamp.batch i
  let a := ((b).grove.grain w.1).atom i
  let t := p.val.box i
  exact eye_plug _ _ (compat i) _ (Rollout.sees_add M i s a.g t (g i)) (hf i)

omit [Serre.Available] in
lemma stitch {C D : Type} [Category* C] [Category* D] (G : C ⥤ D)
    {X Y : C} {Z : D} (f : X ⟶ X) (k : Y ⟶ Y) (g : Z ⟶ Z)
    (a : Z ⟶ G.obj X) (u : X ⟶ Y)
    (h : g ≫ a = a ≫ G.map f) (hu : f ≫ u = u ≫ k) :
    g ≫ (a ≫ G.map u) = (a ≫ G.map u) ≫ G.map k := by
  rw [← Category.assoc, h, Category.assoc, Category.assoc, ← G.map_comp, hu, G.map_comp]

lemma fires_seen (e : Eyed U F m c w)
    {τ : Scalars (x.lamp m)} {d : (b).seeds.edge w w} (h : Fires U F m w τ d) :
    e.seen.map (((x.scene U F m).gen c).map d) ≫ e.mark =
      e.mark ≫ e.Y.up.map (e.scalar τ) := by
  let t := (step x U).totalIso _ e.ok
  let a := (e.S.vertex w).iso e.p e.live
  refine stitch e.Y.up ((b).roll.stroke d e.p) (e.scalar τ) _ a.hom t.hom
    (e.S.naturality d e.p e.live e.live) ?_
  let k := (b).stampMX ((b).grove.mx _ d) e.p.val
  have nat := (step x U).totalMap_hom _ _ e.ok e.ok ((x.viewer m).map k)
  exact nat.trans (congrArg (fun f => t.hom ≫ₐ (step x U).map e.vault e.vault f) (funext (h e.p)))

/-- Existence of a tick in any sequence of years for which we have
* scalar compatibility for right spectators, and
* passive lifts object by object (they needn't be chosen naturally).
No Year validity hypotheses are necessary. -/
public theorem tick (τ : Scalars (x.lamp m))
    (compat : ∀ i, (x.lamp m i).Compatible (τ i))
    (lift : ∀ i (X : (M).N i), ∃ f : Mor X X, (x.lamp m i).eval.map f = (τ i).app _) :
    Tick U F m c w τ := by
  obtain ⟨d, hd⟩ := exists_firing U F m w τ compat lift
  exact ⟨_, .of_forall fun _ e _ => fires_seen U F m c w e hd⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Stern
