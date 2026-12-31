module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Threaded
import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Cross.Columns
import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Fresh
import OAI.NumberTheory.Langlands.LatticeModifications.Smoke.Sees
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Seed links realize the columns criterion

Stability under whiskering follows by observation at each live viewer.
Joint generation follows by writing identity in the viewer coefficient
category as a sum of products of active arrows through the unit in
the restricted seed bank, then lifting to seed actions.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tale
open scoped Ac

open Cross PIT DG _root_.CategoryTheory

set_option backward.isDefEq.lazyProjDelta false

private lemma bank_wr {A C : Ac} [Tensor A] {F : AF A C} {D : Active F}
    {B : D.Bank} {a b} {f : Mor (F a) (F b)} (h : B.ok f) (d) :
    B.ok (D.wr f d) := by
  have e : D.wr f d =
      F.map (tBraid a d).hom ≫ₐ D.wl d f ≫ₐ F.map (tBraid d b).hom := by
    rw [← raₐ% D.wr_braid, ← F.map_seq, tSymmetry, F.map_aid, Mor.seq_aid]
  rw [e]
  exact B.seq (B.map _) (B.seq (B.wl _ h) (B.map _))

variable {I D ι : Type} [AddCommGroup D]
  {M : Machine I} [Serre.Available.{0}] {A : Ac.{0}} [Tensor A]
  {L : Lab ι} {m : Seal.Mode}

section
variable {F : Folio M D ι} {s : ActionA (F.V L m) A}
  {q : F.Prompt L m A} {c : q.Cue s} {x : F.seeds.Obj}

-- As Smoke.Tile.whisker, here also for non-isos.
private lemma whisker (w : c.Plays) {a b} {f : Mor (q.c.F a) (q.c.F b)} {u}
    (h : c.Sees x f u) (d) :
    c.Sees x (q.c.active.wr f d) (back u d) := by
  intro p hx
  have h' := h p hx
  rw [← w.good.active] at h' ⊢
  change _ ≫ₐ Smoke.row (c.mod p) q.c.zip (q.row x p hx) b =
    Smoke.row (c.mod p) q.c.zip (q.row x p hx) a ≫ₐ _ at h'
  change _ ≫ₐ Smoke.row (c.mod p) q.c.zip (q.row x p hx) _ =
    Smoke.row (c.mod p) q.c.zip (q.row x p hx) _ ≫ₐ _
  apply ((q.Γ p).map_isIso (s.assoc _ a d).hom_isIso).cancel_left.mp
  rw [← raₐ% AF.map_seq, back_through, raₐ% AF.map_seq,
    Smoke.row_assoc, raₐ% Smoke.row_assoc,
    raₐ% Smoke.row_extend _ _ h', Active.w_assoc]

private lemma span (w : c.Plays) {n} (v : F.studio.Valid L n)
    {r} (bank : F.room.Bank r) (sub : r ≤ F.base)
    (a) (P : Mor (s (F.X L m x) a) (s (F.X L m x) a) → Prop)
    (zero : P 0) (add : ∀ g h, P g → P h → P (g + h))
    (cell : ∀ f : Mor (q.c.F (tUnit A)) (q.c.F a), q.c.vault.holds r f →
      ∀ u, c.Sees x f u → ∀ h, P (h ≫ₐ u)) :
    P (aid _) := by
  have done : ∃ u, c.Sees x (aid (q.c.F a)) u ∧ P u := by
    refine w.good.clear.deep.rich bank a (fun f => ∃ u, c.Sees x f u ∧ P u) ?_ ?_ ?_
    · exact ⟨_, fun p h => by simp, zero⟩
    · rintro _ _ ⟨u, hu, pu⟩ ⟨t, ht, pt⟩
      refine ⟨_, fun p h => ?_, add _ _ pu pt⟩
      rw [AF.map_add, Mor.add_seq, hu p h, ht p h, Active.wl_add, Mor.seq_add]
    · intro f g hf hg _
      obtain ⟨_, hu⟩ := w.static x f (q.c.vault.mono sub _ hf)
      obtain ⟨_, ht⟩ := w.static x g (q.c.vault.mono sub _ hg)
      exact ⟨_, Smoke.sees_seq hu ht, cell _ hg _ ht _⟩
  obtain ⟨u, h, p⟩ := done
  have e : u = aid _ := Smoke.unique w v h (fun _ _ => by simp)
  rwa [e] at p
end

variable {D' : Type} [AddCommGroup D'] {R : M.Revision} {U : UFrame I}
  {s : Bench.Setting U M.bench}
  {f : Folio M D ι} {f' : Folio (M.revise R) D' ι}
  {c : s.Tinsel A}
  {a : Pan f L m c} {b : Pan f' L m c}
  (j : (pin f U).hedge.Includes (pin f' U).hedge)
  (k : (relief (pin f U).eff).Map (relief (pin f' U).eff))

local notation "F" => pin f U

variable
  (d : ((pin f U).venue L m).C ⟶ ((pin f' U).venue L m).C)
  (g : ((pin f U).gen L m).post d.h ≅ ((pin f' U).gen L m).pre (j.graph.box k))
  (v : a.e.action.Move b.e.action (acFunctor d.h))

local notation "γ" => xport j k d g

variable {j k d g v}

public theorem Copy.cross [Golden] (h : Copy a b j k d g v)
    (ha : a.Ready) (hb : b.Ready) (x z w) :
    Cross v ((F).X L m x) z w := by
  suffices C : Columns v (γ x).inv ((wheel a b j k).link x) from
    C.cross a.e.coherent b.e.coherent (Golden.unital ha hb h x) (γ x).inv_isIso z w
  obtain ⟨S, e, -⟩ := h
  constructor
  · intro z z' l r h
    have i z : Cross.lift v (γ x).inv z = (S.app x z).hom := by
      erw [Cross.lift, e, ← raₐ% b.e.action.map_seq, IsoA.inv_hom, Mor.seq_aid,
        b.e.action.map_aid, Mor.aid_seq]
    rw [i, i]
    exact (S.link h).symm
  · rintro z z' l r ⟨f, h, i, k⟩ w
    exact ⟨_, bank_wr h w, whisker ha.plays i w, whisker hb.plays k w⟩
  · intro z P zero add cell
    refine span (r := (F).base) hb.plays hb.valid.choose_spec (bank ha) j.region z P zero add ?_
    intro f hf r hr
    obtain ⟨_, hl⟩ := ha.plays.static x f hf
    exact cell _ _ ⟨_, hf, hl, hr⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Tale
