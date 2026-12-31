module

public import OAI.NumberTheory.Langlands.LatticeModifications.TreeRootCable
public import OAI.NumberTheory.Langlands.LatticeModifications.Scope

/-!
# Lifting cable passages; extension laws

Arithmetic record layer on deck roots. We can fill out any
reel-compatible prescriptions on a finite set of subdecks
(here done for two vertices). First lift
arbitrarily, overwrite the prescribed entries, and finally repair.

Exports `themeGrow` and `cableKit` (not instances).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Theme Supply Filter
open scoped Classical

theorem themeGrow : GrowLaw where
  extend {I U S A d} v _ k Z g h := by
    obtain ⟨x,ok,hx⟩ := k.glue v Z Prod.fst (fun a => a.2.plan)
      (fun a m => (g a m).1) (fun a m => (g a m).2.2) h
    exact ⟨_, Patch.write_ok ok, fun a m => (hx a m).symm⟩

variable {I J : Type} {U : UFrame I} {V : UFrame J} {T : Theme J}

namespace Script.Reel

lemma Works.repair {S : Script} {r : Reel S T} {s x y}
    (wr : r.Works V) (hx : x.On s) (k : r.On s x y) : r.On s x (Agenda.repair y) := by
  intro w h
  induction w using WellFounded.induction (wellFounded_lt (α := Sigils)) with
  | h w ih =>
    have h' := wr.tie (k _ h) x (Agenda.repair y) (fun a ha => ih a ha (ha.1.trans h))
    rw [hx _ h] at h'
    exact wr.congr (.of_forall fun _ => (Plan.repair_eq _ _).symm) h'

end Script.Reel

namespace Theme.Cable

variable {S : Theme I} {p : U.Branch V} {r : S.Cable T}
variable {d a : Deck U} {e b : Deck V} {A : S.Patch} {B : T.Patch}
variable {x : S.Records} {y : T.Records} {z z' : ∀ j, (T j).Plan}

def Aligned (r : S.Cable T) (d : Deck U) (x : S.Records) (z : ∀ j, (T j).Plan) : Prop :=
  ∀ᶠ i in U.f, (r.line i).On (d.sigils i) (x.plan i) z

lemma Aligned.sub (v : d.Valid) (s : a ⊆ d) (h : r.Aligned d x z) : r.Aligned a x z :=
  h.mono fun _ h _ hw => h _ (hw.trans (v.sigils_sub s _))

lemma Goes.sub (v : d.Valid) (s : a ⊆ d) (h : r.Goes d x y) : r.Goes a x y :=
  Aligned.sub v s h

lemma Works.exists_aligned (wr : r.Works p) (d : Deck U) (x) :
    ∃ z, r.Aligned d x z := by
  let F (i : I) (w) := Classical.epsilon ((r.line i).rel w (x.plan i w))
  refine ⟨fun j w => F (p.base j) w j, wr.mono fun i wr w _ => ?_⟩
  apply wr.congr _ (Classical.epsilon_spec (wr.lifts w (x.plan i w)))
  change ∀ᶠ j in (p.over i).f, F i w j = F (p.base j) w j
  filter_upwards [p.back i] with j h
  rw [h]

lemma Aligned.repair (wr : r.Works p) (h : r.Aligned d x z) (hx : Agenda.On d x.plan) :
    r.Aligned d x (Agenda.repair z) := by
  filter_upwards [wr,h,hx] using fun _ wr h hx => wr.repair hx h

lemma Aligned.replace (wr : r.Works p) (sync : a.Sync p.base b)
    (h : r.Aligned d x z) (h' : r.Aligned a x z') :
    r.Aligned d x (Agenda.replace z b z') := by
  filter_upwards [wr,h,h'] with i wr h h' w hw
  have he : ∀ᶠ j in (p.over i).f, b.sigils j = a.sigils i := by
    filter_upwards [p.back i] with j hj
    rw [← hj,Deck.sigils,Deck.sigils,sync.tray]
  by_cases k : w ⊆ a.sigils i
  · refine wr.congr ?_ (h' w k)
    filter_upwards [he] with _ he
    exact (ite_eq_left (he.symm ▸ k)).symm
  refine wr.congr ?_ (h w hw)
  filter_upwards [he] with _ he
  exact (ite_eq_right (he.symm ▸ k)).symm

lemma Passage.checks (sync : d.Sync p.base e) (pass : r.Passage p d A B) (hx : A.OK d x)
    (h : r.Goes d x y) (b : Deck V) (s : b ⊆ e) (n : b.Nonempty) :
    ∀ᶠ j in V.f, Agenda.Checks B.agenda (b.epoch.inn j) b.sigils y.plan := by
  let a := d.select b.names
  have syn : a.Sync p.base b := sync.sub_right s
  have sd : a ⊆ d := d.select_subset _
  have ne := syn.nonempty_iff.mpr n
  obtain ⟨c,m⟩ := ne
  apply pass_after_epoch p (syn.epoch ⟨c,m⟩) (syn.left.zoom_fresh m)
  filter_upwards [pass a sd ⟨c,m⟩, hx.checks a sd ⟨c,m⟩,
    a.epoch.eventually_iff.mp (h.sub sync.left sd)] with i hi hx h
  have h1 := hi x y h hx
  simp only [syn.tray] at h1
  exact h1

lemma Aligned.finish (wr : r.Works p) (sync : d.Sync p.base e)
    (pass : r.Passage p d A B) (hx : A.OK d x)
    (h : r.Aligned d x z) :
    B.OK e (B.write e (Agenda.repair z)) ∧
      r.Goes d x (B.write e (Agenda.repair z)) := by
  have k : r.Goes d x (B.write e (Agenda.repair z)) := h.repair wr hx.on
  exact ⟨Patch.write_ok ⟨Agenda.on_repair e z,pass.checks sync hx k⟩,k⟩

theorem Passage.law (wr : r.Works p) (sync : d.Sync p.base e)
    (pass : r.Passage p d A B) (hx : A.OK d x) :
    r.Law p d e A B x where
  checks _ := pass.checks sync hx
  exists_lift := by
    obtain ⟨z,h⟩ := wr.exists_aligned d x
    exact ⟨_, h.finish wr sync pass hx⟩
  pair {c c' t t'} y y' mc mc' mt mt' ne hy hy' := by
    obtain ⟨z,h⟩ := wr.exists_aligned d x
    have h1 := h.replace wr (Deck.sync_singleton hy.1) (z' := y.plan) hy.2.1
    have h2 := h1.replace wr (Deck.sync_singleton hy'.1) (z' := y'.plan) hy'.2.1
    have e1 := Agenda.agree_replace z {t} y.plan
    have e2 := Agenda.agree_replace (Agenda.replace z {t} y.plan) {t'} y'.plan
    have k : Agenda.Agree (({t'} : Deck V) ∩ {t}) y'.plan y.plan := by
      apply Agenda.agree_overlap hy'.2.2 hy.2.2
      rintro ⟨u,m⟩
      obtain ⟨rfl,rfl⟩ := (Finset.mem_inter.mp m).imp Finset.mem_singleton.mp Finset.mem_singleton.mp
      exact absurd (sync.left.names mc mc' (hy.1.name.trans hy'.1.name.symm)) ne
    have e12 := e1.replace sync.right (Finset.singleton_subset_iff.mpr mt')
      (Finset.singleton_subset_iff.mpr mt) k
    obtain ⟨ok,g⟩ := h2.finish wr sync pass hx
    exact ⟨_, ok, g, (e12.repair hy.2.2).symm, (e2.repair hy'.2.2).symm⟩

end Theme.Cable

theorem cableKit : CableKit where
  law _ _ _ _ _ _ _ := Cable.Passage.law

end OAI.NumberTheory.Langlands.LatticeModifications
