module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Air
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Anchor
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth

/-!
# Testing satellite switches with passive columns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.EWSwitch

open PIT Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} (s : Station I) {p : Lamps M}

variable {κ : Type*} [Serre.Available.{0}]

abbrev combine (X Y : Battery M) : Battery M := fun i => X i ⊗ₒ Y i
abbrev Column (E V : Battery M) := ∀ i, Mor (E i) (V i)
abbrev Draw (p : Lamps M) (X : Battery M) := ∀ i, (p i).Cut (X i)

def SmallRank (V : Battery M) := ∀ᶠ i in s.U.f, (M.bench i).rank (V i) ≤ 1

def castOn {X E V : Battery M} (A : Draw p X) (f : Column E V) :
    Draw p (combine X V) :=
  fun i => ((p i).eval.map (X i ◁ₐ f i)).push ((p i).wr (A i) (E i))

abbrev dst (p : Lamps M) (X : Battery M) : (air s p).world :=
  (air s p).fuse.obj fun i => (p i).eval (X i)

abbrev view {X : Battery M} (A : Draw p X) : Sb (dst s p X) :=
  (air s p).fuse.cut A

/-- Two families of marked cuts are indistinguishable with any common
small spectator, even testing incidence against the images through any
small passive column. -/
def Similar {X Y : Battery M} (A : κ → Draw p X) (B : κ → Draw p Y) :=
  ∀ V, SmallRank s V → ∃ e : IsoA (dst s p (combine X V)) (dst s p (combine Y V)),
    ∀ E, SmallRank s E → ∀ (f : Column E V) k,
      e.hom.push (view s (castOn (A k) f)) = view s (castOn (B k) f)

variable {s} {X Y Z : Battery M}
variable {A : κ → Draw p X} {B : κ → Draw p Y} {C : κ → Draw p Z}

theorem Similar.symm (h : Similar s A B) : Similar s B A := by
  intro V hv
  obtain ⟨e,he⟩ := h V hv
  refine ⟨e.symm, fun E hE f k => ?_⟩
  change e.inv.push _ = _
  rw [← he E hE, ← Mor.seq_push, e.hom_inv, Mor.aid_push]

theorem Similar.trans (h : Similar s A B) (h' : Similar s B C) : Similar s A C := by
  intro V hv
  obtain ⟨e,he⟩ := h V hv
  obtain ⟨d,hd⟩ := h' V hv
  refine ⟨e.trans d, fun E hE f k => ?_⟩
  change (e.hom ≫ₐ d.hom).push _ = _
  rw [Mor.seq_push, he E hE, hd E hE]

abbrev trail (P : Draw p X) (V : Battery M) : Draw p (combine X V) :=
  fun i => (p i).wr (P i) (V i)

/-- Whisker annual cuts; survives passage through fog. -/
theorem view_trail_le (hp : ∀ i, (p i).Good) {P Q : Draw p X}
    (h : view s P ≤ view s Q) {V} (hv : SmallRank s V) :
    view s (trail P V) ≤ view s (trail Q V) := by
  replace h := (subtle_iff_air s p P Q).mpr h
  apply (subtle_iff_air s p ..).mp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun i => (p i).ν_nonneg _) ?_
  filter_upwards [hv] with i hi
  dsimp [trail]
  rw [(hp i).ν_defect_wr]
  exact mul_le_of_le_one_right ((p i).ν_nonneg _) hi

theorem view_trail_eq (hp : ∀ i, (p i).Good) {P Q : Draw p X}
    (h : view s P = view s Q) {V} (hv : SmallRank s V) :
    view s (trail P V) = view s (trail Q V) :=
  le_antisymm (view_trail_le hp h.le hv) (view_trail_le hp h.ge hv)

abbrev Edge (p : Lamps M) (X Y : Battery M) :=
  ∀ i, Mor ((p i).eval (X i)) ((p i).eval (Y i))

abbrev cross (s : Station I) (a : Edge p X Y) : Mor (dst s p X) (dst s p Y) :=
  (air s p).fuse.map a

abbrev trailEdge (a : Edge p X Y) (V : Battery M) :
    Edge p (combine X V) (combine Y V) :=
  fun i => (p i).eye.active.wr (a i) (V i)

theorem cross_trail_iso (hp : ∀ i, (p i).Good) {a : Edge p X Y}
    (ha : (cross s a).IsIso) {V} (hv : SmallRank s V) :
    (cross s (trailEdge a V)).IsIso := by
  rw [Mor.isIso_iff, Mor.monic_iff_ker, Mor.epic_iff_range]
  let F := (air s p).fuse
  constructor
  · have h : view s (fun i => (a i).ker) = view s (X := X) (p := p) (fun _ => ⊥) :=
      (F.cut_ker a).trans (ha.monic.ker.trans (F.cut_bot _).symm)
    exact (F.cut_ker _).symm.trans
      (((air s p).cut_congr (Eventually.of_forall fun i =>
        ((hp i).bright.wr_ker ..).symm)).trans ((view_trail_eq hp h hv).trans
        (((air s p).cut_congr (Eventually.of_forall fun i =>
          (hp i).bright.wr_bot ..)).trans (F.cut_bot _))))
  · have h : view s (fun i => (a i).range) = view s (X := Y) (p := p) (fun _ => ⊤) :=
      (F.cut_range a).trans (ha.epic.range.trans (F.cut_top _).symm)
    exact (F.cut_range _).symm.trans
      (((air s p).cut_congr (Eventually.of_forall fun i =>
        ((hp i).bright.wr_range ..).symm)).trans ((view_trail_eq hp h hv).trans
        (((air s p).cut_congr (Eventually.of_forall fun i =>
          (hp i).bright.wr_top ..)).trans (F.cut_top _))))

theorem similar_edge (hp : ∀ i, (p i).Good) (a : Edge p X Y)
    (ha : (cross s a).IsIso)
    (moves : ∀ k, (cross s a).push (view s (A k)) = view s (B k)) :
    Similar s A B := by
  intro V hv
  refine ⟨(cross_trail_iso hp ha hv).iso, fun E hE f k => ?_⟩
  let R : Draw p Y := fun i => (a i).push (A k i)
  let g := air s p
  have hr : view s R = view s (B k) := (g.fuse.cut_push ..).trans (moves k)
  calc
    (cross s (trailEdge a V)).push _ =
        view s (fun i => (trailEdge a V i).push (castOn (A k) f i)) :=
      (g.fuse.cut_push ..).symm
    _ = view s (castOn R f) := by
      apply g.cut_congr
      refine Eventually.of_forall fun i => ?_
      dsimp only [castOn, R, trailEdge]
      rw [(hp i).bright.wr_push, ← Mor.seq_push, ← Mor.seq_push,
        Active.wr_natural]
    _ = view s (castOn (B k) f) :=
      (g.fuse.cut_push _ (trail R E)).trans
        ((congrArg _ (view_trail_eq hp hr hE)).trans (g.fuse.cut_push ..).symm)

theorem similar_eq (hp : ∀ i, (p i).Good) {A' : κ → Draw p X}
    (h : ∀ k, view s (A k) = view s (A' k)) : Similar s A A' := by
  refine similar_edge hp (fun _ => aid _) ?_ (fun k => ?_)
  · rw [cross, Fuse.map_aid]
    exact (IsoA.refl _).hom_isIso
  · rw [cross, Fuse.map_aid, Mor.aid_push, h]

/-- Shuttle through the four legs of a kite, carrying any family of protected plates. -/
theorem similar_stamps {B : Kite.Provider M} (ha : Anchor s p B)
    {a b : Stamp M} (bal : Stamp.Balanced s a b)
    {x c} (hc : Draftable s x c) (fa : a.Fits s c) (fb : b.Fits s c)
    (P : κ → Plate p) (prot : ∀ k, Protected s B x (P k))
    {u : Receipts M (a.batch.mul c)} (hu : Receipts.Valid s.U u)
    {v : Receipts M (b.batch.mul c)} (hv : Receipts.Valid s.U v) :
    Similar s (fun k => (P k).claim u) (fun k => (P k).claim v) := by
  let r : Region M := fun _ => ⊤
  have bank : BankZone s.U r :=
    Eventually.of_forall fun i => (M.bench i).S.bank_top
  have step {w z : Batch M.N} {t : Tape M w z}
      (firm : Swarm s x w ∧ Swarm s x z ∧ t.Neutral s p)
      (lifts : ∀ k, t.Fills s (P k) (P k))
      {i : Receipts M w} (hi : Receipts.Valid s.U i) :
      Similar s (fun k => (P k).claim i)
        (fun k => (P k).claim (Office.forms M z)) := by
    obtain ⟨hw,hz,ht⟩ := firm
    apply similar_edge (fun j => (ha.full j).toGood) (t.map p)
      ((t.neutral_iff_air s p).mp ht)
    intro k
    exact le_antisymm
      ((t.sends_iff_air ..).mp ((prot k).tight hw hz t) _ _ hi (hz.forms ha.wealth))
      ((t.fills_iff_air ..).mp (lifts k) _ _ hi (hz.forms ha.wealth))
  obtain ⟨la,lm,rb,rm⟩ := ha.flies.firm bal bank x c hc fa fb
  have pay k := (prot k).lifts a b r bal bank c hc fa fb
  have mid := lm.1.forms ha.wealth
  apply (step la (fun k => (pay k).1) hu).trans
  apply (step lm (fun k => (pay k).2.1) mid).symm.trans
  exact (step rm (fun k => (pay k).2.2.2) mid).trans
    (step rb (fun k => (pay k).2.2.1) hv).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.EWSwitch
