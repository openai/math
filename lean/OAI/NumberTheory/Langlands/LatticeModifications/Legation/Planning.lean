module

public import OAI.NumberTheory.Langlands.LatticeModifications.Legation.Ledger
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology.Warranty
import OAI.NumberTheory.Langlands.LatticeModifications.MatureLot
import OAI.NumberTheory.Langlands.LatticeModifications.TiePull
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Allow
import OAI.NumberTheory.Langlands.LatticeModifications.Scope

/-!
# Appointments from a limited calendar

Given saturation on ordinary unary words on the slim face, at scheduled
zooms, construct a shared plan (sharing there; even mixed words). Visit
all rows even at broader face. The idea:

* Horizontal: through zooms even on every subdeck, work with a joint
  purse, asking only on the slim unary words. Get an eligible plan.
* At each row the specialization of the plan is still good there.
  Broader words: no need for sharing; fill independently. When we do
  the final repair, on slim words we don't have to change the specialized plan.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Legation

noncomputable section

open _root_.Filter Supply ArithmeticIntersections Arith Tender

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {D I : Type} {U : UFrame I}

section
variable {B : Backdrop} {W : WireSys B.N}

/-- Agenda: only ask on narrow face, even on a broader deck. -/
private def shared (x : D → Row S W) (g : Face) :
    ∀ _ : I, Agenda (B.script S W) :=
  fun _ w y n => w.forget.face ⊆ g → agenda (tariff x) w y n

variable {x : D → Row S W} {g f : Face}

private lemma pass_shared {a z} {y : Bid S (fun _ : I => W) (lot a z)} :
    Agenda.Pass (shared x g) U (lot a z) y ↔
      (a.face ⊆ g → a.slots.card = 1 → Pass (wallet x) U a z y) := by
  rw [← pass_iff]
  simp only [Agenda.Pass, shared, lot, Badges.forget_withZoom]
  by_cases h : a.face ⊆ g
  · simp only [h, true_implies]
  · simp [h]

private lemma can [Finite D] {t : Table} (h : t.Hydra x g)
    (s : ∀ V : UFrame I, Supple (wallet x) V f)
    {d : Deck U} (hd : d.Under f) (a : t.Annotates d) :
    Agenda.Can (shared x g) d := by
  intro c hc hn
  filter_upwards [(hd.subset hc hn).on, a c hc hn] with i r t
  refine ⟨fun b hb => ?_, fun b hb y hy m hm => ?_⟩
  · by_cases he : b.face ⊆ g ∧ b.slots.card = 1
    · obtain ⟨m, hm⟩ := h _ _ _ ⟨⟨he.1, (r.sub hb).flight⟩, he.2⟩ (t b hb)
      exact ⟨m, pass_shared.mpr fun _ _ => pass_wallet.mpr hm⟩
    exact ⟨fun _ => default, pass_shared.mpr fun u v => (he ⟨u, v⟩).elim⟩
  · refine pass_shared.mpr fun u v =>
      s _ _ _ ⟨r.sub hb, v⟩ _ (pass_shared.mp hm u v) y ?_
    exact fun e he => pass_shared.mp (hy e he) ((Finset.image_subset_image he.1).trans u)

end

variable [HaveSun] [Wires.ExtensionKit.{0,0}] {W : Palace S}

/-- Place the common ledger into one row, patching on the broader words. -/
private lemma place (p : Pack W D) (k : D) {g : Face}
    {d : Deck U} (v : d.Valid)
    {m : I → p.seat.script.Plan} (hm : Agenda.OK (shared p.row g) d m)
    (ready : Agenda.Can ((p.pulp k).target I).agenda d) :
    ∃ n, ((p.pulp k).target I).OK d n ∧ p.Shares g d m k n := by
  let turn (i : I) : (p.donor k).script.Plan := fun w => p.turn k (m i w)
  let a := ((p.pulp k).target I).agenda
  let x (i : I) : (p.donor k).script.Plan :=
    fun w => if w.forget.face ⊆ g then turn i w else Agenda.autoPlan (a i) w
  have h : Agenda.Thin a d x := by
    intro c hc hn
    filter_upwards [hm.thin c hc hn, ready.thin v c hc hn] with i hi ha n
    filter_upwards [hi n, ha n] with j g b w hw ne
    unfold x
    split
    · rename_i hs
      exact fun single => g w hw ne hs single k
    · exact b w hw ne
  refine ⟨_, Theme.Patch.write_ok (h.repair v ready), ?_⟩
  filter_upwards [hm.on] with i hi w hw narrow
  have sm : (x i).Match (turn i) w := by
    intro e he
    exact ite_eq_left ((Finset.image_subset_image (Sigils.forget_mono he)).trans narrow)
  refine (sm.repair ?_ w le_rfl).symm
  apply (Ordinary.role_iff ..).mpr
  replace hi := (Ordinary.role_iff ..).mp hi
  exact fun e he => (Ordinary.emb_tie ..).symm.trans
    (congrArg _ (hi e (he.trans hw)))

open WireSys

private lemma ripe [W.Prepared] {c : Census} (e : W.Ecology c)
    (p : Pack W D) (k : D) (h : (p.pulp k).Fits) (U : UFrame I) :
    Ripe (actual (p.donor k).out (fun _ => p.t k)) U p.face := by
  have cl : Terrain.Climate U p.face (fun _ => p.t k) (p.t k) :=
    h.fits.legal.climate (.of_forall fun _ => rfl)
  exact (e.warranty (W := W) _ (p.donor k).strong (p.donor k).e (p.donor k).l).ripe cl h.fits

public theorem planner [W.Prepared] {c : Census} (e : W.Ecology c) : Planner W where
  stamp p _ _ d h a hd := by
    have s {J : Type} (V : UFrame J) : Supple (wallet p.row) V p.face := by
      refine Supple.of_forall ?_ fun _ _ _ _ => pass_wallet
      exact fun k => (ripe e p k (h.2 k) V).supple.pull_emb (fun _ => p.turn k)
    have b := can h.1 s hd a
    refine ⟨_, fun k => place p k hd.valid ((b.thin hd.valid).repair hd.valid b) ?_⟩
    exact can_of_ripe hd (fun _ => .of_forall fun _ => ripe e p k (h.2 k) _)

end
end OAI.NumberTheory.Langlands.LatticeModifications.Legation

