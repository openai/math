module
public import OAI.NumberTheory.Langlands.Fender
public import OAI.NumberTheory.Langlands.Reservoir.Timber
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rivet
public import OAI.NumberTheory.Langlands.Reservoir.Pier
public import OAI.NumberTheory.Langlands.Cuts.Chute
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.CuffHeart
import OAI.NumberTheory.Langlands.Reservoir.FloatLaw

/-! Anchor loops give a fender. Application to Piers as local width witnesses. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac

open LatticeModifications PIT DG Filter
variable {I D : Type} [AddCommGroup D] {R : River I} {b : R.Boat}
  {H : Hedge b.M} {eff : D → Prop}

local notation "U" => H.st.U
local notation "G" => H.grove.seeds eff

open _root_.CategoryTheory
variable {C : TriCat.{0}} {y : (H.grove.seeds eff).Rep C}


theorem anchor_exists (k : H.Oar) (x : (G).Obj) (d : ℝ) :
    ∃ e, Anchor d x e := by
  choose f hf using fun i => (R.P i).W.exists_period (x.1.1.aux i) d
  refine ⟨_, k.clear, (fun i => (R.bench i).s.move (k.m i) (f i)), ?_, ?_, rfl⟩
  · exact k.into.mono fun i p => (((R.bench i).s.supports_top _).move _).mono p
  · exact .of_forall fun i => (hf i).move (R.P i).R _

open Supply

@[expose] def fender (h : Rivet y) (k : H.Oar) (x : (G).Obj) : Fender (y.obj x) where
  loop d f := ∃ e, Anchor d x e ∧ f = y.map e
  any d _ := by
    obtain ⟨_, he⟩ := anchor_exists k x d
    exact ⟨_, _, he, rfl⟩
  id := by
    refine ⟨_, ⟨k.clear, (fun i => aid _), ?_, ?_, rfl⟩, ?_⟩
    · exact .of_forall fun i => Stored.supports_aid ..
    · exact .of_forall fun i => Wires.period_of_iso (.aid _)
    · symm
      exact h.refl (.of_forall fun _ => rfl)
  seq ha hb := by
    rintro ⟨_, ⟨o, f, hf, p, rfl⟩, rfl⟩ ⟨_, ⟨o', g, hg, q, rfl⟩, rfl⟩
    refine ⟨_, ⟨o, (fun i => f i ≫ₐ g i), ?_, ?_, rfl⟩, ?_⟩
    · exact (hf.and hg).mono fun _ t => t.1.seq t.2
    · exact (p.and q).mono fun _ t => t.1.seq t.2 ha hb
    · exact h.seq (.of_forall fun i => Ent.ofEq_seq
        (x := x.1.1.atom i) (y := x.1.1.atom i) (z := x.1.1.atom i)
        (b.M.R i) (R.bench i).A rfl rfl (f i) (g i))

end OAI.NumberTheory.Langlands.Reservoir
end
end

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac

open LatticeModifications PIT DG Filter
variable {I D : Type} [AddCommGroup D] {R : River I} {b : R.Boat}
  {H : Hedge b.M} {eff : D → Prop}

local notation "U" => H.st.U
local notation "G" => H.grove.seeds eff

open _root_.CategoryTheory
variable {C : TriCat.{0}} {y : (H.grove.seeds eff).Rep C}


open TriCat Topology

variable {w d : ℝ} {x : (H.grove.seeds eff).Obj} {T : C} {q : y.obj x ⟶ T}

lemma _root_.OAI.NumberTheory.Langlands.TriCat.Cuff.sluice {X Y : C} {p : X ⟶ X} {q : X ⟶ Y}
    (h : Cuff p q) (P : Cuts C) : P.Sluice p q := by
  intro r hx
  have hy := h.chain.ioc hx
  obtain ⟨_, g⟩ := h
  have s := (Cuts.cuffPair_iff (P := P) (X := ⟨_, hx⟩) (Y := ⟨_, hy⟩)).mp g
  exact ⟨hx, hx, hy, s.pq, s.epic⟩

namespace Pier

lemma cuff (h : Pier y w d x q) (k : H.Oar) {f} (hf : Anchor d x f) :
    Cuff (y.map f) q := by
  obtain ⟨g, hg⟩ := anchor_exists k x (w-d)
  exact ⟨_, h _ _ hf hg⟩

lemma chain (h : Pier y w d x q) (k : H.Oar) : CuffChain q := by
  obtain ⟨_, hf⟩ := anchor_exists k x d
  exact (h.cuff k hf).chain

private lemma good (h : Pier y w d x q) (r : Rivet y) (k : H.Oar) :
    (fender r k x).Good w d q := by
  rintro _ ⟨_, hf, rfl⟩ _ ⟨_, hg, rfl⟩
  exact h _ _ hf hg

lemma charge (h : Pier y w d x q) (r : Rivet y) (k : H.Oar)
    (s : Breakwater y w) (lo : 0 < d) (hi : d ≤ w)
    {P : Price C} {p : ℝ} (hx : ∀ᶠ t in 𝓝 p, P.Ioc t (t+1) (y.obj x)) :
    P.Z T = (d/w) • P.Z (y.obj x) := by
  have wet : (fender r k x).Wet w := by
    intro a ha i
    obtain ⟨_, _, g⟩ := s a ha i x
    exact ⟨_, _, g.good r k⟩
  exact wet.charge hx lo hi (h.good r k)

end Pier
end OAI.NumberTheory.Langlands.Reservoir
end
end
