module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Estate.Loom
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard.Workshop.Sanction
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Estate.Prizes

/-!
# Entry to the workshop: channels, model prices
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker

open AG
open Pillar


namespace Estate
open Orchard Workshop
variable {σ τ : Type}

namespace Channel
variable {G : Ground}
  {IS : Type} [Fintype IS] [DecidableEq IS] {S : Shape (.mk G IS)}
  {IT : Type} [Fintype IT] [DecidableEq IT] {T : Shape (.mk G IT)}
variable {A : Bunker S} {B : Bunker T}
variable {E : A.Estate σ} {F : B.Estate τ}
variable {c : E.Channel F}
variable {i : A.I} {j : B.I} {f : (A.M i).Transplant (B.M j)}
variable {d : A.Site → ℝ}

lemma Covers.rep (h : c.Covers f) (hd : A.Has i d) :
    B.fee j (f.fee (A.rep i d)) = c.pull d := by rw [h.fee,hd]

lemma Covers.jamb (h : c.Covers f) (p : B.Policy) (hd : A.Jamb i d) :
    B.Jamb j (c.pull d) := by
  rw [← h.rep hd.has]
  exact p.jamb (h.eff hd.eff)

lemma Good.accepts (D : A.Ledger) (D' : B.Ledger) (s : E.Sound) (t : F.Sound) (g : c.Good) :
    (F.loom D').Accepts (E.loom D) (c.road D D') where
  toGood := g.road_good D D' s.toFiltered
  gate := by
    rintro d ⟨i,hd⟩
    obtain ⟨_,_,h⟩ := g.covers i
    exact (h.jamb t.toPolicy hd).latch
  quiet := by
    rintro d x a _ ⟨i,hd,ha,q⟩
    obtain ⟨j,f,h⟩ := g.covers i
    change F.Quiet (c.pull d) (c.w x) (c.pull a)
    rw [← h.rep ha]
    refine ⟨j,h.jamb t.toPolicy hd,B.has_fee ..,?_⟩
    unfold side
    rw [t.crown_fee,← h.pull_H,t.rep_eq (h.rep hd.has),h.supp hd.eff]
    exact q.pull f.map

end Channel

variable {R : Roster} {S : Shape R} {B : Bunker S} {E : B.Estate σ}
open Lab Orchard.Prices


variable [Finite τ]

lemma still_trivialOn {Q : Counter S τ} {d : Q.E} {z} {n} (p : Q.M.Day n)
    (h : Q.desk.trivialOn d z) : Still (Q.H z) (Q.M.supp (Q.costs.eCost d)) := by
  have e := Q.costs.eff d
  refine Still.of_pull (p.closed e) (p.stable e) (fun b g =>
    h b.map b.reduced (fun x => ?_))
  rw [Space.ptMap_comp]
  exact g ⟨x,rfl⟩

lemma roof_slide {Q : Counter S τ} {d : Q.E} {z} {n} (p : Q.M.Day n)
    (h : Roof Q d z) (v : EPicR Q.M.special.gd) :
    ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x ∈ Q.M.supp (Q.costs.eCost d),
      Q.H z + u • v ∈ Q.M.special.gd.weakAt x := by
  obtain ⟨y,pos,h⟩ := h
  have g := still_trivialOn p h
  rw [map_sub] at g
  have e : ∀ᶠ u in 𝓝 (0 : ℝ), Q.H y + u • v ∈ Q.M.special.gd.positive :=
    ((Pattern.const _).add ((Pattern.const _).smul continuous_id')).eventually (by simpa)
  filter_upwards [e] with u hu
  intro x hx
  simpa only [← add_assoc,sub_add_cancel] using
    add_mem (g.weakAt hx) (GD.mem_weak_iff.mp (GD.positive_weak hu) x)


lemma Sound.sanction (s : E.Sound) (D : B.Ledger) (i : B.I)
    (r : (τ → ℝ) →ₗ[ℝ] (σ → ℝ)) :
    (E.loom D).Sanction (E.prices D i r) where
  toGood := s.prices_good D i r
  gate d := s.latch (i := i) ((E.counter i r).costs.eff d)
  rich d z h := by
    refine ⟨i,s.jamb ((E.counter i r).costs.eff d),B.has_fee ..,?_⟩
    rw [prices_fee,s.crown_fee]
    exact h
  apart d e h x :=
    (x.gauge i).apart ((E.counter i r).costs.eff d) ((E.counter i r).costs.eff e) h
  shelter := by
    intro d z h
    let Q := E.counter i r
    let d₀ := Q.costs.eCost d
    filter_upwards [roof_slide (Q := Q) (s.day i) h ((B.M i).cl d₀)] with u hu
    change E.Sheltered (B.fee i d₀) _ (B.fee i (Q.fee z) - u • B.fee i d₀)
    rw [← map_smul, ← map_sub]
    refine ⟨i,s.jamb (Q.costs.eff d),B.has_fee ..,?_⟩
    rw [s.crown_fee,H,map_sub,map_smul,← sub_add]
    unfold Calm side
    rw [s.rep_fee]
    exact hu

end Estate
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
