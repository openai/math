module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Summer
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ShrinkLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EnlargeLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Hears
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Spin
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee
import OAI.NumberTheory.Langlands.LatticeModifications.Certify

/-!
# Actor through storage changes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG Supply PIT _root_.CategoryTheory

private lemma act_points [CanvasLaw] {ι : Type} {A : Ac.{0}} [Tensor A]
    {L : Lab ι} {V W : Studio ι} {c : Seal.Mode}
    {e : Performance ((V.stage L).sec c).C A}
    {f : Performance ((W.stage L).sec c).C A}
    {g : (V.stage L).seed.Rep ((W.stage L).sec c).C.Obj}
    {θ : ((V.stage L).sec c).C ⟶ ((W.stage L).sec c).C}
    {k : (V.stage L).seed.Carriage A} {w : A → ℝ}
    {r : ℝ} {b d : ℕ} (v : V.Valid L b) (t : W.Valid L d)
    (p : (V.stage L).Points c ((W.stage L).sec c) (.id _) g r θ)
    (h : ((V.stage L).bedplate c).Whistles w k e)
    (s : ((W.stage L).sec c).Revel w f)
    (ride : k.Rides g.trace f.action) :
    e.action.DSlide f.action θ := by
  -- As in Studio.Valid.acoustic (avoid large import).
  have ac : (V.stage L).Acoustic c := by
    refine ⟨v.ready, fun i j => ?_⟩
    obtain ⟨_,hz,y⟩ := v.tiny c Bool (fun z => if z then i else j)
      (e := 1/2) (by norm_num)
    refine ⟨_,hz,_,(y true).1, ?_⟩
    rw [show -(1/2:ℝ) + 1 = 1/2 by norm_num]
    exact (y false).2
  refine ac.dslide h (t.ready.clear c) s.factor
    (r := r) ?_ (ride.rep p.gen.some)
  intro z hz
  exact p.shows (v.bench c) (t.bench c) hz ⟨hz, rfl⟩

namespace Emission.Years

attribute [local instance] SummerLaw.canvas SummerLaw.cast

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {U : UFrame I}
    {x : Years K S} {a b : x.Layouts} {p : x.Buttons} {n : ℕ → ℕ}
    {F : Face} {m : S.Records} {ν : ∀ i, (x i).bench.S.Move}
    [Serre.Available.{0}] [SummerLaw]

lemma Shrinks.dslide_actor [ShrinkLaw] (h : x.Shrinks U a b p n F m ν) (c : Seal.Mode) :
    (h.large.choose_spec.sweet.actor c).action.DSlide (h.small.choose_spec.sweet.actor c).action
      (x.shrink U a b c F m ν) := by
  have s := h.large.choose_spec.sweet
  have t := h.small.choose_spec.sweet
  obtain ⟨_,v⟩ := s.production
  obtain ⟨_,w⟩ := t.production
  refine act_points v.valid w.valid (h.valid c).points (s.whistles c) (t.revel c) ?_
  exact Hedge.Twirls.rides (H := ((x.resize a).tome U F m).hedge) h.twirls
    s.isOpen.clear t.isOpen.clear (t.rides c)

lemma Enlarges.dslide_actor [EnlargeLaw] (h : x.Enlarges U a b p n F m) (c : Seal.Mode) :
    (h.src.choose_spec.sweet.actor c).action.DSlide (h.tgt.choose_spec.sweet.actor c).action
      (x.enlarge U a b c F m) := by
  have s := h.src.choose_spec.sweet
  have t := h.tgt.choose_spec.sweet
  obtain ⟨_,v⟩ := s.production
  obtain ⟨_,w⟩ := t.production
  refine act_points v.valid w.valid (h.points c) (s.whistles c) (t.revel c) ?_
  exact Hedge.Includes.rides (H := ((x.resize b).tome U F m).hedge) (h.toGrowth.includes F m)
    s.isOpen.clear t.isOpen.clear (t.rides c)

end Emission.Years

end OAI.NumberTheory.Langlands.LatticeModifications
