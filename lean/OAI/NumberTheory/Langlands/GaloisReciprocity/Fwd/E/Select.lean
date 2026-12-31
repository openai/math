module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Company
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Charts
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.PriceAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Farm.Shift
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.VisitFacts
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Fits
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Plateau

/-! Plateau simultaneously for all chord requests; choose the company. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped _root_.Topology

variable {P : Seed} {I : Type} {U : UFrame I}

namespace TourAux

open Probability.Langlands
open Farm

section
variable [Noise.Thermal] [PriceAPI]
  {f : Farm P U} (hf : f.Healthy) {y : f.State} (hy : f.Tuned y)
  {k : f.Sky} (hc : Clear y k)

abbrev Request (P : Seed) :=
  Σ w : {w : Window // w.p ∈ P.sig.good}, Σ n : ℕ,
    {σ : P.Idx w.val.p ↪ Fin n // ∀ l, wireLevel n (σ l) = 2} ×
    Cov.Point (Fin n) × Arc

include hf hy hc in
lemma select (hu : U.Strong ℝ) :
    ∃ j, f.s.Center j ∧
      ∀ (w : Window), w.p ∈ P.sig.good → ∀ (n : ℕ) (σ : P.Idx w.p ↪ Fin n),
        (∀ l, wireLevel n (σ l) = 2) → Steady y k j w σ := by
  let u : Request P → I → Weather :=
    fun ⟨w,_,σ,Q,a⟩ =>
      Frame.report (fun i => (y i).y) k (fun i => (y i).chord w.val.p σ.val Q) w.val a
  have size : Fits (Request P) :=
    Fits.window.sub.sigma fun _ => Fits.count.sigma fun _ =>
      Fits.count.sub.prod (Fits.point.prod Fits.band)
  have ok : ∀ x, f.s.Valid (u x) := by
    rintro ⟨w,_,σ,Q,a⟩
    exact hc.valid _ _ hf hy w.property σ.property a
  obtain ⟨j,hj,s⟩ := f.s.plateau u (hu.mono size.emb.some) ok
  refine ⟨j,hj,?_⟩
  intro w hp n σ level Q a
  let x : Request P := ⟨⟨w,hp⟩,n,⟨σ,level⟩,Q,a⟩
  exact ⟨ok x,s x⟩

end

lemma two {n} (hn : P.d < n) : 2 ≤ n := by
  have h : 0 < P.d := Fintype.card_pos
  omega

lemma reserve_wire {r n} (h : r < n) :
    ∃ σ : Fin r ↪ Fin n, ∀ l, wireLevel n (σ l) = 2 := by
  refine ⟨Fin.succEmb _ |>.trans (Fin.castLEEmb h), ?_⟩
  intro l
  change (if l.val + 1 = 0 then 0 else 2 : ℕ) = _
  simp

end TourAux

open TourAux Farm

public theorem tour [ChartsAPI] [Noise.Thermal] [PriceAPI] : Tour where
  get := by
    intro P I U f hu h y hy k hc
    have hf := h.toFit
    obtain ⟨j,hj,s⟩ := select h hy hc hu
    choose dry fd wd using fun n (hn : P.d < n) B =>
      ChartsAPI.dry hf hy (physical_medium hj B) (two hn)
    choose rain ch using fun n (hn : P.d < n) (w : Window) (hp : w.p ∈ P.sig.good) B l =>
      ChartsAPI.journey hf (hc.wet_good hf hp j B) hp (hc.tracks hf hp hj B l)
        (two hn) ((P.valid.rank hp).trans_lt hn)
    let c : Company y k j := ⟨dry _,rain _⟩
    refine ⟨j,hj,c,?_⟩
    refine ⟨fun B => hf.dry .., fun w hp B => hc.wet_good hf hp j B, fd _, wd _, ?_, ?_⟩
    · intro n hn w hp B l r
      exact (ch n hn w hp B l).focus r
    · intro n hn w hp A B l hA pitch age
      obtain ⟨σ,hσ⟩ := reserve_wire ((P.valid.rank hp).trans_lt hn)
      exact ChartsAPI.common hp (ch n hn w hp A 0) (ch n hn w hp B l)
        (f.offset w.p j) (fun _ => reach_offset hj ..) σ
        ((s w hp n σ hσ).rate hj hf hc hp hA pitch age)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
