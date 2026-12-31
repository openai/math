module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Row
import OAI.NumberTheory.Langlands.LatticeModifications.Sail
import OAI.NumberTheory.Langlands.LatticeModifications.Denominator
import OAI.NumberTheory.Langlands.LatticeModifications.LensLimits
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Row from Tints
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

open Filter
open scoped Topology

-- The ae variant of Denominator; same proof.
namespace Echo
open bip

variable [Serre.Available.{0}] {I : Type} {U : UFrame I} {B : I → Bench} {H : I → Heart}
variable {e : ∀ i, (B i).Eye (H i)}

private theorem denominator_ae (X Y : Spoke U e)
    (h : ∀ᶠ i in U.f, (e i).Rich) (f : Mor X.eval Y.eval) :
    ∃ p g, (map X X p).IsIso ∧ map X X p ≫ₐ f = map X Y g := by
  let P := Heart.plan U H
  obtain ⟨S, hS⟩ := P.sub_surjective _ f.graph
  choose! p g hpg hp using fun i (hi : (e i).Rich) =>
    hi.plane (X := X.at_ i) (Y := Y.at_ i) (S i)
  refine ⟨p, g, ?_, ?_⟩
  · have he : (map X X p).Epic := by
      rw [Mor.epic_iff_range, map, ← P.sub_range, P.sub_congr_ae _ (h.mono hp),
        P.sub_push (bip X.eval Y.eval) X.eval (fun _ ↦ fst) S, hS, P.map_fst, ← range_graph,
         ← Mor.range_seq]
      simp
    exact Mor.isIso_iff.mpr ⟨(len_faithful _).monic_iff.mpr ((len_faithful _).epic_iff.mp he), he⟩
  · have hle : (lift (map X X p) (map X Y g)).range ≤ f.graph := by
      rw [map, map, ← P.map_lift, ← P.sub_range, ← hS]
      exact P.sub_mono_ae _ (h.mono hpg)
    exact Mor.ext fun x ↦ by simpa [lift_apply] using hle ⟨x, rfl⟩

end Echo

namespace Lens

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
variable {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
variable {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)}
variable {X Y : B.N} {X' Y' : ∀ i, (B' i).N}

/-- Unconstrained sails always exist for a lens into ae rich eyes. -/
theorem exists_sail_ae (L : Lens e U e') (h : ∀ᶠ i in U.f, (e' i).Rich)
    (x : L.Cross X X') (y : L.Cross Y Y') (f : B.Arr X Y) :
    ∃ p g, L.Sail x y f p g :=
  let a := L.clasp x
  let b := L.clasp y
  let ⟨p, g, h₁, h₂⟩ := Echo.denominator_ae (U := U) ⟨X', a.ok⟩ ⟨Y', b.ok⟩ h (a.lift b (e.map f))
  ⟨p, g, ⟨h₁, h₂⟩⟩

end Lens

namespace PIT.Row

variable [Serre.Available.{0}] {B : Bench} {p : Lamp B}
  {I : Type} {U : UFrame I} {B' : I → Bench} {q : ∀ i, Lamp (B' i)}
  {L : Lens p.eye U (fun i => (q i).eye)} {X Y : B.N} {X' Y' : ∀ i, (B' i).N}
  (hq : ∀ᶠ i in U.f, (q i).Good)
  (x : L.Cross X X') (y : L.Cross Y Y')
include hq

local notation "P" => Heart.plan U (fun i => Lamp.H (q i))

private lemma len_wr (s : ∀ i, (q i).Cut (X' i)) :
    (len _).sb ((P).sub (L.clasp (L.tensor x y)).obj (fun i => (q i).wr (s i) (Y' i)))
    = (len _).sb ((P).sub (L.clasp x).obj s) * B.rank Y := by
  apply tendsto_nhds_unique ((U.ranked_transfers _).sb ..)
  apply (((U.ranked_transfers _).sb (L.clasp x).obj s).mul (L.tendsto_rank y)).congr'
  exact hq.mono fun i hi => (hi.bright.len_wr (s i) (Y' i)).symm

private lemma congr_wr (s t : ∀ i, (q i).Cut (X' i))
    (h : (P).sub (L.clasp x).obj s = (P).sub (L.clasp x).obj t) :
    (P).sub (L.clasp (L.tensor x y)).obj (fun i => (q i).wr (s i) (Y' i))
    = (P).sub (L.clasp (L.tensor x y)).obj (fun i => (q i).wr (t i) (Y' i)) := by
  apply Eq.trans (b := (P).sub (L.clasp (L.tensor x y)).obj
      (fun i => (q i).wr (s i ⊔ t i) (Y' i)))
  · apply (len_faithful _).sb_eq
    · exact (P).sub_mono_ae _ (hq.mono fun i hi => hi.bright.wr_mono le_sup_left _)
    · rw [len_wr hq,len_wr hq,(P).sub_sup,h,sup_idem]
  · symm
    apply (len_faithful _).sb_eq
    · exact (P).sub_mono_ae _ (hq.mono fun i hi => hi.bright.wr_mono le_sup_right _)
    · rw [len_wr hq,len_wr hq,(P).sub_sup,h,sup_idem]

variable {x}

omit hq in
lemma of_tints (hp : p.Good) (hq : ∀ᶠ i in U.f, (q i).Good)
    {s : p.Cut X} {t : ∀ i, (q i).Cut (X' i)} (h : (L.clasp x).Tints s t) :
    Row p U q L x s t where
  tints := h
  wr {Y Y'} y := by
    obtain ⟨f,rfl⟩ : ∃ f : B.Arr X X, s = (p.eye.map f).range := by
      obtain ⟨a,ha⟩ := hp.rich.columns s s.incl
      obtain ⟨f,hf⟩ := hp.rich.onto (a ≫ₐ s.incl)
      exact ⟨f,by rw [hf,ha,s.range_incl]⟩
    obtain ⟨d,f',k⟩ := L.exists_sail_ae (hq.mono fun _ hi => hi.rich) x x f
    rw [hp.bright.wr_range_map]
    refine Eq.trans ?_ (congr_wr hq x y _ t ((k.clasp.tints L.scales.exact).symm.trans h))
    exact ((k.wr y).clasp.tints L.scales.exact).congr
      (hq.mono fun i hi => (hi.bright.wr_range_map _ _).symm)

end PIT.Row
end OAI.NumberTheory.Langlands.LatticeModifications
