module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scansion.Sound
public import OAI.NumberTheory.Langlands.LatticeModifications.Inject

import OAI.NumberTheory.Langlands.LatticeModifications.Transport
import OAI.NumberTheory.Langlands.LatticeModifications.Internal

/-!
# Common setup lemmas
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scansion

open MeasureTheory

open CategoryTheory AG Space
open Classical
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E]

namespace Window

variable (F : Window p k n E)
open latSpace

lemma still_of_sameJet (a : ℕ) (g : F.Group)
    (h : SameJet ((F.word.length + F.word.length + a + a : ℕ) : ℕ∞)
      (std p n E (unitAlg k)) (J.point _ g) 1) :
    F.still a g := by
  unfold still chart move
  rw [← decor_comp]
  apply congrArg
  apply Space.hom_ext
  intro A x
  let c := x.val.val
  have bound : Within a c.src (std p n E A) := by
    have h0 : Within a c.tgt (std p n E A) := x.2
    rw [(marked.isMarked x.val).equation, ← F_std ..]
    exact h0.map (shrinkHom_F ..)
  have hA := h.map (unitMap A)
  rw [map_std, J.point_map] at hA

  rw [Gr.base_one] at hA
  let l : ℕ∞ := (F.word.length : ℕ∞) + F.word.length
  have e := hA.nearby (m:=l) bound.symm (by simp [l])
  rw [SameJet] at e
  apply Subtype.ext
  change (chain.ghostAc ..).act (J.point A g) c = c
  have t (j : ghostGauge p k n E A) :=
    isoJet.transport_ofGauge (l:=l) (c:=c) c.src j (isoJet.canTransport (by simp) le_rfl)
  calc
    _ = (chain.ghostAc ..).act 1 c := by
      rw [← t, ← t]
      simp only [e]
    _ = _ := Gr.Ac.one_act ..

variable [ChowBM k] [MarkProper p k n E]

lemma Quiet.ready [BMLaws (Space k)] (h : F.Quiet)
    (hp : ∀ T ∈ F.aux, BProper T.toPt) : F.Ready := by
  refine ⟨h, fun a => ?_⟩
  unfold part
  cases e : F.aux with
  | none => exact bounded.proper
  | some T =>
    exact (bounded.proper.base (prod.isPullback _ T)).comp (hp T e)

variable {σ : Equiv.Perm E} {word : List (Step n E)}
variable {W : Type*} [AddCommGroup W] [Module ℂ W]

lemma covariant_basic [BMLaws (Space k)] [ProperCancel (Space k)]
    (ρ : J p k n σ →* Module.End ℂ W) :
    (⟨σ, word, none⟩ : Window p k n E).Covariant (fun g => ρ g) (fun _ =>
      (MarkCH.of ρ bounded.proper (bounded.ι ..)).toAddMonoidHom) := by
  intro a b g h x w
  change MarkCH.of ρ _ (bounded.ι ..) (push (bounded.translate word h) x) _ = _
  erw [MarkCH.push ρ (bounded.proper_in bounded.proper) _ bounded.proper, bounded.translate_ι]
  exact MarkCH.translate ..

lemma covariant_post [Biv (Space k)] [CycleAPI k] [Good (pt k)] [ChowPointAPI k]
    (hr : F.Ready) (ρ : F.Group →* Module.End ℂ W)
    (pr : ∀ a, Op (F.part a).toPt →ₗ[ℚ] Op (bounded p k F.σ F.word a).toPt)
    (hp : ∀ {a b} (g : F.Group) (h : g.Allows a b) (x : Op (F.part a).toPt),
      pr b (x.post (F.tr h) rfl) = (pr a x).post (bounded.translate _ h) rfl) :
    F.Covariant (fun g => ρ g) (fun a =>
      (MarkCH.inject ρ ∘ₗ pr a ∘ₗ ofCH _).toAddMonoidHom) := by
  intro a b g h x w
  have : Good (F.part a) := (hr.proper _).rep.source
  have : Good (F.part b) := (hr.proper _).rep.source
  have e : ofCH _ (push (F.tr h) x) = (ofCH _ x).post (F.tr h) rfl :=
    (pt_duality k).ext (by
      erw [ofCH_eval, Op.post_eval _ (hr.proper_tr h) (hr.proper b).rep, ofCH_eval])
  change MarkCH.inject ρ (pr b (ofCH _ _)) _ = _
  rw [e,hp]
  exact MarkCH.inject_translate ..

end OAI.NumberTheory.Langlands.LatticeModifications.Scansion.Window
