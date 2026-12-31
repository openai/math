module

public import OAI.NumberTheory.Langlands.Recording.RevealAPI
import OAI.NumberTheory.Langlands.Recording.RevealCompare
import OAI.NumberTheory.Langlands.Recording.Reveal.RevealDisplacement
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.IsoA.MapNorm

/-!
# Spectator comparison

By `RevealCompare`, restricting before or after costs at most the loss.
Once restricted, everything factors by the spectator iso, so we're
exactly on the smaller desk (tensored). This identity is verified on
lifted cuts.
-/

namespace OAI.NumberTheory.Langlands.Recording

open CategoryTheory.Langlands

open scoped Ac
open Equiv Reveal

variable {C D : Ac.{0}} [Abel C] [Abel D]
    {S H : Type} [Finite S] [Finite H] {X : S → C}

lemma map_read (f : AF C D) (hf : f.Exact) (k : Reveal S H) (U : Sb (bipro X)) (j : H) :
    f.biproCut (k.readCut U j) = k.readCut (f.biproCut U) j := by
  have h := k.via_readCut f (fun _ => .refl _) hf U j
  rw [fiberVia, AF.biproVia_refl, AF.biproVia_refl] at h
  exact h

lemma map_path (f : AF C D) (hf : f.Exact) (U : Sb (bipro X)) (w : List (Reveal S H)) :
    f.biproCut (pathCut U w) = pathCut (f.biproCut U) w := by
  have h := via_pathCut f (fun _ => .refl _) hf U w
  rw [AF.biproVia_refl] at h
  exact h

variable [Tensor C] [TensorExact C]
    {I J K : Type} [Finite I] [Finite J] [Finite K]

open Spectator

lemma path_split (e : J ⊕ K ≃ I) (Y : I → C)
    {U : Sb (box X Y)} {V : Sb (box X (fun i => Y (e (.inl i))))}
    (h : (split e X Y).hom.push U = (tRight (rest e Y)).sub V)
    (w : List (Reveal S H)) :
    (split e X Y).hom.push (pathCut U w) = (tRight (rest e Y)).sub (pathCut V w) := by
  let g := tRight (rest e Y)
  have eq : (split e X Y).symm = g.biproVia (fun s =>
      (((IsoA.refl (X s)).tensor (tAllSplit Y e)).trans (tAssoc ..).symm).symm) := by
    exact IsoA.ext rfl
  have hu : g.subVia (split e X Y).symm V = U := by
    rw [AF.subVia, ← h, ← Mor.seq_push]
    simp
  have hw : g.subVia (split e X Y).symm (pathCut V w) = pathCut U w := by
    rw [← hu, eq, via_pathCut _ _ (tRight_exact _)]
  rw [← hw, AF.subVia, ← Mor.seq_push]
  simp [g]

namespace Desk
variable [Tensor D] [Measured D] [TensorMeasured D] [LengthComplete D]
    [LinearOrder I] [LinearOrder J] [LinearOrder K] {L : Type} [Finite L] [LinearOrder L]
    (R : Desk C I L) (f : TFun C D) (hr : R.Ready) (hf : f.Exact)
    (p : S → Perm I) (F : Score (Sb (bipro fun s => f (X s)))) (l : I → L)

include hr hf

lemma in_range {a b : ℝ} (h : F.InRange a b) :
    (R.run f p F l).InRange a b := by
  constructor
  · intro t
    rw [Score.ge_constant]
    split
    · rename_i ht
      have ht' := h.1 t
      rw [Score.ge_constant, ite_eq_left ht, top_le_iff] at ht'
      rw [← R.run_lift f p F hf hr t ⊤ (by simp [AF.biproCut, ht']), R.cut_top p hr]
      simp [AF.biproCut]
    · exact bot_le
  · intro t
    rw [Score.ge_constant]
    split
    · exact le_top
    · rename_i ht
      have ht' := h.2 t
      rw [Score.ge_constant, ite_eq_right ht, le_bot_iff] at ht'
      rw [← R.run_lift f p F hf hr t ⊥ (by simp [AF.biproCut, ht']), R.cut_bot p hr]
      simp [AF.biproCut]

lemma path_lift (w : List (Reveal S H)) (t : ℝ)
    (U : Sb (bipro X)) (hu : f.biproCut U = F.ge t) :
    ((f.biproIso (R.pieces X l)).symm.score (path (R.run f p F l) w)).ge t =
      f.sub (pathCut (R.cut p l U) w) := by
  rw [IsoA.ge_score, ge_pathCut, ← R.run_lift f p F hf hr t U hu, ← map_path _ hf]
  change (f.biproIso _).inv.push ((f.biproIso _).hom.push _) = _
  rw [← Mor.seq_push]
  simp

variable [Available]

lemma run_split (lift : ∀ t, ∃ U, f.biproCut U = F.ge t)
    (w : List (Reveal S H))
    (e g : J ⊕ K ≃ I) (q : S → Perm J)
    (hc : ∀ s, Factors e g (p s) (q s))
    (hl : StrictMono fun i => e (.inl i)) (hk : StrictMono fun i => e (.inr i)) :
    let Q := R.restrict (fun i => e (.inl i))
    let m := fun i => l (e (.inl i))
    let Y := rest e (R.cell l)
    (f.iso (deskSplit e X R l)).score
        ((f.biproIso (R.pieces X l)).symm.score (path (R.run f p F l) w)) =
      (f.mul _ Y).score ((tRight_scales (f Y)).score
        ((f.biproIso (Q.pieces X m)).symm.score (path (Q.run f q F m) w))) := by
  intro Q m Y
  have hQ : Q.Ready := fun _ => hr _
  apply Score.ext
  funext t
  obtain ⟨U,hu⟩ := lift t
  rw [IsoA.ge_score, R.path_lift f hr hf p F l w t U hu, IsoA.ge_score, AF.Scales.ge_score,
    Q.path_lift f hQ hf q F m w t U hu, f.sub_cyl hf]
  change (f.map (deskSplit e X R l).hom).push _ = _
  rw [← hf.sub_push]
  exact congrArg _ (path_split e (R.cell l)
    ((Available.law X hc).cut hl hk R hr l U) w)

lemma plays : Plays R f p F l where
  inRange := R.in_range f hr hf p F l
  loss hk := R.loss_run _ f hf hr hk l
  spectator w k j e g q d _ lift hk hd hc hl hright := by
    have lift' (t) : ∃ U, f.biproCut U = (k.read F j).ge t := by
      obtain ⟨U,hu⟩ := lift t
      exact ⟨_, by rw [ge_readCut, ← hu, ← map_read _ hf]⟩
    dsimp only
    rw [← R.run_split f hr hf (X := k.restrict X j) (fun s => p s) (k.read F j) l
      lift' _ e g q hc hl hright, IsoA.nd2_score, IsoA.nd2_score]
    exact R.compare f hr hf p F l w k j hd hk

end Desk

public theorem hasReveals [Spectator.Available] : HasReveals where
  displacement := displacement
  plays R f hr hf _ p F l := R.plays f hr hf p F l

end OAI.NumberTheory.Langlands.Recording
