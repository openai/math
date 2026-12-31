module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Test
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.Sb.BoxPlusRank
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
A passive factor in a spectator machine.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d s : Machine D.P} {E F G : N}

/-- A spool displays a passive factor. -/
structure Spool (D : Arc M N) (s : Machine D.P) (F : N) where
  W : N
  e : IsoA (F ⊗ₒ W) s.amb
  v : Sb W
  eq : e.hom.push ((⊤ : Sb F).tensor v) = D.S.rel s

namespace Spool

open CategoryTheory.Langlands

variable (P : Spool D s F)

def cinch (n : Machine D.P) (E : N) :
    IsoA ((n.amb ⊗ₒ E ⊗ₒ F) ⊗ₒ P.W) ((n.pair s).amb ⊗ₒ E) :=
  (((tAssoc ..).symm.tensor (.refl _)).trans
    ((tAssoc ..).trans ((IsoA.refl _).tensor P.e))).trans (leanRight (n.onPair s))

def hang (n : Machine D.P) (U : Sb (n.amb ⊗ₒ E ⊗ₒ F)) :=
  (P.cinch n E).hom.push (U.tensor P.v)

lemma rk_hang (n : Machine D.P) (U : Sb (n.amb ⊗ₒ E ⊗ₒ F)) :
    rk (P.hang n U) * len N F = rk U * D.S.total s := by
  rw [hang, rk_iso, Sb.rk_tensor,
    Scene.total, ← P.eq, rk_iso, Sb.rk_tensor, Sb.rk_top]
  ring

lemma box_inf {X Y : N} (a b : Sb X) (c d : Sb Y) :
    (a ⊓ b).tensor (c ⊓ d) = a.tensor c ⊓ b.tensor d := by
  rw [Sb.tensor_eq_inf, Sb.tensor_eq_inf a, Sb.tensor_eq_inf b,
    (tRight_exact Y).sub_inf, (tLeft_exact X).sub_inf]
  exact inf_inf_inf_comm ..

lemma hang_inf (n : Machine D.P) (U V : Sb (n.amb ⊗ₒ E ⊗ₒ F)) :
    P.hang n (U ⊓ V) = P.hang n U ⊓ P.hang n V := by
  simp only [hang]
  rw [← (P.cinch n E).hom_monic.push_inf, ← box_inf, inf_idem]

lemma hang_wing (n : Machine D.P) (U : Sb (n.amb ⊗ₒ E)) :
    P.hang n (wing U ⊤) = tote (n.onPair s) (D.S.rel s) U := by
  unfold hang cinch wing tote
  simp only [IsoA.trans_hom, IsoA.tensor_hom, IsoA.symm_hom, IsoA.refl_hom,
    Mor.seq_push, Sb.push_tensor, Mor.aid_push]
  rw [← Mor.seq_push (tAssoc n.amb E F).hom, IsoA.hom_inv, Mor.aid_push]
  rw [Sb.assoc_push_tensor, Sb.push_tensor, P.eq, Mor.aid_push]

def stripe (E F G : N) : IsoA ((E ⊗ₒ F) ⊗ₒ G) ((E ⊗ₒ G) ⊗ₒ F) :=
  ((tAssoc ..).trans ((IsoA.refl _).tensor (tBraid ..))).trans (tAssoc ..).symm

def loop (n : Machine D.P) (E G : N) :=
  ((((IsoA.refl n.amb).tensor (stripe E F G)).tensor (.refl _))).trans (P.cinch n _)

def thread (n : Machine D.P) (U : Sb (n.amb ⊗ₒ (E ⊗ₒ F) ⊗ₒ G)) :=
  (P.loop n E G).hom.push (U.tensor P.v)

lemma thread_low (n : Machine D.P) {H : N} (f : Mor G H)
    (U : Sb (n.amb ⊗ₒ (E ⊗ₒ F) ⊗ₒ G)) (V : Sb (n.amb ⊗ₒ (E ⊗ₒ F) ⊗ₒ H)) :
    P.thread n (low (_ ◁ₐ (_ ◁ₐ f)) U V) =
      low (_ ◁ₐ (E ◁ₐ f)) (P.thread n U) (P.thread n V) := by
  unfold thread
  rw [low_tensor]
  refine push_low _ _ (P.loop n E H).hom_monic _ ?_ ..
  unfold loop stripe cinch leanRight
  strings

lemma stripe_cut {X : N} (U : Sb X) (V : Sb F) (W : Sb G) :
    (stripe X F G).hom.push ((U.tensor V).tensor W) = (U.tensor W).tensor V := by
  unfold stripe
  simp only [IsoA.trans_hom, IsoA.symm_hom, IsoA.refl_hom, IsoA.tensor_hom,
    Mor.seq_push, Sb.assoc_push_tensor, Sb.push_tensor, Sb.braid_push_tensor, Mor.aid_push]
  rw [← Sb.assoc_push_tensor, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]

lemma thread_wing (n : Machine D.P) (U : Sb (n.amb ⊗ₒ E ⊗ₒ F)) (V : Sb G) :
    P.thread n (wing U V) = wing (P.hang n U) V := by
  unfold thread wing hang
  rw [Rule.tensor_push_r, Rule.tensor_push_r, ← stripe_cut U V P.v]
  simp only [← Mor.seq_push]
  apply congrArg (fun f => Mor.push f _)
  unfold loop stripe cinch leanRight
  strings

lemma thread_sail (n : Machine D.P) (U : Sb (n.amb ⊗ₒ G)) (E : N) :
    P.thread n (sail U (E ⊗ₒ F)) =
      tote (n.onPair s) (D.S.rel s) (sail U E) := by
  rw [← P.hang_wing]
  have e : ((⊤ : Sb E).tensor (⊤ : Sb F)) = ⊤ := by simp
  unfold thread hang sail flipWing wing
  rw [← e, ← Sb.assoc_push_tensor U]
  simp only [Rule.tensor_push_r, ← Mor.seq_push]
  apply congrArg (fun f => Mor.push f _)
  unfold loop stripe
  strings

lemma thread_run (n : Machine D.P) (x : Plug D.P n.A)
    (J : Folio (Sb (n.amb ⊗ₒ E ⊗ₒ F))) :
    P.thread n (D.L.run D.S n x J) =
      D.L.run D.S _ (x.plug (fstA ..)) (J.label (P.hang n)) := by
  induction J with
  | nil =>
    exact (P.thread_sail n _ E).trans (((D.ship_formula n (.leaf x) E).structural
      D.scene D.badge).pair (.refl n) s).symm
  | cons j J ih =>
    let c := D.L.window x.stamp j.1.1 j.1.2
    refine (P.thread_low n c.map (D.L.run D.S n x J) (wing j.2 ⊤)).trans ?_
    rw [ih, thread_wing]
    rfl

lemma rk_thread (n : Machine D.P) (U : Sb (n.amb ⊗ₒ (E ⊗ₒ F) ⊗ₒ G)) :
    rk (P.thread n U) * len N F = rk U * D.S.total s := by
  rw [thread, rk_iso, Sb.rk_tensor,
    Scene.total, ← P.eq, rk_iso, Sb.rk_tensor, Sb.rk_top]
  ring

end Spool
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
