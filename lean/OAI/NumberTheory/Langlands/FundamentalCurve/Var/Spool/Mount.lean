module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Spool
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pair
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
Moving a passive coefficient into an attached payout via uncurrying.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d s : Machine D.P} {E F G : N}

open Machine
namespace Spool
variable {Y : N} {c : Loom D.P d.A} (e : IsoA (cash c) (Y ⊗ₒ F))

def band (E : N) : IsoA ((E ⊗ₒ F) ⊗ₒ Y) (cash c ⊗ₒ E) :=
  (tAssoc ..).trans <| (tBraid ..).trans (((tBraid ..).trans e.symm).tensor (.refl _))

abbrev far (m : Machine D.P) (c : Loom D.P d.A) :=
  shiftL (sndA m.A d.A) c

def notch (m : Machine D.P) (c : Loom D.P d.A) :
    ((m.pair d).take (far m c)).Iso (m.pair (d.take c)) :=
  .pins ((Ctx.Iso.assoc ..).trans ((Ctx.Iso.refl _).pair (Ctx.Iso.relabelPair ..)))

variable {b : Loom D.P s.A} (j : d.Emb ⟨s.A,b⟩)
    (u : (b.pair (shiftL j.a c)).Iso s.pins)
local notation "t" => Machine.mk s.A b

def cutOver (n : Machine D.P) :
    ((n.pair t).take (far n (shiftL j.a c))).Iso (n.pair s) :=
  .pins ((Ctx.Iso.assoc ..).trans <| (Ctx.Iso.refl _).pair
    ((Ctx.Iso.relabelPair ..).trans (u.relabel (Plug.plug (sndA ..)))))

lemma hop (i : m.Emb n) :
    ((i.pair j).add (far m c)).trans (cutOver j u n).emb =
    (notch m c).emb.trans (i.pair ((j.add c).trans (Iso.pins u).emb)) := by
  apply Emb.ext
  · intro; rfl
  · rintro ((_ | _) | _) <;> rfl

def edge : IsoA (F ⊗ₒ (t).amb ⊗ₒ Y) s.amb :=
  (tBraid ..).trans <| (tAssoc ..).trans <| ((IsoA.refl _).tensor e.symm).trans <|
    ((t).onTake (shiftL j.a c)).trans (Iso.pins u).coh

lemma get_v (att : ∃ v, ((t).amb ◁ₐ e.hom).push (D.S.link t (shiftL j.a c)) = wing v ⊤) :
    ∃ v, (edge e j u).hom.push ((⊤ : Sb F).tensor v) = D.S.rel s ∧
      v ≤ (D.S.rel t).tensor ⊤ := by
  obtain ⟨v, h⟩ := att
  have l := ((t).amb ◁ₐ e.hom).push_mono (D.scene.le t (shiftL j.a c))
  rw [h, Sb.push_tensor, Mor.aid_push, wing] at l
  have large : v.tensor (⊤ : Sb F) ≤ ((D.S.rel t).tensor ⊤).tensor ⊤ := by
    rw [← (tAssoc ..).hom_monic.push_le_push, Sb.assoc_push_tensor]
    refine l.trans (Sb.tensor_mono le_rfl ?_)
    simp
  refine ⟨v ⊓ _, ?_, inf_le_right⟩
  unfold edge
  rw [IsoA.trans_hom, Mor.seq_push, Sb.braid_push_tensor,
    show (v ⊓ _).tensor (⊤ : Sb F) = v.tensor ⊤ from by
      simpa only [inf_idem] using (box_inf v _ (⊤ : Sb F) ⊤).trans (inf_eq_left.mpr large)]
  unfold wing at h
  erw [IsoA.trans_hom, Mor.seq_push, ← h,
    Scene.link, ← Mor.seq_push, ← Mor.seq_push, ← D.scene.iso (Iso.pins u)]
  apply congrArg (fun f => Mor.push f _)
  simp only [IsoA.trans_hom, IsoA.tensor_hom, IsoA.symm_hom, IsoA.refl_hom]
  erw [← Mor.seq_assoc (aid _ ⊗ₐ e.hom), ← tMap_seq, IsoA.hom_inv]
  simp

lemma clip (P : Spool D s F) (U : Sb (n.amb ⊗ₒ E ⊗ₒ F)) (h : D.Scope n U)
    (V : Sb P.W) (l : P.v ≤ V) :
    (P.cinch n E).hom.push (U.tensor V) ⊓ (D.S.rel (n.pair s)).tensor ⊤ =
      P.hang n U := by
  have r : P.hang n ((D.S.rel n).tensor (⊤ : Sb (E ⊗ₒ F))) =
      (D.S.rel (n.pair s)).tensor ⊤ := by
    simpa only [wing, Sb.assoc_push_tensor, show (⊤ : Sb E).tensor (⊤ : Sb F) = ⊤ by simp,
      tote.tensor_eq, D.scene.pair] using P.hang_wing n ((D.S.rel n).tensor (⊤ : Sb E))
  rw [← r, hang, ← (P.cinch n E).hom_monic.push_inf, ← box_inf,
    inf_eq_left.mpr h, inf_eq_right.mpr l]
  rfl

def prep (T : Rule m (E ⊗ₒ F)) : Rule (m.pair d) (cash c ⊗ₒ E) :=
  Rule.push (band e E).hom ((T.extend (.left ..)).amplify ⊤)

lemma mount (j' : (d.take c).Emb s)
    (att : ∀ (r : Machine D.P) (f : d.A.pos ↪ r.A.pos),
      ∃ v, (r.amb ◁ₐ e.hom).push (D.S.link r (shiftL f c)) = wing v ⊤) :
    ∃ P : Spool D s F,
      ∀ {m : Machine D.P} {E : N} {T : Rule m (E ⊗ₒ F)}, D.Formula T →
      ∃ U : Rule (m.pair (d.take c)) E, D.Formula U ∧
        ∀ {n} (i : m.Emb n), U _ (i.pair j') = P.hang n (T _ i) := by
  obtain ⟨b,j,u,rfl⟩ := j'.split c
  let r : Machine D.P := ⟨s.A, b⟩
  obtain ⟨v,h,l⟩ := get_v e j u (att ..)
  let P : Spool D s F := ⟨_, edge e j u, v, h⟩
  use P
  intro m E T ht
  have f : D.Formula (prep e T) := ((ht.extend _).amplify ⊤).push _
  have top : D.Formula (Rule.full D.S ((m.pair d).take (far m c)) E) :=
    .full D.scene _ _
  obtain ⟨U, hu, cu⟩ := Rule.Template.uncurry (m := m.pair d) (E := E) D.scene (far m c)
    (f.inf (top.curry D.scene)) (by exact inf_le_right)
  refine ⟨_, hu.extend (notch m c).emb, ?_⟩
  intro n i
  unfold Rule.extend
  erw [← hop, ← Rule.Natural.pack_eq hu.natural, cu, Pi.inf_apply, Pi.inf_apply,
    (Rule.pack ..).hom_monic.push_inf, Rule.Natural.pack_eq top.natural,
    ← P.clip (T _ i) (ht.le n i) _ l]
  refine congrArg (· ⊓ _) ?_
  unfold prep Rule.push Rule.amplify Rule.extend
  erw [Emb.left_pair, (ht.structural D.scene D.badge).pair]
  unfold wing tote
  rw [Rule.tensor_push_r, ← Sb.assoc_push_tensor (T n i)]
  simp only [← Mor.seq_push]
  apply congrArg (fun f => Mor.push f _)
  unfold Rule.pack hatch cutOver band cinch P
  dsimp only
  unfold edge leanRight onPair onTake
  erw [Iso.pins_coh, Iso.pins_coh, Ctx.Iso.coh_trans, Ctx.Iso.coh_assoc, Ctx.Iso.coh_pair,
    Ctx.Iso.coh_refl, Ctx.Iso.coh_trans, Ctx.Iso.coh_relabelPair, Ctx.Iso.coh_relabel]
  unfold tInterchange
  strings!

end Spool
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
