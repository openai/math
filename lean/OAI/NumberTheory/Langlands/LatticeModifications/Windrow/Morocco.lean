module
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Paper
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Lines
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.LatticeModifications.SceneWitness

/-! # Native raw criterion -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Windrow
open DG _root_.CategoryTheory PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {A : Ac.{0}} [Tensor A]
    {I D ι : Type} [AddCommGroup D] {M : Machine I}
    {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode}
    [Serre.Available.{0}]
    {q : F.Prompt L m A}


abbrev gander (q : F.Prompt L m A) : Link q F.studio.test := q.gauge.look

namespace Paper
variable {s : ActionA (F.V L m) A} {k : q.Cue s}
    (p : Paper k)

def native : Roller (gander q) where
  live := F.roll.live
  wire := q.wire
  rim x n h := (p.row x n h).iso
  step x t n h _ := q.step x t n h

lemma shared (n) : p.native.Shared n := by
  refine ⟨n,⟨⟨fun _ h => h, fun _ _ => .refl _, ?_, .refl _, ?_⟩⟩⟩
  · intro x t h _
    have e : aid _ ⊗ₐ aid _ = aid _ := (tLeft (q.wire x n h)).map_aid (q.c.via t)
    erw [e,Mor.aid_seq,Mor.seq_aid]; rfl
  · intro x h
    erw [Mor.aid_seq,AF.map_aid,Mor.seq_aid]
    rfl

private lemma ray (x) {n n' : F.Token} (u : n ⟶ n') (l l') :
    p.native.ray x u l l' = q.sound x u l l' := by
  apply (p.native.rim x n l).hom_isIso.cancel_left.mp
  erw [Roller.ray,← Mor.seq_assoc,IsoA.hom_inv,Mor.aid_seq]
  exact p.plays.toValid.beam x u l l'

-- As in ClientScript.lace_ready
private lemma held (b : F.bill.Setup) {n n' : F.Token} (u : n ⟶ n') :
    ∀ᶠ i in F.U.f, Rollout.Held M i (F.hedge.region i)ᶜ
      ((F.edict.program.rep u).val i (q.l.mask i)) := by
  have h := Loom.uses (L := F.edict.loom) (F.edict.program.go_rep u)
  have r : (F.edict.program.rep u).Uses F.hedge.st.U (fun i => (F.hedge.region i)ᶜ) := by
    have eq : F.hedge.st = F.edict.st := b.station
    rw [eq]
    exact h.mono (b.regions.mono fun _ d => d.le_compl_left)
  exact Filter.Eventually.mono r fun i g => g (q.l.mask i)

lemma raw [Rollout.Tools] (b : F.bill.Setup) : p.native.Raw where
  high := p.high
  ok _ _ h := Metal.ok.iso (q.gauge.ink.lift _).2 (q.ready.step _ _ h)
  plus _ _ _ h := h
  spare x _ _ u _ _ := by
    erw [ray]
    apply p.plays.good.clear.holds
    exact (held (q := q) b u).mono fun i h =>
      (Rollout.Tools.facts M i (F.stamp.batch i)).ray_support (x.1.1.atom i) _ h
  through x t _ _ u _ _ _ _ := by
    erw [ray,ray]
    apply p.plays.good.clear.toGenuine.swap
    exact (p.plays.op.bank.and (held (q := q) b u)).mono fun i c =>
      Rollout.swap_ray M i (F.stamp.batch i) (t.1 i) (x.1.1.atom i) _ c.1 c.2

end Paper
end OAI.NumberTheory.Langlands.LatticeModifications.Windrow
