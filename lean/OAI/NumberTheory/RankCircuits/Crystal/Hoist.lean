module
-- OAI.NumberTheory.EllipticRank changes: Clutter recoding witnesses; CoupleEnd moved to Flyer.
public import OAI.NumberTheory.RankCircuits.Crystal.Cymbal

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
open NSA

open Igneous Leaf

namespace Wire
open Equiv (Perm)
open Rack (observe)
variable {E : EC.Env} {r : Rack} {u : EC.Job E} {a b : StdDuet r}
variable (h : a.Next b) (U : Duo u →+ Duo u) (w : Perm (Note u a))

def residue (s : r.Registry u) : Perm (r.Packet u) :=
  code h U w (block b s) * (swingPacket h u * warp a w)⁻¹

lemma residue_also (good : Unravels h U w) (s x) :
    Also (residue h U w s x) x := by
  obtain ⟨x,rfl⟩ := (swingPacket h u * warp a w).surjective x
  rw [residue,← Equiv.Perm.mul_apply,inv_mul_cancel_right]
  exact code_also good _ _

lemma residue_obs (x : r.Cell u) :
    observe ((vault h U w * (swing h u * flex w)⁻¹) x) =
      Rack.hearPod (residue h U w x.1) (observe x) := by
  obtain ⟨x,rfl⟩ := (swing h u * flex w).surjective x
  rw [← Equiv.Perm.mul_apply,inv_mul_cancel_right,vault_obs,Equiv.Perm.mul_apply,
    swing_obs,flex_obs,← Equiv.Perm.mul_apply (Rack.hearPod (swingPacket h u)),
    ← map_mul,← Equiv.Perm.mul_apply (Rack.hearPod (residue ..)),
    ← map_mul,residue,inv_mul_cancel_right]
  rfl

end Wire

variable {E : EC.Env} {a b : Duet} (h : Adjacent a b)

@[internal] def Ucap (U : CoupleEnd E) (x : Couple E) : Couple E := ★(U x)
@[internal] def onCord (U : CoupleEnd E) (v : Cord E) : Cord E := ★(Wire.onCord U v)

@[internal] def Hoists (U : CoupleEnd E) := ★(∃ w, Wire.Unravels h U w)

@[internal] def flexion (U : CoupleEnd E) : HPerm (Note E a) :=
  ★(@Classical.epsilon _ ⟨1⟩ (Wire.Unravels h U))

@[internal] def vaultCell (U : CoupleEnd E) : HPerm (Cell E) :=
  ★[w := flexion h U](Wire.vault h U w)

/-- Hardware Deck step. -/
@[internal] def vault (U : CoupleEnd E) : HPerm (Actor E) := steer (vaultCell h U)

@[internal] def hush (ρ : Registry E) : HPerm (Cell E) := ★(Wire.hush ρ)

lemma vault_send (U : CoupleEnd E) (v : Cord E) :
    vaultCell h U * (cellShift (thread a (onCord U v)) * hush (thread b v)) =
      cellShift (thread b v) * vaultCell h U := by
  standardize
  exact Wire.vault_send ..

lemma vault_move (U : CoupleEnd E) (m : Move) :
    Commute (vault h U) (moveActor E m) := by
  refine steer_move _ _ fun _ => ?_
  change _ * _ = _ * _
  standardize; exact Wire.painted_vault ..

lemma vault_parallel (U : CoupleEnd E) {k} (ea : Away a k) (eb : Away b k) :
    Parallel k (vault h U) := by
  refine steer_parallel E fun _ g => ?_
  have ha := g.flat ea
  have hb := g.flat eb
  standardize with ha hb
  exact Wire.vault_flat _ _ _ _ ha hb

lemma vault_shades {U : CoupleEnd E} (hu : Hoists h U) (f : CoupleAut E) :
    Shades a (vaultCell h U * spin a f) := by
  standardize with hu
  exact Wire.shades_vaulter (Classical.epsilon_spec hu) _

/-- Flex visible source row for the chosen split. -/
@[internal] def flex (U : CoupleEnd E) : HPerm (Actor E) :=
  steer ★[w := flexion h U](Wire.flex w)

@[internal] def bower (U : CoupleEnd E) : HPerm (Packet E) :=
  ★[w := flexion h U](Wire.warp a w)

lemma flex_relays (U : CoupleEnd E) {P : HPerm (Packet E) → Prop}
    (hp : P (bower h U)) : Relays (flex h U) P := by
  intro t r
  refine ⟨_,by brief,hp,?_⟩
  intro i _ _
  standardize
  exact congrArg (fun c => c.2) (Wire.flex_obs _ i.2)

lemma flex_keeps (U : CoupleEnd E) : Keeps (flex h U) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · standardize; intro; rfl
  · apply flex_relays; standardize; intro; rfl
  · apply flex_relays; standardize; exact Wire.warp_same _ _

lemma flex_parallel (U : CoupleEnd E) {k} (ea : Away a k) :
    Parallel k (flex h U) := by
  refine steer_parallel E fun _ g => ?_
  have ha := g.flat ea
  standardize with ha
  exact (Wire.warp_passive _ _ _ ha).eq

@[internal] def clutter (U : CoupleEnd E) := vault h U * (swing E h * flex h U)⁻¹

lemma clutter_parallel (U : CoupleEnd E) {k} (ea : Away a k) (eb : Away b k) :
    Parallel k (clutter h U) := by
  simp only [parallel_iff,clutter]
  intro x hx
  exact ((parallel_iff ..).mp (vault_parallel h U ea eb) x hx).mul_left <|
    (((parallel_iff ..).mp (swing_parallel h ea eb) x hx).mul_left
      ((parallel_iff ..).mp (flex_parallel h U ea) x hx)).inv_left

@[internal] def Together (x y : Packet E) := ★(Wire.Also x y)

private lemma steered (f g k : HPerm (Cell E)) (i : Actor E) (p : HPerm (Packet E))
    (h : ★(Rack.observe ((f * (g*k)⁻¹) i.2) = Rack.hearPod p (Rack.observe i.2))) :
    seen ((steer f * (steer g * steer k)⁻¹) i) = hitEar p (seen i) := by
  standardize with h
  exact congrArg (fun c => c.2) h

variable {U : CoupleEnd E} (hu : Hoists h U)
include hu

private lemma clutter_relays : Relays (clutter h U) (fun p => ∀ x, Together (p x) x) := by
  intro t r
  refine ⟨★[w := flexion h U](Wire.residue h U w r), by brief, ?_, ?_⟩
  · standardize with hu
    exact Wire.residue_also h U _ (Classical.epsilon_spec hu) r
  intro i _ e
  subst r
  rw [clutter,vault,swing,flex]
  apply steered
  standardize
  exact Wire.residue_obs h U _ i.2

private lemma clutter_swaps {I : Obj.{0}} (X : Packet E ⟶ᵢ I)
    (g : ∀ x y, Together x y → X x = X y) : Swaps (clutter h U) X X :=
  (clutter_relays h hu).mono (fun _ a => sends_eq (fun x => g _ _ (a x)))

lemma clutter_pilot : Swaps (clutter h U) (pilot E) (pilot E) :=
  clutter_swaps h hu _ (by standardize; exact fun _ _ e => e.tag)

lemma clutter_jacket : Swaps (clutter h U) (jacket E) (jacket E) :=
  clutter_swaps h hu _ (by standardize; exact fun _ _ e => Wire.jacket_eq.mpr ⟨e.lid,e.lines⟩)

lemma clutter_reed : Swaps (clutter h U) (reed E h) (reed E h) :=
  clutter_swaps h hu _ (by standardize; exact fun _ _ e => Wire.reed_lines _ e.lines)

lemma clutter_keeps : Keeps (clutter h U) := by
  refine ⟨⟨?_,?_⟩, clutter_swaps h hu _ (by standardize; exact fun _ _ e => e.lines)⟩
  · standardize; intro; rfl
  suffices f : ∀ r s, Together r s → codon E r = codon E s from
    (clutter_relays h hu).mono (fun _ k x => f _ _ (k x))
  standardize
  intro r s e
  have q := congrArg (fun t => (t.1,t.2.1)) e.lid
  exact q

end OAI.NumberTheory.RankCircuits.Crystal.Deck
