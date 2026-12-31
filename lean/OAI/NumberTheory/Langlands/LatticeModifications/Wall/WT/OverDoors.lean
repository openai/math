module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.OverInk
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.OverGeometry
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Through
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Session
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LugInk

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT
open AG Mint Lamp Ordnance Lab

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {σ : Type} [Finite σ]
  {E : A.Edition σ} {H : A.Heat}
  {a : ℕ} {q : Eon} {i : R.I} {j : ℕ}

variable [ReelBase R] [Subsingleton R.I] [OverAPI R]
    [ScanAPI R] [PlateauAPI R] [BlinkLaw R] [GlowAPI R]
variable (b : A.Body) (v : E.Valid) (hv : H.Valid) (s : E.Sends H)
   {h : q.Valid S a} {k : 1 ≤ q.l} (le : A.floor ≤ q.l) (mi : H.min ≤ q.l)

include b v hv s mi

omit [OverAPI R] in
lemma over_enters : Post.Door A (overPost E H h i k Unit) (overPost E H h i k Unit)
    (.refl ..) 0 (.refl _) := by
  have e := GlowAPI.down h h (le_refl _) i Unit
  rw [h.down_refl] at e
  have y := over_ok s mi (k := k) (h := h) (i := i) (α := Unit)
  have t := build_walkway _ _ LinearMap.id _
    (.refl _) (.refl _) b v y y (.refl _)
    (fun _ _ => GlowAPI.echo e)
    (fun x y f hf => over_stay b hv f hf.eq_refl)
  rw [Pi.one_apply,R.pitch_one] at t
  exact ⟨t.rails.permits,le_rfl⟩

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [CarryAPI R.toGround]

include le
lemma ink_ships {α β : Type} [Finite α] [Finite β]
    (ξ : (H.M.lug.node h i k α).E) (c : β → Option α) :
    (overPost E H h i k α).Ships (overPost E H h i k β)
      j ξ ((H.M.lug.ink h i k c).pull ξ) (.refl ..)
      (fun x y => y.Reads 1 0 c x (R.keystone q.t)) := by
  have ee : h.Echoes h i 1 c (h.fold i c) :=
    fun _ _ ha p x _ => h.link_fold i c ha p x
  have p := over_ink b v hv s mi mi ee (H.M.lug.ink h i k c) (.refl _)
  rw [Pi.one_apply,R.pitch_one] at p
  exact p.rails.permits.ships (OverAPI.post b v hv s h i k le mi β)
    (Node.Map.pull_roof _ _)

end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
