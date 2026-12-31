module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Capture
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-! Amber scalar costs directly via the span totalization. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Topology
open scoped Ac

variable {I : Type} [Serre.Available.{0}]

private lemma span_total {U : UFrame I} {C : I → Ac.{0}} [∀ i, Abel (C i)]
    (P : ULPlan U C) {X Y : ∀ i, C i} (a : P.ok X) (b : P.ok Y)
    (f : ∀ i, Mor (X i) (X i)) (l r : ∀ i, Mor (Y i) (X i))
    (e : ∀ᶠ i in U.f, (l i).Epic) (h : ∀ᶠ i in U.f, l i ≫ₐ f i = r i) :
    Classical.epsilon (fun g => P.totalMap Y X l ≫ₐ g = P.totalMap Y X r) =
      P.totalMap X X f := by
  have t := (P.totalIso X a).hom_monic
  have s : P.totalMap Y X l ≫ₐ P.totalMap X X f = P.totalMap Y X r := by
    rw [← t.cancel, Mor.seq_assoc, P.totalMap_hom _ _ a a, ← Mor.seq_assoc,
      P.totalMap_hom _ _ b a, P.totalMap_hom _ _ b a, Mor.seq_assoc,
      ← P.map_seq, P.map_congr_ae (P.obj Y b) (P.obj X a) h]
  have d : (P.totalMap Y X l).Epic := by
    have d := (P.totalIso Y b).hom_epic.seq (P.map_epic (P.obj Y b) (P.obj X a) e)
    rw [← P.totalMap_hom _ _ b a] at d
    have i := d.seq (P.totalIso X a).inv_epic
    rw [Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid] at i
    exact i
  apply d.cancel.mp
  rw [s]
  exact Classical.epsilon_spec (p := fun g => P.totalMap Y X l ≫ₐ g = P.totalMap Y X r) ⟨_,s⟩

namespace Ports

variable (U : UFrame I) {p : I → Film} (a : Ports p)

abbrev Focused := (resin U p).ok (fun i => (a i).value)

omit [Serre.Available] in
lemma focused {b : ℝ} (k : ∀ᶠ i in U.f, (p i).ν (a i).X ≤ b) : a.Focused U :=
  (U.ranked_ok _ _).mpr ⟨b, k.mono fun i ki => (a i).len_value_le.trans ki⟩

variable {a U}

lemma Focused.length (k : a.Focused U) :
    Tendsto (fun i => len _ (a i).value) U.f (𝓝 (len _ (pixel U a))) := by
  rw [pixel, (resin U p).totalObj_eq _ k]
  exact U.ranked_transfers _ ((resin U p).obj _ k)

lemma pixel_le {b : ℝ} (k : ∀ᶠ i in U.f, (p i).ν (a i).X ≤ b) :
    len _ (pixel U a) ≤ b :=
  le_of_tendsto (a.focused U k).length (k.mono fun i ki => (a i).len_value_le.trans ki)

variable (c : ∀ i, Scalar (p i).C) {f : ∀ i, Mor (a i).X (a i).X}

lemma Focused.flash_scalar (k : a.Focused U) (e : ∀ᶠ i in U.f, f i = (c i).app _) :
    flash U a a f = (resin U p).totalMap _ _ fun i => (a i).glint (c i) := by
  have pk : (resin U p).ok (fun i => (a i).peak (a i) (f i)) := by
    refine (resin U p).ok_monic
      (fun i => (p i).clear.liftMor ((a i).line (a i) (f i)).incl)
      (fun i => ?_) ((resin U p).ok_bip k k)
    exact Sb.incl_monic _
  unfold PIT.flash
  refine span_total _ k pk _ _ _ ?_ ?_
  · filter_upwards [e] with i hi
    rw [hi]
    exact Port.low_epic_scalar _ _
  · filter_upwards [e] with i hi
    rw [hi]
    exact Port.glint_square ..

lemma Focused.rank_scalar (k : a.Focused U) (e : ∀ᶠ i in U.f, f i = (c i).app _) :
    Tendsto (fun i => (len _).rk ((a i).glint (c i))) U.f (𝓝 ((len _).rk (flash U a a f))) := by
  rw [k.flash_scalar c e]
  let P := resin U p
  change Tendsto _ U.f (𝓝 ((len P.cat).rk (P.totalMap _ _ fun i => (a i).glint (c i))))
  rw [← Length.rk_seq_monic _ _ (P.totalIso _ k).hom_monic, P.totalMap_hom _ _ k k,
    Length.rk_epic_seq _ (P.totalIso _ k).hom_epic]
  exact (U.ranked_transfers _).rk (P.obj _ k) (P.obj _ k) _

lemma Focused.defect_flash_le (k : a.Focused U) (e : ∀ᶠ i in U.f, f i = (c i).app _)
    {b : ℝ} (cap : ∀ᶠ i in U.f, ((p i).reimage (c i)).ν (a i).X ≤ b) :
    len _ (pixel U a) - (len _).rk (flash U a a f) ≤ b :=
  le_of_tendsto (k.length.sub (k.rank_scalar c e))
    (cap.mono fun i hi => ((a i).defect_glint_le (c i)).trans hi)

end Ports
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
