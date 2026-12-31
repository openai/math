module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate.Auction
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate.Cash
import OAI.NumberTheory.Langlands.DepthCuts

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic
open Filter Mirror
open scoped Ac Topology

namespace Crate

variable {I : Type} {U : UFrame I} {g : I → Gear}
variable {S : Type*} {B : ∀ i, (g i).N} {p : Crate U g S B}
variable {E F : Plate g B} {a b : S → ℝ} {warm : (S → ℝ) → Prop}

lemma pays_slice (p : Crate U g S B) (t : ℝ) :
    p.Pays (fun _ => t) (p.slice t) := by
  intro n ε hε
  filter_upwards with i z _
  rw [gap_eq_zero.mpr (show p.slice t i ≤ (p.stall i).bill (fun _ => t) z
    from le_sup_right)]
  exact mul_nonneg hε.le (mul_pos (p.stall i).width_pos (p.stall i).mass_pos).le

lemma deep_room {t} (h : p.Deep t) : p.Room (fun _ => t) :=
  ⟨fun _ => h.1, t, h, fun _ => le_rfl⟩

lemma Healthy.full (hp : p.Healthy) (ha : p.Room a) (h : p.Pays a E)
    (c : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, p.cost E i ≤ p.value a + ε) :
    p.Full a E :=
  h.full (hp.reaches_value ha) c

lemma Full.limit (h : p.Full a E) (hp : p.Healthy) (ha : p.Room a) :
    Tendsto (p.cost E) U.f (𝓝 (p.value a)) :=
  hp.price ha _ h

lemma Full.gap (h : p.Full a E) (k : p.Full b F)
    (hp : p.Healthy) (ha : p.Room a) (hb : p.Room b) (hab : a ≤ b) :
    p.Limit (fun i => Langlands.gap (E i) (F i)) (p.value b - p.value a) := by
  have q : p.Full a (E ⊔ F) :=
    ⟨h.pays.sup (k.pays.anti hab), fun _ ht => (h.spans _ ht).trans <|
      Below.of_eventually <| Eventually.of_forall fun _ => le_sup_left⟩
  have eq : (fun i => Langlands.gap (E i) (F i) / p.cash i) = (fun i => p.cost F i - p.cost (E ⊔ F) i) := by
    ext i
    rw [gap_eq]
    simp only [cost, Langlands.gap, top_inf_eq, Pi.sup_apply]
    ring
  unfold Limit
  rw [eq]
  exact (k.limit hp hb).sub (q.limit hp ha)

lemma special_of_currency (hp : p.Healthy) (K : Plate g B) (r : ℝ)
    (pays : ∀ {t}, p.Deep t → p.Pays (fun _ => t) K)
    (cost : ∀ {t}, p.Deep t → Tendsto (p.cost (K ⊔ p.slice t)) U.f (𝓝 (t*r)))
    (rich : ∀ {t}, p.Deep t → t*r ≤ p.value (fun _ => t)) :
    p.Special K r := by
  have hf (t) (ht : p.Deep t) : p.Full (fun _ => t) (K ⊔ p.slice t) := by
    apply hp.full (deep_room ht) ((pays ht).sup (p.pays_slice t))
    intro ε hε
    exact (cost ht).eventually (ge_mem_nhds (lt_of_le_of_lt (rich ht) (lt_add_of_pos_right _ hε)))
  refine ⟨hp, ?_, fun {t} => hf t, ?_⟩
  · rintro a ⟨_,t,ht,h⟩
    exact (pays ht).anti h
  · exact fun {t} ht => tendsto_nhds_unique ((hf t ht).limit hp (deep_room ht)) (cost ht)

lemma Full.cleared (h : p.Full a E) : p.Cleared warm a E :=
  ⟨h.pays,fun _ _ le _ hf => h.spans _ (hf.anti le)⟩

lemma Cleared.full (h : p.Cleared warm a E) (ha : p.Room a) (wa : warm a) :
    p.Full a E :=
  ⟨h.pays,h.covers ha wa le_rfl⟩

lemma Cleared.change (h : p.Cleared warm a E) (pay : p.Pays a F) (le : p.Below E F) :
    p.Cleared warm a F :=
  ⟨pay,fun hb wb hab _ hf => (h.covers hb wb hab _ hf).trans le⟩

lemma Cleared.obtain (h : p.Cleared warm a E) (hp : p.Healthy)
    (hb : p.Room b) (wb : warm b) (le : a ≤ b) :
    ∃ F ≤ E, p.Full b F := by
  obtain ⟨F,hf,_⟩ := hp.exists_full hb
  have c := h.covers hb wb le F hf.pays
  have c' : p.Below F (F ⊓ E) := by
    simpa only [Below, gap, Pi.inf_apply, ← inf_assoc, inf_idem] using c
  exact ⟨F ⊓ E, inf_le_right, hf.pays.mono <| Eventually.of_forall fun _ => inf_le_left,
    fun _ h => (hf.spans _ h).trans c'⟩

lemma cleared_iff (hp : p.Healthy) :
    p.Cleared warm a E ↔ p.Pays a E ∧ ∀ b, p.Room b → warm b → a ≤ b →
      ∃ F, p.Pays b F ∧ p.Below F E ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, p.cost F i ≤ p.value b + ε := by
  constructor
  · intro h
    refine ⟨h.pays, fun b hb wb le => ?_⟩
    obtain ⟨F,hf,_⟩ := hp.exists_full hb
    exact ⟨F,hf.pays,h.covers hb wb le _ hf.pays, fun _ hε =>
      (hf.limit hp hb).eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))⟩
  · rintro ⟨h,w⟩
    refine ⟨h, fun {b} hb wb le G hg => ?_⟩
    obtain ⟨F,hf,hfe,c⟩ := w b hb wb le
    exact ((hp.full hb hf c).spans G hg).trans hfe

end Crate
end OAI.NumberTheory.Langlands.LatticeModifications.Epic
