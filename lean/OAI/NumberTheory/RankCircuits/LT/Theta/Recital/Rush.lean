module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Packet
public import OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Feather

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North Auto GL2
open Nat (Primes)
open scoped Classical ComplexOrder

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Primes}

namespace Theta.Duet.Baton

variable {t : Duet K L} (b : t.Baton)
variable [CFT.Post]


omit [CFT.Post] in
private lemma ake (t : Duet K L) (r : Row) (x : Ade L) :
    ∃ v : Spot K r, ‖x r‖ ≤ ‖t.ear v x‖ := by
  obtain ⟨v,h⟩ := Finite.exists_max (fun v : Spot K r => ‖t.ear v x‖)
  refine ⟨v,B.norm_le_spots.mpr (fun w => ?_)⟩
  apply le_trans _ (h (w.under t.i))
  rw [show w.read (x r) = t.ear (w.under t.i) x ⟨w,rfl⟩ by rw [ear_apply]; rfl]
  exact norm_le_pi_norm ..

variable {S : Set (GL2 (Ade K))} (c : IsCompact S)
include c

private lemma last :
    ∀ᶠ p in cofinite, ∀ (v : Spot K (some p)), ∀ g ∈ S, ∀ x, b.packet g x ≠ 0 →
      b.line g x v.place = 1 ∧ ‖t.ear v x‖ ≤ 1 := by
  have h := (Ade.placeG K).compact_late c
  rw [Place.cofinite_iff,cofinite_row] at h
  filter_upwards [b.clean,h] with p hp h v g hg x hx
  have ne := b.line_ne hx v.place
  rw [hp.line v g (h v g hg)] at ne ⊢
  split at ne
  · rename_i l; exact ⟨ite_eq_left l,l⟩
  · exact (ne rfl).elim


private lemma span (v : Spot K (some p)) :
    ∃ C, IsCompact C ∧ ∀ g ∈ S, ∀ x, b.packet g x ≠ 0 → t.ear v x ∈ C := by
  obtain ⟨C,k,h⟩ := t.shawm_support v _ (b.radius_pos p)
    (c.image v.place.continuous_readG)
  exact ⟨C,k,fun g hg x hx => h _ ⟨g,hg,rfl⟩ _ (b.line_ne hx v.place)⟩

private lemma fence :
    ∃ d : Fence, ∀ g ∈ S, ∀ x, b.packet g x ≠ 0 → d.pen x := by
  suffices ∃ d : Fence, ∀ p (v : Spot K (some p)), ∀ g ∈ S, ∀ x, b.packet g x ≠ 0 →
      ‖t.ear v x‖ ≤ d.rail p by
    obtain ⟨d,h⟩ := this
    refine ⟨d,fun g hg x hx p => ?_⟩
    obtain ⟨v,l⟩ := ake t (some p) x
    exact l.trans (h p v g hg x hx)
  refine Fence.find_rail (fun p r => ∀ v : Spot K (some p), ∀ g ∈ S, ∀ x,
      b.packet g x ≠ 0 → ‖t.ear v x‖ ≤ r)
    ((b.last c).mono fun _ h v g hg x hx => (h v g hg x hx).2) (fun p => ?_)
  choose C k h using fun v : Spot K (some p) => b.span c v
  choose D l using fun v => (k v).exists_bound_of_continuousOn continuousOn_id
  obtain ⟨e,r⟩ := Finite.exists_max D
  exact ⟨max (D e) 0, le_max_right .., fun v g hg x hx =>
    le_max_of_le_left ((l v _ (h v g hg x hx)).trans (r v))⟩

private lemma rush (n : ℕ) (v : Place K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ g ∈ S, ∀ x, b.packet g x ≠ 0 →
      ‖t.ear v.spot x‖ ^ n * ‖b.line g x v‖ ≤ D := by
  rcases v with ⟨_|p,w⟩
  · obtain ⟨D,pos,h⟩ := t.clarina_rapid w (b.tc w)
      (c.image w.place.continuous_readG) n
    exact ⟨D,pos.le,fun g hg x _ => h _ ⟨g,hg,rfl⟩ _⟩
  · obtain ⟨C,k,h⟩ := b.span c w
    obtain ⟨D,d⟩ := ((c.image w.place.continuous_readG).prod k).exists_bound_of_continuousOn
      (((continuous_snd.norm.pow n).mul (b.note w).cont.norm).continuousOn)
    exact ⟨max D 0, le_max_right .., fun g hg x hx => le_max_of_le_left
      ((le_abs_self _).trans (d (_,_) ⟨⟨g,hg,rfl⟩, h g hg x hx⟩))⟩

private lemma decay (n : ℕ) :
    ∃ D, ∀ g ∈ S, ∀ x : Ade L, ‖x none‖ ^ n * ‖b.packet g x‖ ≤ D := by
  choose D pos h using b.rush c
  let C v := max (D n v) (D 0 v)
  have m (v) : 0 ≤ C v := le_max_of_le_left (pos n v)
  have e : ∀ᶠ v : Place K in cofinite, v.row ≠ none ∧ ∀ g ∈ S, ∀ x, b.packet g x ≠ 0 →
      b.line g x v = 1 := by
    rw [Place.cofinite_iff,cofinite_row]
    filter_upwards [b.last c] with p hp v
    exact ⟨Option.some_ne_none _,fun g hg x hx => (hp v g hg x hx).1⟩
  obtain ⟨s,hs⟩ := (Flute.after_head e).exists
  refine ⟨∏ v ∈ s, C v, fun g hg x => ?_⟩
  by_cases hx : b.packet g x = 0
  · rw [hx,norm_zero,mul_zero]
    exact Finset.prod_nonneg (fun v _ => m v)
  rw [packet_def,Flute.to_head (fun v hv => (hs v hv).2 g hg x hx), norm_prod]
  obtain ⟨v,l⟩ := ake t none x
  have hv : v.place ∈ s := by_contra fun ne => (hs _ ne).1 rfl
  grw [l]
  rw [← s.mul_prod_erase _ hv, ← s.mul_prod_erase C hv, ← mul_assoc]
  refine mul_le_mul (le_max_of_le_left (h n v.place g hg x hx)) ?_
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (m _)
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun w _ => le_max_of_le_right ?_)
  simpa using h 0 w g hg x hx

omit c in
lemma feather : Feather b.packet :=
  ⟨b.cont_packet, fun _ => b.fence, fun _ => b.decay⟩

end Theta.Duet.Baton
end OAI.NumberTheory.RankCircuits.LT
