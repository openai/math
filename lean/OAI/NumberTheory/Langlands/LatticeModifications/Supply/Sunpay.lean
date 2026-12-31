module

public import OAI.NumberTheory.Langlands.LatticeModifications.ButtonsSunray
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Pegged
public import OAI.NumberTheory.Langlands.LatticeModifications.Vacuum

/-!
# Slots and ray of a step payment
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply


open Finset Vacuum

lemma slots_pos (Y : Badges) (s) : s ∈ Y.slots ↔ ∃ k, 0 < Y.width (s,k) := by
  constructor
  · intro h
    obtain ⟨b,bY,rfl⟩ := mem_image.mp h
    exact ⟨b.col.2,sum_pos' (fun a _ => ite_nonneg a.pos.le le_rfl)
      ⟨_,bY,by rw [Badge.width,ite_eq_left (show b.col = (b.slot,b.col.2) from rfl)]; exact b.pos⟩⟩
  · rintro ⟨k,p⟩
    by_contra h
    refine p.ne' (sum_eq_zero fun a m => ite_eq_right fun e =>
      h (mem_image.mpr ⟨_,m,congrArg Prod.fst e⟩))

open PIT

lemma slots_ray {Y : Badges} {F : Face} {w : Qty} {t : ℚ}
    (s : F.supports w) (e : Y.width = t • w) (p : 0 < t) :
    Y.slots = Qty.lit w := by
  ext i
  rw [slots_pos,e,Qty.mem_lit s]
  simp [mul_pos_iff_of_pos_left p]

variable {F : Face} {T : Tray} {A Y : Tokens} {m : Marker}

lemma lags_pay (a : T.kit.Marked A m) (s : m.slots = F.slots) (f : Y.Fits F)
    (b : T.kit.Before Y m.word) :
    (T.shelf F).Lags Y.pay A.pay := by
  intro y yY
  obtain ⟨t,tY,rfl⟩ := mem_image.mp yY
  have u : t.slot ∈ m.slots := s.symm ▸ f.1 t tY
  exact ⟨_,(a.pay u).1,rfl,Tray.lags_pay (b _ tY _ (Marker.token_mem u))⟩

lemma marked_pay_slots {K : Kit} (a : K.Marked A m) (s : m.slots = F.slots)
    (f : A.Fits F) : A.pay.slots = m.slots := by
  apply Subset.antisymm
  · rw [Tokens.pay_slots,s]
    exact image_subset_iff.mpr fun t e => f.1 t e
  · rw [←m.pay_slots]
    exact image_subset_image (Tokens.pay_mono a.subset)

open Filter

lemma Vacuum.Ready.sorted {I : Type} {U : UFrame I}
    {N : I → Ac.{0}} [∀ i, Tensor (N i)]
    {c : ∀ i, Cost (N i)} {D : Deck U} {r w vol}
    (h : Vacuum.Ready D F r c w vol) :
    ∀ᶠ i in U.f, (r i).Sorted (D.tray i) := by
  obtain ⟨_,_,_,_,_,e⟩ := h.traces
  apply D.epoch.eventually_iff.mpr
  filter_upwards [e,h.valid.sync] with i k s
  have p : (D.tray i).Prices (D.epoch.inn i) r :=
    fun _ a _ b => k.core.speed a b
  filter_upwards [p.sorted,s] with _ p s using p.sync s


end OAI.NumberTheory.Langlands.LatticeModifications.Supply
