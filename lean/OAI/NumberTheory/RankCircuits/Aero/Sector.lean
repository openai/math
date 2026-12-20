module

public import OAI.NumberTheory.RankCircuits.Aero.Stamp
public import OAI.NumberTheory.RankCircuits.Bose.Mask

/-! # Market based on sector pricing -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

variable {S K A α : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
  (p : Price W v)

def sectorMarket : Market S K where
  v := v
  na := true
  k := 1
  q := QPrice.ofUnitPrice p
  worth := Device.price p
  prod := Device.price_prod p
  bonus := Device.price_bonus p
  iso := Device.price_eq p
  base L f := by
    simpa using! p.sector_const_eq L 0 f
  kernel := by
    intro A X Y _ _ _ _ L M f g G hp hc he R
    unfold Device.price
    refine p.sector_le_of_pull_contract L
      (fun a => (a.1.1,a.2)) (fun a => G (a.2,a.1.2)) (read R (baseDev L f)).isScore
      (fun _ _ _ h => ⟨h.1.1,h.2⟩) (hp.pull (fun _ _ _ h => ⟨h.2,h.1.2⟩)) ?_ ?_
    · simp [he,mul_comm]
    · rintro ⟨⟨r,y⟩,x⟩ _ _
      exact add_le_of_nonpos_right (Real.log_nonpos (v.nonneg _) (hc x y))

lemma sector_width {s : Finset S} (hs : s.Nonempty) :
    (sectorMarket p).q.width s = W s :=
  QPrice.ofPrice_width (v := v) p zero_le_one (by simp) hs


variable {p}

lemma via [AddCommMonoid A] [Module K A] {D E : Device S A}
    (h : Device.Le p D E) :
    mint (sectorMarket p) D ≤ mint (sectorMarket p) E :=
  asset_le fun R => by rw [run_mint,run_mint]; exact h.test R

lemma same [AddCommMonoid A] [Module K A] {D E : Device S A}
    (h : Device.Same p D E) :
    mint (sectorMarket p) D = mint (sectorMarket p) E :=
  le_antisymm (via h.le) (via h.ge)

section
variable [CommSemiring A] [Algebra K A]

lemma via_fee {D E : Device S A} {c : ℝ}
    (h : ∀ R, bill p R D ≤ bill p R E + c) :
    mint (sectorMarket p) D ≤ mint (sectorMarket p) E + coin c :=
  asset_le fun R => by rw [run_coin,run_mint,run_mint]; exact h R

lemma via_stock {D : Device S A} (h : Device.Stock p D) :
    Stock (mint (sectorMarket p) D) where
  pos := via h.base
  clone := by rw [← mint_prod]; exact via h.clone

end

variable (p)
variable [CommRing A] [Algebra K A]
open Chip

/-- Tap on signal. -/
def port (u : Pair S) (z : A) := mint (sectorMarket p) (tap u.site u.score z)

lemma stock_port (u : Pair S) (z : A) : Stock (port p u z) :=
  via_stock (stock_tap ..)

lemma port_fit {u v' : Pair S} (h : u.Fits v') (z : A) :
    port p u z ≤ port p v' z := by
  unfold port
  rw [h.1]
  exact via (tap_weaken p _ h.2 _)

@[simp] lemma port_neg (u : Pair S) (z : A) : port p u (-z) = port p u z :=
  same (tap_neg ..)

lemma issue_port {B : Type} [CommRing B] [Algebra K B]
    (g : A →ₐ[K] B) (u : Pair S) (z : A) :
    issue g (port p u z) = port p u (g z) := by
  unfold port
  rw [issue_mint]
  exact same (tap_map ..)

/-- Ports bundle. -/
def bank (F : Finset (Pair S)) (z : A) :=
  mint (sectorMarket p) (bundle F z)

lemma bank_sum (F : Finset (Pair S)) (z : A) :
    bank p F z = ∑ u : F, port p u z :=
  mint_pi ..

lemma stock_bank (F : Finset (Pair S)) (z : A) : Stock (bank p F z) :=
  via_stock (stock_bundle ..)

@[simp] lemma bank_empty (z : A) : bank p ∅ z = 0 :=
  same (bundle_empty ..)

@[simp] lemma bank_singleton (u : Pair S) (z : A) : bank p {u} z = port p u z :=
  same (bundle_singleton ..)


variable {p} {F G : Finset (Pair S)} {u : Pair S} {z : A}

lemma port_le_bank (h : u ∈ F) : port p u z ≤ bank p F z :=
  via (tap_le_bundle h)

lemma Stock.bank_le {x : Asset (sectorMarket p) A}
    (hs : Stock x) (h : ∀ u ∈ F, port p u z ≤ x) :
    bank p F z ≤ x := by
  rw [bank_sum]
  exact hs.gather (fun u _ => h u u.property)

lemma bank_increment {a b : ℝ}
    (ha : model p u F = a) (hb : model p u (F ∪ G) = b) (z : A) :
    bank p G z ≤ bank p (insert u F) z + coin (b - a) := by
  refine via_fee (fun R => ?_)
  rw [EReal.coe_sub, sub_eq_add_neg, ← add_assoc, ← EReal.coe_neg]
  have h := universal p u F G R z
  rw [ha,hb] at h
  simpa only [add_assoc, ← EReal.coe_add,add_neg_cancel,EReal.coe_zero,add_zero] using add_le_add_left h ((-a : ℝ) : EReal)

lemma stamp_port [Finite α] {u : Pair S} {z : α → K}
    (hb : ∀ a, z a ≠ 0 → u.score + Real.log (v (z a)) ≤ 0) :
    port p u z ≤ stamp (sectorMarket p) u.site z := by
  let := Fintype.ofFinite (Set.range z)
  refine via (here_le_sum (here_tap ..) ?_ (Y:=Set.range z) (fun _ a => a)
    (fun n a => a.val^n) (fun _ => Finset.univ) ?_ ?_)

  · exact ⟨fun _ _ _ => .rfl⟩
  · intro n; ext; simp [Finset.sum_apply]
  · rintro (_|n) ⟨_,a,rfl⟩ _ hn
    · simp
    rw [map_pow,Real.log_pow,mul_comm]
    change _ * _ + _ ≤ 0
    rw [← add_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (hb a (fun e => hn (by simp [e]))) (Nat.cast_nonneg (n+1))
