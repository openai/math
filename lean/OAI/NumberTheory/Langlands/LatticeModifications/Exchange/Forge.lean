module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Pilot
import OAI.NumberTheory.Langlands.WittVector.Unit

/-!
# Forging a half-square

Solve one probe, with a guarantee on its reduction (`Reads`) and control
within any toned subring containing the initial matrix and inverse.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open AG
open _root_.WittVector (constantCoeff teichmuller)
open Gauge (matrix)
open Step

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [ZeroCast R p] [PerfectRing R p]
variable {n : ℕ} {E : Type} {x y : Step n E} {T : Tile p R}
variable {g : Gauge n E (WittVector p R)} {u v : R} {B : Subring (WittVector p R)}

local notation "W" => WittVector p R
local notation "c₀" => constantCoeff
local notation "τ" => teichmuller p
variable {X : Fin n → R}

namespace Tile.Toned

lemma spill_mem (tone : T.Toned B) {w} (hw : w ∈ B) : spill w ∈ B := by
  apply tone.tail
  have e : w - τ (c₀ w) = p * spill w := sub_eq_iff_eq_add'.mpr (pour w)
  rw [← e]
  exact B.sub_mem hw (tone.teich _)

lemma skim_mem (tone : T.Toned B) {w} (hw : w ∈ B) : skim T w ∈ B :=
  B.add_mem (tone.teich _) (B.mul_mem (tone.teich _) (B.mul_mem tone.ea (tone.spill_mem hw)))

lemma pilot_mem (tone : T.Toned B) (i) (hw : probe y g i ∈ B) :
    pilot x y T g v X i ∈ B := by
  rw [pilot]
  split
  · exact B.add_mem (tone.teich _) (B.mul_mem (B.mul_mem (tone.teich _) tone.ea)
      (tone.spill_mem hw))
  · exact B.mul_mem (B.mul_mem (tone.teich _) (B.sub_mem tone.ea tone.eg)) hw

lemma unskim (T : Tile p R) (w : W) : skim T w = w - T.α * spill w := by
  nth_rw 2 [pour w]
  rw [skim, Tile.α]
  ring

lemma ray (tone : T.Toned B) (h : Codes x y g u X) (ht : T.t = u * v)
    (i) (hw : probe y g i ∈ B) :
    ∃ a ∈ B, probe y g i * drip x y T.γ i - τ u * skim T (pilot x y T g v X i) = T.α * a := by
  let z := pilot x y T g v X i
  suffices e : ∃ a ∈ B, probe y g i * drip x y T.γ i - τ u * pilot x y T g v X i = T.α * a by
    obtain ⟨a, ha, e⟩ := e
    refine ⟨a + τ u * spill z, B.add_mem ha (B.mul_mem (tone.teich _)
      (tone.spill_mem (tone.pilot_mem _ hw))), ?_⟩
    rw [unskim, mul_sub, sub_sub_eq_add_sub, mul_add, ← e]
    unfold z; ring
  rw [pilot, drip]
  split
  · rename_i hi
    refine ⟨_, tone.spill_mem hw, ?_⟩
    nth_rw 1 [pour (probe y g i)]
    rw [h i hi, Tile.α, ht, map_mul, map_mul]; ring
  · refine ⟨_, hw, ?_⟩
    rw [Tile.γ, Tile.α, ht, map_mul]; ring

end Tile.Toned

omit [ZeroCast R p] [PerfectRing R p] in
lemma restrict_unit (z : Wˣ) {a : B} (e : B.subtype a = z.val) (h : (z⁻¹).val ∈ B) :
    IsUnit a := by
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, h⟩, Subtype.ext ?_⟩
  change B.subtype a * _ = 1
  rw [e]
  exact Units.mul_inv _

lemma Tile.Toned.skim_unit (tone : T.Toned B) {w} (hw : w ∈ B)
    (hc : IsUnit (c₀ w)) (hs : IsUnit (c₀ (skim T w))) :
    IsUnit (⟨_, tone.skim_mem hw⟩ : B) := by
  have u : IsUnit (skim T w) := (WittVector.isUnit_iff_coeff_zero _).mpr hs
  exact restrict_unit u.unit rfl
    (tone.prune _ _ _ hc (B.mul_mem tone.ea (tone.spill_mem hw)) rfl)

lemma sculpt {C : Type} [CommRing C] {γ α : C}
    (hy : y.rank = 1) (reg : PairReg γ α) (g₁ : Gauge n E C)
    (s : Fin n → C) (δ : C) (e : ∀ i, α ∣ probe y g₁ i * drip x y γ i - δ * s i)
    (j) (hj : IsUnit (s j)) :
    ∃ a, Half x y γ α g₁ a ∧ (∀ e, (matrix a e).det = 1) ∧
      ∃ z : Cˣ, ∀ i, probe y a i = z.val * s i := by
  let z := hj.unit
  obtain ⟨a, ha, d⟩ := probe_exists y j (fun i => (z⁻¹).val * s i) z.inv_mul
  refine ⟨a, ?_, d, z⁻¹, congrFun ha⟩
  let f := Ideal.Quotient.mk (Ideal.span {α})
  apply (half_iff hy f (fun _ => Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton)
    reg.quot_regular).mpr
  apply Seen.clear (δ := f (δ * z.val))
  intro i
  rw [probe_map, probe_map, drip_map, ha, ← map_mul, ← map_mul,
    mul_assoc δ, ← mul_assoc z.val, z.mul_inv, one_mul]
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (e i))

lemma forge (hy : y.rank = 1) (tone : T.Toned B) (good : T.Good)
    (ht : T.t = u * v)
    {γ α : B} (reg : PairReg γ α) (hg : B.subtype γ = T.γ) (ha : B.subtype α = T.α)
    (g₁ : Gauge n E B)
    (ready : Ready x y T (Gauge.map B.subtype g₁) u v) :
    ∃ a : Gauge n E B, Half x y γ α g₁ a ∧ (∀ e, (matrix a e).det = 1) ∧
      ∀ b c, Reads x y T ⟨Gauge.map B.subtype g₁, Gauge.map B.subtype a, b, c⟩ u v := by
  let g₀ := Gauge.map B.subtype g₁
  obtain ⟨X, h, j, hc, hs⟩ := ready
  have mem (i) : probe y g₀ i ∈ B := by
    unfold g₀
    rw [probe_map]
    exact (probe y g₁ i).property
  let m := pilot x y T g₀ v X
  have mm (i) : m i ∈ B := tone.pilot_mem _ (mem i)
  let s i : B := ⟨_, tone.skim_mem (mm i)⟩
  let δ : B := ⟨_, tone.teich u⟩
  have e (i) : α ∣ probe y g₁ i * drip x y γ i - δ * s i := by
    obtain ⟨w, hw, ew⟩ := tone.ray h ht i (mem i)
    refine ⟨⟨_, hw⟩, ?_⟩
    apply (show Function.Injective B.subtype from Subtype.val_injective)
    rw [map_sub, map_mul, map_mul, map_mul, ← drip_map, hg, ha, ← probe_map]
    exact ew

  obtain ⟨a, half, det, z, hz⟩ := sculpt hy reg g₁ s δ e j (tone.skim_unit (mm j) hc hs)
  refine ⟨a, half, det, fun _ _ => ?_⟩
  refine ⟨Units.map (constantCoeff.comp B.subtype).toMonoidHom z, fun i z' hz' => ?_⟩
  have ru : IsRegular u := left_reg (ht ▸ good.reg_t)
  dsimp only
  rw [← c_pilot ru h i z' hz', probe_map, hz, map_mul, map_mul]
  change T.t ∣ c₀ (B.subtype z.val) * c₀ (skim T (m i)) - c₀ (B.subtype z.val) * c₀ (m i)
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (c_skim ..) _

lemma Tile.Toned.tags (tone : T.Toned B) (good : T.Good) :
    ∃ γ α : B, PairReg γ α ∧ B.subtype γ = T.γ ∧ B.subtype α = T.α := by
  let b : B := ⟨_, tone.teich T.t⟩
  let g : B := ⟨_, tone.eg⟩
  let a : B := ⟨_, tone.ea⟩
  refine ⟨p - b * g, p - b * a, ?_, ?_, ?_⟩
  · refine gapPair B.subtype Subtype.val_injective ?_ good rfl rfl rfl
      (restrict_unit good.unit.unit rfl (tone.gap _ rfl))
    intro w h
    obtain ⟨z, hz⟩ := p_dvd_of_zero _ h
    have hm := tone.tail z (hz ▸ w.2)
    refine ⟨⟨_, hm⟩, ?_⟩
    apply (show Function.Injective B.subtype from Subtype.val_injective)
    rw [hz, map_mul, map_natCast]; rfl
  · rw [map_sub, map_mul, map_natCast]; rfl
  · rw [map_sub, map_mul, map_natCast]; rfl

omit [ZeroCast R p] [PerfectRing R p] in
lemma least_toned (T : Tile p R) (g : Gauge n E W) :
    ∃ B : Subring W, T.Toned B ∧ Controlled B g ∧
      ∀ B', T.Toned B' → Controlled B' g → B ≤ B' := by
  let S := {B : Subring W | T.Toned B ∧ Controlled B g}
  refine ⟨sInf S, ?_, ?_, fun _ h h' => sInf_le ⟨h, h'⟩⟩
  · constructor
    · exact Subring.mem_sInf.mpr (fun _ h => h.1.eg)
    · exact Subring.mem_sInf.mpr (fun _ h => h.1.ea)
    · exact fun _ e => Subring.mem_sInf.mpr (fun _ h => h.1.gap _ e)
    · exact fun _ => Subring.mem_sInf.mpr (fun _ h => h.1.teich _)
    · exact fun _ hw => Subring.mem_sInf.mpr (fun _ h =>
        h.1.tail _ (Subring.mem_sInf.mp hw _ h))
    · exact fun _ _ _ u hw eq => Subring.mem_sInf.mpr (fun _ h =>
        h.1.prune _ _ _ u (Subring.mem_sInf.mp hw _ h) eq)
  · exact ⟨fun _ _ _ => Subring.mem_sInf.mpr (fun _ h => h.2.1 ..),
      fun _ _ _ => Subring.mem_sInf.mpr (fun _ h => h.2.2 ..)⟩

section
variable {C : Type} [CommRing C] {L L' : Subring C}

lemma Controlled.restrict {g : Gauge n E C} (h : Controlled L g) :
    ∃ g' : Gauge n E L, Gauge.map L.subtype g' = g := by
  let a (e) : Matrix (Fin n) (Fin n) L := Matrix.of (fun i j => ⟨_, h.1 e i j⟩)
  let b (e) : Matrix (Fin n) (Fin n) L := Matrix.of (fun i j => ⟨_, h.2 e i j⟩)
  let f : Matrix (Fin n) (Fin n) L →+* Matrix (Fin n) (Fin n) C := L.subtype.mapMatrix
  have inj : Function.Injective f :=
    fun _ _ e => Matrix.ext fun i j => Subtype.ext (Matrix.ext_iff.mpr e i j)
  refine ⟨fun e => ⟨a e, b e, inj ?_, inj ?_⟩, ?_⟩
  · rw [map_mul, map_one]; exact (g _).val_inv
  · rw [map_mul, map_one]; exact (g _).inv_val
  · funext e; exact Units.ext rfl

lemma Controlled.of_map (le : L ≤ L') (g : Gauge n E L) :
    Controlled L' (Gauge.map L.subtype g) := by
  constructor
  · exact fun e i j => le (matrix g e i j).property
  · rw [← map_inv]; exact fun e i j => le (matrix g⁻¹ e i j).property

lemma map_det_one (g : Gauge n E L) (e) (h : (matrix g e).det = 1) :
    (matrix (Gauge.map L.subtype g) e).det = 1 := by
  change (L.subtype.mapMatrix (matrix g e)).det = _
  rw [← RingHom.map_det, h, map_one]

end

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
