module

public import OAI.NumberTheory.Transcendence.Exponential.Displacement.Light
public import OAI.NumberTheory.Transcendence.Exponential.Displacement.Cancel
public import OAI.NumberTheory.Transcendence.Exponential.Probe.Spec
public import OAI.NumberTheory.Transcendence.Exponential.Lens.Generate
public import OAI.NumberTheory.Transcendence.Groups.Motion.Defs
import OAI.NumberTheory.Transcendence.Exponential.Displacement.Sampling
import OAI.NumberTheory.Transcendence.Exponential.Lens.Residual

/-!
# Motion to displacement contradiction

Finish the obstruction from the algebraic witness. Preparation order:

1. Obtain a ready vertex, lens, number field for light values, and parameter costs.
2. Choose motion test polynomial and budget constant (enlarged for those costs).
3. Choose splitting field to get motion and good primes.
4. For all large indices form a board and seed. For each relevant prime use residual
   action, motion test, and nonlinear point pads to form the forbidden packet data.

The main theorem assumes motion persistence after restriction to each further number
field, to be supplied later using power dominance. The field choice in (1) is key:
restriction is **fixed**, despite the growing number of light entries.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Displacement
open Matrix Groups Drive Arith Probe Lens PolyAction Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Subgroup (GL ι ℂ)}
variable {base K : IntermediateField ℚ ℂ}

namespace Witness

variable {ν κ : Type} [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
variable {x : Coord ι ν → ℂ} {y : ℂ} {H : Witness G x y} {S : H.Schedule}

section

variable {Γ : Type} [Group Γ] {p : Nat.Primes}
variable {pt : H.Key S.J → Coord ι ν → ZMod p}

private def spot (ρ : Γ →* GL ι (ZMod p)) (σ : Γ) (z : Coord ι ν → ZMod p) :=
  translate z (ρ σ⁻¹).val

omit [Fintype ν] [DecidableEq ν] in
private lemma spot_one (ρ : Γ →* GL ι (ZMod p)) : spot (ν := ν) ρ 1 = id := by
  funext z
  simp [spot]

private def packet (hp : H.Sample pt) (ρ : Γ →* GL ι (ZMod p)) (i : Fin H.e) :
    S.board.Packet p Γ where
  F := H.chiSet S.J S.N
  d σ j := pointRow S.J (spot ρ σ (pt j)) H.topLane
  b σ j := pointRow S.J (spot ρ σ (pt j)) (H.oblique (pt j) i)
  surj_A k r := H.surj_pullA hp (S.time_le none k) r
  surj_B k r := by
    have hl (a : Fin (2*H.e)) : S.time none k + 1 + a.val ≤ S.N := by
      rw [← S.time_some]; exact S.time_le _ _
    obtain ⟨u, hu⟩ := H.surj_pullB hp hl r
    exact ⟨u, fun a => by
      specialize hu a
      rw [← S.time_some] at hu
      exact hu⟩
  zero_B _ v hv _ := H.pullB_zero v hv
  fill_A k r := by
    rw [spot_one]
    exact H.reachable_fill hp (S.time_le none k) r
  absorbed_A k j := by
    rw [spot_one]
    exact H.reachable_oblique S.J (hp.good j) (S.time_le none k) i

end

variable {V : Vertex base κ} {pr : Set Nat.Primes}
variable {A : RSys qbar (↥pr × ↥(GK base)) ι} {focus : κ → ℤ}
variable [NumberField base] [NumberField K]

private lemma admits (L : LensAt (V.sys pr) A focus)
    (W : Kit V focus L.B K S)
    (F : IntermediateField ℚ ℂ) (hF : GK F ≤ GK base)
    (p : Nat.Primes) (C : ℕ) (hd : (L.denom : ZMod p) ≠ 0)
    (hJ : S.J < Nat.card (ZMod p)) (hb : S.b < Nat.card (ZMod p))
    (ρ : GK F →* GL ι (ZMod p))
    (hs : ∀ σ, ∃ c : (ZMod p)ˣ,
      Sends L.B (V.galMod p (Subgroup.inclusion hF σ)) (ρ σ) c)
    (hp : H.Passes F C S.J ρ) :
    Admits W.make (GK F) hF p C (H.e * H.dim (H.deg S.J S.N)) := by
  constructor
  · obtain ⟨hf, _⟩ := L.focus_cast hd
    exact ⟨Units.mk0 _ (pow_ne_zero S.J hf.d), fun _ j => Amp.active _ hJ hf j⟩
  obtain ⟨pt, i, hp, ho⟩ := hp
  refine ⟨packet hp ρ i, H.card_chiSet, ?_, ?_⟩
  · intro j
    apply (ho j).mono le_rfl
    rintro σ ⟨hσ, h⟩
    obtain ⟨_, hg, he⟩ := H.good_of_success i h
    obtain ⟨a, ha⟩ := H.reachable_shift S.J S.N i hg he
    exact ⟨hσ, a, fun k => ha _ (S.time_le none k)⟩
  · intro σ
    obtain ⟨c, hc⟩ := hs σ⁻¹
    rw [_root_.map_inv (Subgroup.inclusion hF), _root_.map_inv (V.galMod p)] at hc
    have horder := W.bound.trans_lt hb
    have hr (v : H.Lane none → ZMod p) (z : Coord ι ν → ZMod p) :
        W.make.Rel (Subgroup.inclusion hF σ) (c ^ S.J) none
          (pointRow S.J (spot ρ 1 z) v) (pointRow S.J (spot ρ σ z) v) := by
      rw [spot_one]
      intro j
      exact Amp.shift _ horder hc j z v
    exact ⟨_, fun j => ⟨hr H.topLane (pt j), hr (H.oblique (pt j) i) (pt j)⟩⟩

private lemma threshold {α : Type} (f : α → ℕ) {P : α → Prop} (h : ∀ᶠ t in cofinite, P t) :
    ∃ n, ∀ t, n < f t → P t := by
  obtain ⟨n, hn⟩ := ((eventually_cofinite.mp h).image f).bddAbove
  exact ⟨n, fun t ht => by_contradiction fun h => ht.not_ge (hn ⟨t, h, rfl⟩)⟩

private lemma prepare (H : Witness G x y) (K F : IntermediateField ℚ ℂ)
    [NumberField K] [NumberField F]
    (hF : GK F ≤ GK base) (hv : Continuous V.gal)
    (L : LensAt (V.sys pr) A focus)
    (hpr : ∃ E : IntermediateField ℚ ℂ, NumberField E ∧
      ∀ᶠ p : Nat.Primes in cofinite, (E →+* ℚ_[p]) → p ∈ pr)
    (hm : Motion G pr (fun t : ↥pr × ↥(GK F) => A.T (t.1, Subgroup.inclusion hF t.2))) :
    ∃ (E : IntermediateField ℚ ℂ) (D d m : ℕ), NumberField E ∧
      ∀ (S : H.Schedule) (W : Kit V focus L.B K S) (C : ℕ), D ≤ C →
      ∀ p : Nat.Primes, m < p.val → (E →+* ℚ_[p]) → S.b < p.val → d + S.J < p.val →
        Admits W.make (GK F) hF p C (H.e * H.dim (H.deg S.J S.N)) := by
  obtain ⟨f, d, D, hf, h⟩ := H.motion_test F
  obtain ⟨E₁, _, h₁⟩ := hpr
  obtain ⟨E₂, _, h₂⟩ := hm f hf
  obtain ⟨m₁, hm₁⟩ := threshold (fun p : Nat.Primes => p.val) h₁
  obtain ⟨m₂, hm₂⟩ := threshold (fun p : pr => p.val.val) h₂
  refine ⟨E₁ ⊔ E₂, D, d, max (max m₁ m₂) L.denom.natAbs, inferInstance, ?_⟩
  intro S W C hC p hp ep hb hJ
  simp only [max_lt_iff] at hp
  have hpr := hm₁ p hp.1.1 (ep.comp (IntermediateField.inclusion le_sup_left).toRingHom)
  obtain ⟨σ, g, hg, hu⟩ := hm₂ ⟨p, hpr⟩ hp.1.2
    (ep.comp (IntermediateField.inclusion le_sup_right).toRingHom)
  have hd : (L.denom : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun e => hp.2.not_ge (by simpa using Int.natAbs_le_of_dvd_ne_zero e L.denom_ne_zero)
  obtain ⟨ρ, hl, hs, hr⟩ := L.residual hv p hpr hd
  rw [← Nat.card_zmod p.val] at hb hJ
  refine admits L W F hF p C hd (lt_of_le_of_lt (Nat.le_add_left ..) hJ) hb
    (ρ.comp (Subgroup.inclusion hF)) (fun _ => hs _) ?_
  refine h (ρ.comp (Subgroup.inclusion hF)) (hl.comp_continuous
    (show Continuous (Subgroup.inclusion hF) from continuous_subtype_val.subtype_mk _))
    ⟨σ, ?_⟩ C S.J hC hJ
  rw [MonoidHom.comp_apply]
  exact hr (Subgroup.inclusion hF σ) g hg f hu

end Witness

public theorem cancels_of_extracted (np : NoPacket) (lc : Witness.LightCoordination)
    [NumberField base]
    {pr : Set Nat.Primes} {A : RSys qbar (↥pr × ↥(GK base)) ι}
    (he : Extracted base pr False A)
    (hpr : ∃ E : IntermediateField ℚ ℂ, NumberField E ∧
      ∀ᶠ p : Nat.Primes in cofinite, (E →+* ℚ_[p]) → p ∈ pr)
    (hm : ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (hF : base ≤ F),
      Motion G pr (fun t : ↥pr × ↥(GK F) =>
        A.T (t.1, Subgroup.inclusion (GK_antitone hF) t.2))) :
    Cancels G A.P := by
  intro scale M hM ν _ z hz β a ha x y hx hy H
  let : DecidableEq ν := Classical.typeDecidableEq ν
  have hx' : x = translate (glueCoords M.val z) (A.P.val.map scale.ι) := hx
  have hz' : ∀ i, glueCoords M.val z i ∈ scale.S := by
    rintro (⟨i,j⟩|i)
    exacts [hM i j, hz i]

  obtain ⟨κ, V, hv, hv', focus, L⟩ := he
  let lens := L.some
  obtain ⟨K, r, hK, hr, kw⟩ := H.kit_exists lc hv lens scale β _ hz' hx' a ha hy

  let F := base ⊔ K
  have ge : base ≤ F := le_sup_left
  obtain ⟨E, D, d, m, hE, admitPkt⟩ := H.prepare K F (GK_antitone ge) hv' lens hpr (hm F ge)

  obtain ⟨C, hC, build⟩ := H.exists_schedule D (fun J => max (r J) (max m (d + J)))
    (fun _ h => (hr _ h).max' (.max' (.const _) (.add (.const _) h)))
  apply np E C
  filter_upwards [build] with s h no
  obtain ⟨S, hs, model, hbudget, hsmall⟩ := h
  simp only [sup_le_iff] at hbudget
  obtain ⟨W⟩ := kw S hbudget.1
  refine no S.board hs _ _ _ model W.make (GK F) (GK_antitone ge)
    (GK_antitone (show K ≤ F from le_sup_right)) ?_
  intro p hp ep
  have hb : S.b < p.val := by
    have : Real.exp s ≤ (p.val : ℝ) := by
      rw [← Real.exp_log (show (0:ℝ) < p.val from Nat.cast_pos.mpr p.2.pos)]
      exact Real.exp_le_exp.mpr hp.1
    exact_mod_cast hsmall.trans_le this
  exact admitPkt S W C hC p (hbudget.2.1.trans_lt hb) ep hb (hbudget.2.2.trans_lt hb)

end OAI.NumberTheory.Transcendence.Exponential.Displacement
