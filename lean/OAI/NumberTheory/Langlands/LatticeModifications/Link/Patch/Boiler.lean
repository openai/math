module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch.Guest
public import OAI.NumberTheory.Langlands.LatticeModifications.ContactTake
public import OAI.NumberTheory.Langlands.LatticeModifications.Dab
public import OAI.NumberTheory.Langlands.LatticeModifications.Rise.Prismatic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Volume
import OAI.NumberTheory.Langlands.LatticeModifications.WallSpan
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology
import OAI.NumberTheory.Langlands.LatticeModifications.Pigment

/-!
Horizontal boiler. Retained ink widths dominate a uniform slab of principal
valid width. This is needed to absorb all the vertical debt, and constants
must precede the choice of station.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch
open AG Space Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}

open Filter _root_.Topology
universe u
variable {ι : Type u} {y : ℕ → S.QuakeShape} {r : Station ι l y}
  {U : UFrame ι} {A : Badges} {L : Patch l} {d δ f : ℝ}

abbrev Fit.duo (h : L.Fit) := h.rise.twin.shape h.rise.twin.base

def Around.heat (a : L.Around d δ r A) (h : L.Fit) (P : Reserve) :
    h.duo.Panel → ℝ :=
  h.rise.twin.width h.rise.twin.base <| h.rise.twin.sumPair <|
    h.rise.twin.split (fun i => r.s0.dab r.x P (A.atSlot ((a.guard h).slot i)))

def Boiler (h : L.Fit) (f D c : ℝ) : Prop :=
  ∀ {ι : Type u} {y} {r : Station ι l y} {U} {A} {d δ},
  r.Valid U A → δ ≤ D → ∀ (a : L.Around d δ r A) (T : L.Deletion r A δ f),
    h.duo.ValidWidth (a.heat h T.keep - c • h.duo.principal)

theorem Deletion.warm (T : L.Deletion r A δ f) (hf : 0 ≤ f) (hd : δ < 1 - f) (b) :
    0 < WorkerSet.width (T.keep b) :=
  lt_of_lt_of_le (sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < 1-δ)).mpr (by linarith))) (T.safe b)

private theorem more {α n p} {w : Fin n ⊕ α → ℝ} (hw : InBand p w)
    {β : Type} {v : β → Fin n ⊕ α → ℝ} (B : Finset β) (hv : ∀ b ∈ B, InBand p (v b)) :
    InBand p (∑ b ∈ B, v b + w) := by
  classical
  induction B using Finset.induction_on with
  | empty => simpa
  | @insert b B h ih =>
    rw [Finset.sum_insert h, add_assoc]
    exact (hv b (by simp)).add (ih (fun j e => hv j (Finset.mem_insert_of_mem e)))

private abbrev duct (L : Patch l) (t : S.clock.Color) :=
  (L.q.shape.arr false).wallWidth (S.clock.len t)

private theorem duct_cont (L : Patch l) : Continuous (duct L) :=
  ((L.q.shape.arr false).wallWidth.continuous_of_finiteDimensional).comp S.clock.continuous_len

private theorem duct_band (hr : r.Valid U A) (a : L.Around d δ r A) (h : L.Fit)
    (b) (hb : b ∈ A) : InBand p (duct L (r.s0.color b.col)) := by
  obtain ⟨h₁,h₂⟩ := hr.strict b hb
  simp only at h₁
  replace hb : b.slot ∈ L.slots := a.slots ▸ Finset.mem_image_of_mem _ hb
  have eq (t) : L.q.shape.order t = L.q.shape.order false := by
    cases t
    · rfl
    · exact h.ordinary.symm
  rw [a.shape _ hb, eq] at h₁
  exact (L.q.shape.arr false).inBand_wallWidth p.2.pos h₁ h₂

private theorem heat_eq (a : L.Around d δ r A) (h : L.Fit) (P : Reserve) (i) :
    (fun j => a.heat h P ⟨i, j⟩) =
    ∑ b ∈ A.atSlot (L.slot i.1), ((r.x b).width * WorkerSet.width (P b)) •
      duct L (r.s0.color b.col) := by
  apply funext
  intro j
  rw [Around.heat, Rise.width_apply, Rise.sumPair_split]
  simp only [Schedule.dab, map_sum, map_smul, ClockData.bleed_ink, Finset.sum_apply]
  rfl

private abbrev main (L : Patch l) :
    (L.q.shape.arr false).profile.Panel → ℝ :=
  fun j => principalWidth j

private abbrev fuel (L : Patch l) (f : ℝ) (c : Supply.Col) :=
  (1-f)/2 * L.width c

private theorem near (h : L.Fit) (hf : f < 1) :
    ∀ᶠ D : ℝ in 𝓝[>] 0, ∀ c ∈ L.active, ∀ t,
      dist t (L.color c) ≤ D → InBand p (fuel L f c • duct L t - D • main L) := by
  apply (L.active.finite_toSet.eventually_all).mpr
  intro c hc
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp (show c ∈ L.active from hc)
  have hd : InBand p (duct L (L.color c)) :=
    (L.q.shape.arr false).inBand_wallWidth p.2.pos (h.strict _ h₁) (h.spread _ h₁)
  let v (z : ℝ × S.clock.Color) := fuel L f c • duct L z.2 - z.1 • main L
  have hv : Continuous v := by
    unfold v
    exact Continuous.sub
      (Continuous.smul (f := fun _ => fuel L f c) continuous_const
        ((duct_cont L).comp continuous_snd))
      (Continuous.smul (g := fun _ => main L) continuous_fst continuous_const)
  have v₀ : InBand p (v (0, L.color c)) := by
    simp only [v, zero_smul, sub_zero]
    exact hd.smul (mul_pos (by linarith) h₂)
  obtain ⟨ε,hε,he⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (hv.continuousAt.eventually v₀.eventually)
  filter_upwards [Ioo_mem_nhdsGT hε] with D hD t ht
  exact he (x := (D,t)) (by
    simp [Metric.mem_closedBall, Prod.dist_eq, abs_of_pos hD.1, hD.2.le, ht.trans hD.2.le])

private theorem column (T : L.Deletion r A δ f) {c} (hc : c ∈ L.active)
    (hd : δ < (1-f)/2) :
    fuel L f c < ∑ b ∈ T.core.filter (·.col = c),
      (r.x b).width * WorkerSet.width (T.keep b) := by
  have hw := (Finset.mem_filter.mp hc).2
  have h₁ := T.gross c hc
  have h₂ := T.deleted c hc
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib] at h₂
  unfold fuel
  linarith [mul_lt_mul_of_pos_right hd hw]

theorem Fit.boiler (h : L.Fit) (hf : 0 ≤ f) (hf' : f < 1) :
    ∃ D > 0, D < 1-f ∧ Boiler.{u} h f D D := by
  have o := eventually_mem_set.mpr (Ioo_mem_nhdsGT (by linarith : 0 < (1-f)/2))
  obtain ⟨D,hd,hD⟩ := (o.and (near h hf')).exists
  refine ⟨D, hd.1, by linarith [hd.2], ?_⟩
  intro ι y r U A d δ hr hδ a T i
  obtain ⟨c,hc₁,hc₂,-,hw⟩ := h.occurs (L.slot_mem i.1)
  have hc : c ∈ L.active := Finset.mem_filter.mpr ⟨hc₁,hw⟩
  let B := T.core.filter (·.col = c)
  have hB : B ⊆ A.atSlot (L.slot i.1) := by
    intro b hb
    obtain ⟨hb,e⟩ := Finset.mem_filter.mp hb
    exact Badges.mem_atSlot.mpr ⟨T.sub hb, by rw [Badge.slot, e, hc₂]⟩
  let m b := (r.x b).width * WorkerSet.width (T.keep b)
  have s : fuel L f c < ∑ b ∈ B, m b := column T hc (hδ.trans_lt hd.2)
  obtain ⟨b₀,hb₀,e₀⟩ : ∃ b₀ ∈ T.core, b₀.col = c := by
    obtain ⟨b,hb⟩ : B.Nonempty := by
      by_contra! h'
      rw [h', Finset.sum_empty] at s
      exact not_lt_of_gt (mul_pos (by linarith : 0 < (1-f)/2) hw) s
    exact ⟨b, Finset.mem_filter.mp hb⟩
  change InBand p ((fun j => a.heat h T.keep ⟨i,j⟩) - D • main L)
  rw [heat_eq, ← Finset.sum_sdiff hB, add_sub_assoc]
  refine more ?_ _ ?_
  · have h₁ := T.color b₀ hb₀
    have h₂ := duct_band hr a h b₀ (T.sub hb₀)
    rw [e₀] at h₁ h₂
    have hd₁ := hD _ hc _ (h₁.trans hδ)
    have hd₂ := h₂.smul (sub_pos.mpr s)
    have he : (∑ b ∈ B, m b) • duct L (r.s0.color c) =
        ∑ b ∈ B, m b • duct L (r.s0.color b.col) := by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl (fun b hb => by rw [(Finset.mem_filter.mp hb).2])
    have h' := hd₂.add hd₁
    rw [sub_smul, ← add_sub_assoc, sub_add_cancel, he] at h'
    exact h'
  · intro b hb
    have hb := (Badges.mem_atSlot.mp (Finset.mem_sdiff.mp hb).1).1
    exact (duct_band hr a h b hb).smul
      (mul_pos (r.x b).width_pos (T.warm hf (by linarith [hd.2]) b))

end OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch
