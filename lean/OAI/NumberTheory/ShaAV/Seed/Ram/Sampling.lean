module

public import OAI.NumberTheory.ShaAV.Twist.Field
public import OAI.NumberTheory.ShaFiniteness.Seed.Often
public import OAI.NumberTheory.ShaFiniteness.Pad.Iso
public import OAI.NumberTheory.ShaFiniteness.Pad.API
import OAI.NumberTheory.ShaFiniteness.Pad.Global
import OAI.NumberTheory.ShaAV.Seed.Auxiliary.Pads

/-!
# Sampling orbit points and transporting local differents

For the passage from orbit frequency to embedding frequency compare
`ShaFiniteness.Seed.Harvest`.
-/

public section

namespace SAV.Action

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Seed

attribute [local instance] pads

variable {F K : Amb} {α : Type*} (A : Action F α) {x : α} {p : Nat.Primes}

variable [NumberField F]

private lemma field_act_le (hx : A.Smooth x) (g : fixer F) (hg : Fixes g.val K) :
    A.field K (A.act g x) ≤ (A.field K x).map g.val.toRingHom.toRatAlgHom :=
  ((hx.defined_field K).act g).field_le
    (fun z hz => ⟨z, A.base_le_field K x hz, (show Fixes g.val F from g.property) z hz⟩)
    (fun z hz => ⟨z, A.le_field K x hz, hg z hz⟩)

lemma Smooth.field_act {A : Action F α} (hx : A.Smooth x) (g : fixer F) (hg : Fixes g.val K) :
    A.field K (A.act g x) = (A.field K x).map g.val.toRingHom.toRatAlgHom := by
  refine le_antisymm (A.field_act_le hx g hg) ?_
  rintro _ ⟨z, hz, rfl⟩
  have h := A.field_act_le (hx.act g) g⁻¹ hg.inv
  rw [act_inv_act] at h
  obtain ⟨w, hw, he⟩ := h hz
  change g.val.symm w = z at he
  change g.val z ∈ _
  rwa [← he, g.val.apply_symm_apply]

variable [NumberField K]

private lemma diff_transport {L : Amb} [NumberField L] {g : AutC} {e d : Pad p}
    (hi : PadIso e d g) (he : L = K.map g.toRingHom.toRatAlgHom) :
    localDiff L d = localDiff K e := by
  subst L
  exact Auxiliary.localDiff_transport K hi


lemma exists_rep_localDiff (hK : F ≤ K) (hx : A.Smooth x)
    [NumberField (A.field K x)] (e : Pad p) :
    ∃ (d : Pad p) (y : α) (_ : NumberField (A.field K y)),
      IsRep K d ∧ y ∈ A.orbit K x ∧
      localDiff (A.field K y) d = localDiff (A.field K x) e ∧
      localDiff K d = localDiff K e := by
  obtain ⟨d, hd, g, hg, hi⟩ := toRep K e
  let t : fixer F := ⟨g, hg.mono hK⟩
  have := (hx.act t).numberField_field K
  exact ⟨d, A.act t x, this, hd, ⟨t, hg, rfl⟩,
    diff_transport hi (hx.field_act t hg), diff_transport hi hg.map_eq.symm⟩

lemma unram_of_rep (hK : F ≤ K) (hx : A.Smooth x)
    [NumberField (A.field K x)] (hunram : Unram K p)
    (hall : ∀ e : Pad p, IsRep K e → ∀ y ∈ A.orbit K x,
      ∀ g : fixer F, g.val ∈ inertia e → A.act g y = y) :
    Unram (A.field K x) p := by
  refine Pads.unram_iff.mpr fun e => ?_
  obtain ⟨d, y, _, hd, hy, he, _⟩ := A.exists_rep_localDiff hK hx e
  have hsm : A.Smooth y := by
    obtain ⟨g, _, rfl⟩ := hy
    exact hx.act g
  rw [← he]
  refine Pads.localDiff_eq.mpr fun g hg => ?_
  have hu := Pads.unram_iff_inertia.mp hunram d g hg
  exact (hsm.fixes_field_iff ⟨g, hu.mono hK⟩).mpr ⟨hu, hall d hd y hy _ hg⟩

/-- A frequency bound on orbit points for each representative implies
a frequency bound under embeddings of the field of the point itself. -/
lemma often (hK : F ≤ K) (hx : A.Smooth x)
    [NumberField (A.field K x)] (P : Pad p → α → Prop) {r : ℝ}
    (htransport : ∀ e d (g : fixer F), Fixes g.val K → PadIso e d g.val →
      ∀ y, P e y → P d (A.act g y))
    (hfreq : ∀ e, IsRep K e → r * (A.orbit K x).ncard ≤
      ({y ∈ A.orbit K x | P e y}).ncard) :
    Often (A.field K x) r (fun e => P e x) := by
  classical
  letI := (hx.finite_orbit K).fintype
  haveI : Nonempty (A.orbit K x) := ⟨⟨x, A.self_mem_orbit K x⟩⟩
  -- Pull back successful points across a Galois element.
  have back (e : Pad p) (g : fixer F) (hg : Fixes g.val K)
      (y : α) (hy : P e (A.act g y)) : P (g.val.trans e) y := by
    have hi : PadIso (g.val.trans e) e g.val := fun _ => rfl
    have := htransport _ _ g⁻¹ hg.inv hi.inv _ hy
    rwa [act_inv_act] at this
  choose σ hσ hσ' using fun y : A.orbit K x => A.mem_orbit.mp y.property
  refine often_cover ?_ (fun y => (σ y).val) ?_
  · intro e g hg he
    have h := hg.mono (A.le_field K x)
    let t : fixer F := ⟨g, h.mono hK⟩
    apply back e t h x
    rwa [hx.defined_field K t hg]
  intro e
  obtain ⟨d, hd, g, hg, hi⟩ := toRep K e
  let t : fixer F := ⟨g, hg.mono hK⟩
  -- Inject the successful orbit points for d into those for e.
  let S := {y ∈ A.orbit K x | P d y}
  letI := ((hx.finite_orbit K).subset (show S ⊆ _ from fun _ h => h.1)).fintype
  let j : S ↪ A.orbit K x := {
    toFun y := ⟨A.act t⁻¹ y, A.act_mem_orbit _ hg.inv y.property.1⟩
    inj' _ _ h := Subtype.ext (A.act_injective t⁻¹ (congrArg Subtype.val h)) }
  refine ⟨Finset.univ.map j, ?_, fun y hy => ?_⟩
  · rw [Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact hfreq d hd
  · apply back _ _ (hσ y)
    rw [hσ']
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hy
    exact htransport _ _ t⁻¹ hg.inv hi.inv _ z.property.2

end SAV.Action
