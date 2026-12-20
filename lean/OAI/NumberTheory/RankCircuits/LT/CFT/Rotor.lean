module

public import OAI.NumberTheory.RankCircuits.LT.Base.Rift
public import OAI.NumberTheory.RankCircuits.XL.Seed.Nest

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L]
    (t : Flight K L)

def motor : Deck L := { t.σ with commutes' := fun _ => by simp }
lemma motor_apply (x : L) : motor t x = t.job x := by rfl

lemma motor_pow (j : ℕ) : asHom (motor t ^ j) = t.deck j := by
  induction j with
  | zero => rw [pow_zero, t.deck_zero]; rfl
  | succ j ih => rw [pow_succ,t.deck_add,t.deck_one,←ih]; rfl

lemma motor_order : orderOf (motor t) = t.d := by
  have : Fact t.d.Prime := ⟨t.prime⟩
  refine orderOf_eq_prime (AlgEquiv.ext fun x => ?_) (fun e => ?_)
  · change asHom _ x = _
    rw [motor_pow,t.deck_d]; rfl
  · have a : t.σ = 1 := RingEquiv.ext (fun x => congrArg (fun g : Deck L => g x) e)
    exact t.prime.ne_one (by rw [← t.order, a, orderOf_one])

@[expose] def rotor := Subgroup.zpowers (motor t)
lemma motor_mem : motor t ∈ rotor t := Subgroup.mem_zpowers _
lemma rotor_card : Nat.card (rotor t) = t.d := (Nat.card_zpowers _).trans (motor_order t)

@[expose] def turn (j : ℕ) : rotor t := ⟨_, pow_mem (motor_mem t) j⟩
lemma turn_bijective : Function.Bijective (fun j : Fin t.d => turn t j.val) := by
  let := Fintype.ofFinite (rotor t)
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun i j h => Fin.ext ?_, by rw [Fintype.card_fin,Fintype.card_eq_nat_card,rotor_card]⟩
  have e : motor t ^ i.val = motor t ^ j.val := congrArg Subtype.val h
  rwa [pow_inj_mod,motor_order,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at e

lemma motor_rep {g} (h : g ∈ rotor t) : ∃ j : ℕ, motor t ^ j = g := by
  obtain ⟨j,e⟩ := (turn_bijective t).surjective ⟨g,h⟩
  exact ⟨j.val,congrArg Subtype.val e⟩

lemma rotor_cover : Cover t.i (rotor t) where
  fix g hg x := by
    obtain ⟨j,rfl⟩ := motor_rep t hg
    change asHom _ _ = _
    rw [motor_pow,t.deck_i]
  trans h := by
    obtain ⟨j, _, e⟩ := t.comp_trans h
    refine ⟨_, (rotor t).inv_mem (pow_mem (motor_mem t) j), ?_⟩
    rw [rig_inv,motor_pow,e]

/-- Restriction to the flight. -/
lemma report (b : Emb L) {G : Type*} [Group G] (π : G →* GQ)
    (h : ∀ g, π g ∈ (b.comp t.i).den) :
    ∃ q : G →* rotor t, ∀ g, q g = 1 ↔ π g ∈ b.den := by
  choose f m r using fun g => ((b.cover_iff ..).mp (rotor_cover t) _).mp (h g)
  let q : G →* rotor t :=
    { toFun := fun g => ⟨_, m g⟩
      map_one' := Subtype.ext ((r _).unique (by rw [map_one]; exact .one))
      map_mul' := fun g k => Subtype.ext ((r _).unique (by rw [map_mul]; exact (r g).mul (r k))) }
  exact ⟨q,fun g => Subtype.ext_iff.trans (r g).ker⟩
