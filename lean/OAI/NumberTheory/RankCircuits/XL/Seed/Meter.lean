module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Verse
public import OAI.NumberTheory.RankCircuits.XL.Seed.Skip

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Function Dance NumberField

variable {K : Type} [Field K] [NumberField K]
variable {p : Nat.Primes} {S : Finset Nat.Primes}
local notation "G" => Deck K
local notation "k" => ZMod p

open Gal

lemma pale_k (p : Nat.Primes) : Pale p (ZMod p) :=
  ⟨inferInstance,fun _ ↦ by simp⟩

lemma Pale.prod {A B : Type} [AddCommGroup A] [AddCommGroup B] (a : Pale p A) (b : Pale p B) :
    Pale p (A × B) :=
  have := a.fin
  have := b.fin
  ⟨inferInstance,fun _ ↦ Prod.ext (a.kills _) (b.kills _)⟩

namespace Spy
variable (L : Spy p (Deck K))

lemma rail_size (a : Arch K) :
    (p:ℕ)^3 ≤ Nat.card (sil L ((rails (K := K)).row k)) := by
  have := ((pale_k p).pi (Arch K)).duet.sub (sil L ((rails (K := K)).row k)) |>.fin
  have hit (x : sl p) :
      ∃ f : sil L ((rails (K := K)).row k), ∀ y, f.val y a = flash x y := by
    let d := L.beat.duet ((rails (K := K)).row k)
    let z : sl p →+ Arch K → k :=
      { toFun := fun y b ↦ if b = a then flash x y else 0
        map_zero' := by ext; simp
        map_add' := fun y y' ↦ funext fun _ ↦ by rw [Pi.add_apply,map_add]; split <;> simp }
    refine ⟨⟨_,d.sweep_fixed ⊤ z⟩,fun y ↦ ?_⟩
    let _ := Fintype.ofFinite (⊤ : Subgroup G)
    change d.sweep ⊤ z y a = _
    rw [sweep_apply,AddMonoidHom.finsetSum_apply,Finset.sum_apply,Finset.sum_eq_single 1]
    · rw [Subgroup.coe_one,d.one]
      exact ite_eq_left rfl
    · intro g _ h
      have ne : rails g.val⁻¹ a ≠ a := fun e ↦ h (Subtype.ext
        (inv_eq_one.mp (rails_free ⊤ a _ True.intro e)))
      change (if rails g.val⁻¹ a = a then _ else _) = _
      rw [ite_eq_right ne]
    · simp
  choose f hf using hit
  rw [← card_sl]
  refine Nat.card_le_card_of_injective f (fun x y e ↦ L.flash_inj (DFunLike.ext _ _ ?_))
  intro t
  rw [← hf,← hf,e]

open scoped Matrix

structure Meter (L : Spy p G) (T : Finset Nat.Primes) where
  arch : Arch K
  noon : Rim K
  day : G
  flip : (L.R day).val = !![1,0;0,-1]
  atNoon : rims day noon = noon
  times (v : Rim K) : ∃ g, rims g noon = v
  spot : T → PatchPoint K T
  ring : T → G
  clear (q) : L.Crisp (ring q)
  toll (q) : patches T (ring q) (spot q) = spot q
  reach (v : PatchPoint K T) : ∃ q g, patches T g (spot q) = v
  rims_free (Q : Subgroup G) (h : Nat.card Q = p) (v : Rim K) : rims.Free Q v
  patch_free (Q : Subgroup G) (h : Nat.card Q = p) (v : PatchPoint K T) :
    (patches T).Free Q v

variable {L} {T : Finset Nat.Primes}

namespace Meter
variable (m : Meter L T)

def gauge :
    L.sil (tagline p T) →+ (k × k) × (T → k) where
  toFun f :=
    (( (f.val (hi p)).2 m.noon, (f.val (lo p)).2 m.noon),
      fun q ↦ (f.val (pr (L.R (m.ring q)).val)).1 (m.spot q))
  map_zero' := rfl
  map_add' _ _ := rfl

lemma mono : Injective m.gauge := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have v := duet_still.mp f.2
  have patch (g x q) :
      (f.val (L.beat g x)).1 (patches T g (m.spot q)) =
        (f.val x).1 (m.spot q) := by
    rw [v]
    change (f.val x).1 (patches T g⁻¹ _) = _
    rw [Move.inv_act]
  have rim (g x) :
      (f.val (L.beat g x)).2 (rims g m.noon) =
        (f.val x).2 m.noon := by
    rw [v]
    change (f.val x).2 (rims g⁻¹ _) = _
    rw [Move.inv_act]
  refine Subtype.ext (DFunLike.ext _ _ fun x ↦ ?_)
  change f.val x = 0
  refine Prod.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_)
  · obtain ⟨q,g,rfl⟩ := m.reach w
    let t : sl p →+ k :=
      { toFun := fun y ↦ (f.val y).1 (m.spot q)
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp }
    have c := m.clear q
    have hz := L.dim_probe c.det c.cop c.reg t
      (fun y ↦ by have h := patch (m.ring q) y q; rw [m.toll] at h; exact h)
      (congrFun (congrArg Prod.snd hf) q)
    rw [← L.beat.act_inv g x,patch]
    exact DFunLike.congr_fun hz _
  · obtain ⟨g,rfl⟩ := m.times w
    let t : sl p →+ k :=
      { toFun := fun y ↦ (f.val y).2 m.noon
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp }
    have hd := congrArg Prod.fst hf
    have hz := L.days_probe m.flip t
      (fun y ↦ by have h := rim m.day y; rw [m.atNoon] at h; exact h)
      (congrArg Prod.fst hd) (congrArg Prod.snd hd)
    rw [← L.beat.act_inv g x,rim]
    exact DFunLike.congr_fun hz _

include m in
theorem budget (s : Salvo K S p)
    (dis : Disjoint T S)
    (poem : ∀ b : Breath K S, L.Poem (b.turn 1))
    (dim : L.Dimmed (s.fade T)) :
    Nat.card (L.sil (s.twirl T)) * Nat.card (sl p) ≤ (p:ℕ) ^ (T.card + 2) := by
  have pa := (pale_k p).pi (Arch K)
  have va : Winged p (rails.row k : Dance G _) :=
    fun Q _ ↦ airy_row _ (rails_free Q)
  have pe := ((pale_k p).pi (PatchPoint K T)).prod ((pale_k p).pi (Rim K))
  have we : Winged p (tagline p T : Dance G _) :=
    fun Q h ↦ (airy_row _ (m.patch_free Q h)).prod (airy_row _ (m.rims_free Q h))

  rw [card_sl]
  refine (Nat.mul_le_mul_left _ (L.rail_size m.arch)).trans ?_
  have fee : Nat.card (L.sil (s.twirl T)) * _ = _ :=
    L.verse_balance s.paid_short (s.shelf_short T dis) (s.skip_sync T)
      (s.skip_pair T) pa (va.verse L) pe we (poem _) (poem _) dim
  rw [fee]
  refine (Nat.card_le_card_of_injective _ m.mono).trans_eq ?_
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fun,Nat.card_eq_fintype_card,ZMod.card,
    Nat.card_eq_fintype_card,Fintype.card_coe,pow_add,sq,mul_comm]

end Meter

lemma pale_both (s : Salvo K S p) (dis : Disjoint T S) :
    Pale p (s.Circle T) ∧ Pale p (s.Void T) :=
  have := (s.shelf_short T dis).finite
  (s.skip_pair T).pale

lemma sil_finite (L : Spy p G) (s : Salvo K S p) (dis : Disjoint T S) :
    Finite (L.sil (s.twirl T)) :=
  ((pale_both s dis).1.duet.sub _).fin
