module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Crook
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ordered
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Normal
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Palette

/-! # Scalar factors in rotated scans -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

open Coil Digit

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {q q' : l.Quake} {s t : Bool} {i : S.Leg}


open ClockData

public structure Swatch (p : Nat.Primes) (i : S.Leg) (d e : S.Dial) : Prop where
  color k : e.color k = d.color k - if k.1 = .inl i then logP p else 0
  extra j : e.extra j = d.extra j - if j = .inl i then logP p else 0
  power : e.power = d.power

public lemma swatch {u w : S.clock.Color}
    (hw : ∀ k, w k = u k - if k.1 = .inl i then logP p else 0) (v) :
    Swatch p i (S.dial u v) (S.dial w v) := by
  let r := fun j => -(if j = i then logP p else 0)
  have hr j : S.clock.extend r j = -(if j = .inl i then logP p else 0) := by
    cases j <;> simp [extend,r]
  obtain rfl : w = S.clock.shift r u := funext fun k => by rw [hw,shift_apply,hr]; rfl
  have hc k :
      (S.dial (S.clock.shift r u) v).color k =
        (S.dial u v).color k - if k.1 = .inl i then logP p else 0 := by
    rw [color_eq_variant,variantColor_shift,color_eq_variant,shift_apply,hr]
    rfl
  refine ⟨hc,fun j => ?_,?_⟩
  · rcases v with _|⟨⟨k,b⟩|⟨j',b⟩⟩
    · exact hc (S.clock.onset j)
    · exact hc (S.clock.onset j)
    rw [extra_eq,extra_eq]
    split
    · subst j'; rw [extraTime_shift,hr]; rfl
    · exact hc (S.clock.onset j)
  · rcases v with _|⟨⟨k,b⟩|⟨j',b⟩⟩ <;> rfl

lemma tail_F (z : StringTag p) : tail (Tag.F 1 z).z = ft p 1 (tail z.z) := by
  refine (normal_tag _).unique ⟨?_,?_⟩
  · have h := congrArg (ft p 1) (normal_tag z).lang
    rwa [map_mul,map_div,ft_pTag,show ft p 1 z.z = (Tag.F 1 z).z from z.F_z 1] at h
  rw [ft_val,turn_one,Witt.Frame.red_frob,(normal_tag z).red,map_one]

lemma single_F (z : StringTag p) (r u) :
    single (Tag.F 1 z).z (r-logP p) u = (pTag p).z⁻¹ * single z.z r u := by
  have e : after p (r-logP p) u = -1 + after p r u := by
    simpa [sub_eq_add_neg,add_comm] using after_turn p r u (-1)
  rw [single,single,e,load,tail_F,← ft_add,load,zpow_add]
  rw [show -1 + after p r u + 1 = after p r u by ring,zpow_neg_one,mul_assoc,mul_div_assoc]

  rfl

namespace Swatch

variable {d e : S.Dial} (h : Swatch p i d e) (hs : Rotate i q s q' t)

open Finset

include h

lemma t₁ (j) : e.t₁ j = d.t₁ j - if j = i then logP p else 0 := by
  simp [Dial.t₁,h.color,onset]

lemma t₂ (j) : e.t₂ j = d.t₂ j - if j = i then logP p else 0 := by
  simp [Dial.t₂,h.color]

lemma t₃ (j) : e.t₃ j = d.t₃ j - if j = i then logP p else 0 := by
  simp [Dial.t₃,h.color]

public lemma a₁ (j) : e.a₁ j = d.a₁ j := by
  simp [Dial.a₁,h.color,onset]

public lemma a₂ (j) : e.a₂ j = d.a₂ j := by
  simp [Dial.a₂,h.color]

public lemma auxR (j) : e.auxR j = d.auxR j := by
  simp [Dial.auxR,h.a₁,h.a₂,Dial.extraR,h.power,h.extra]

public lemma mainR : e.mainR = d.mainR - d.total i * logP p := by
  simp only [Dial.mainR,h.t₁,h.t₂,h.t₃,sub_sub_sub_cancel_right,
    Dial.extraR,h.power,h.extra,Sum.inl.injEq]
  rw [add_sub_right_comm (∑ _, _),add_left_inj,eq_sub_iff_add_eq, ← eq_sub_iff_add_eq',← sum_sub_distrib,
    sum_eq_single i]
  · simp [Dial.total]
    ring
  · intro j _ hj
    simp [hj]
  · simp

include hs

omit h in
lemma down (j) : (q'.shape.step j).down = (q.shape.step j).down := by
  by_cases hj : j = i
  · subst j; rw [hs.shape.step_i]; rfl
  rw [hs.shape.step_leg _ hj]

omit h in
lemma charge (j) : (q'.shape.step j).charge = (q.shape.step j).charge := by
  by_cases hj : j = i
  · subst j; rw [hs.shape.step_i]; rfl
  rw [hs.shape.step_leg _ hj]


public lemma bias :
    e.bias q'.shape.step = d.bias q.shape.step - (q.shape.step i).charge * logP p := by
  simp only [Dial.bias,h.t₁,charge hs,mul_sub,sum_sub_distrib,mul_ite,mul_zero]
  simp

public lemma std (j) :
    e.std q'.shape.step j = d.std q.shape.step j - if j = i then logP p else 0 := by
  simp only [Dial.std,h.t₁,h.t₃,down hs]
  split <;> rfl

public lemma dual (j) :
    e.dual q'.shape.step j = d.dual q.shape.step j - if j = i then logP p else 0 := by
  simp only [Dial.dual,h.t₁,h.t₃,down hs]
  split <;> rfl

lemma corner (j u) :
    leg e j (q'.tag (.inl j)).z u =
      (if j = i then ((pTag p).z⁻¹) ^ d.total i else 1) *
        leg d j (q.tag (.inl j)).z u := by
  by_cases hj : j = i
  · subst j
    simp only [leg, hs.tag_i, h.t₂,h.t₃, Coil.extra,h.extra,h.power,
      ↓reduceIte, single_F, Dial.total,mul_pow,pow_add,pow_two]
    rw [mul_mul_mul_comm _ _ _ (single ..),mul_mul_mul_comm _ _ (_ ^ d.power _) (_ ^ _)]
  simp [leg, hs.tag_leg _ hj, h.t₂,h.t₃, hj, Coil.extra,h.extra,h.power]


variable (x : q.Site s) (y : q'.Site t)

public lemma coil (u) :
    main e y.plate.z u = ((pTag p).z⁻¹)^d.total i * main d x.plate.z u := by
  change ∏ j, leg e j (q'.tag _).z u =
    _ * ∏ j, leg d j (q.tag _).z u
  simp only [h.corner hs,prod_mul_distrib]
  simp

public lemma aux (j u) :
    Coil.aux e y.plate.z j u = Coil.aux d x.plate.z j u := by
  have hh : y.plate.z (.inr j) = x.plate.z (.inr j) := congrArg Tag.z (hs.tag_aux j)
  simp [Coil.aux,h.a₂,hh, Coil.extra,h.extra,h.power]

end Swatch
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake
