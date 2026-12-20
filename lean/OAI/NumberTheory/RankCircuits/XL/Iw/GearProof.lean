module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Gear
public import OAI.NumberTheory.RankCircuits.XL.Iw.Breeze
public import OAI.NumberTheory.RankCircuits.XL.Iw.Flare
public import OAI.NumberTheory.RankCircuits.XL.Iw.Slope

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

theorem gear : Gear where
  cool hp s := s.cool hp
  roll hp s holds tor h := by
    obtain ⟨C, bound⟩ := h
    obtain ⟨t, thin⟩ := s.thin hp holds tor C bound
    exact thin.roll
  amplify hp s h holds sa cf xm hx ne t budget :=
    (sa.loft hp s h holds).fire.flare (h.grade s hp) holds cf xm hx ne t _
      (by simp; omega) budget

end OAI.NumberTheory.RankCircuits.XL.Iw
