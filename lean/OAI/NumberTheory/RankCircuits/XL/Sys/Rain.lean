module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Vapor
public import OAI.NumberTheory.RankCircuits.XL.GK.Envelope
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Spec
import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Tributary

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology
open Analytic

/-- Kummer capacity and local constraints give a Sea. -/
theorem rain [Chebot] [Germs] [Sparks] [GK.Envelope] [Fiber.Spec] : Sea := by
  classical
  constructor
  intro p b
  obtain ⟨s,eq⟩ := b.vapor_eq
  apply salt_buoyant s
  let := s.action
  let := s.adelic
  let : SMulCommClass GA GQ b.H := .symm _ _ _
  have map := b.vapor_bridge
  constructor
  · intro q h
    obtain ⟨n,c⟩ := Fiber.Spec.holds p q h.symm
    exact ⟨n,c.submodule b.vapor map.shift eq vapor_torsion map.injective map.image⟩
  · intro U hU B hB hBp
    obtain ⟨C,bound⟩ := GK.Envelope.bound p U hU B hB 0
    refine ⟨C,?_⟩
    intro m T good
    have hN : 3 ≤ B*p.val^m := by
      have bp := Nat.le_of_dvd (Nat.pos_of_ne_zero hB) hBp
      have odd := b.anchor.three_le
      exact le_trans (by omega : 3 ≤ B) (Nat.le_mul_of_pos_right B (pow_pos p.property.pos _))
    rw [← Finset.card_image_of_injective T map.injective]
    apply bound m b.seed.trFr
    intro _ hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨z,f,g,e⟩ := good x hx
    constructor
    · rw [← map_nsmul, z, map_zero]
    · exact x.centered.map _ map.shift
    · exact f.map _ map.shift
    · intro σ hσ
      rw [← eq, g σ hσ]
    · exact b.vapor_at hN f
    · intro q _ hq
      rw [← map_Hec _ _ map.shift, e q (fun h => hq (dvd_mul_of_dvd_left h _)), map_smul]
