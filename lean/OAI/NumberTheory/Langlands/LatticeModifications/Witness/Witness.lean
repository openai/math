module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mass
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Witness vectors -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Witness
open AG

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A : Type} [CommRing A]

abbrev Vec (p n : ℕ) (A : Type) [CommRing A] := Fin n → WittVector p A

def mix {ι : Type} [Fintype ι] (v : ι → Vec p n A) (z : ι → A) : Vec p n A :=
  ∑ i, WittVector.teichmuller p (z i) • v i

def map {B : Type} [CommRing B] (φ : A →+* B) (v : Vec p n A) : Vec p n B :=
  WittVector.map φ ∘ v

variable [ZeroCast A p] [PerfectRing A p]

def In (L : Lat p n A) (v : Vec p n A) : Prop :=
  algebraMap (WittVector p A) (Ghost p A) ∘ v ∈ L.sub

def Good {ι : Type} [Fintype ι] (L : Lat p n A) (v : ι → Vec p n A) : Prop :=
  ∀ z, In L (mix v z) → z = 0

variable (p)

class API : Prop where
  exists_vec {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p] {n d : ℕ}
      (L : Lat p n K) (h : L ≤ Lat.std ..) (m : L.mass = -(d:ℤ)) :
    ∃ v : Fin d → Vec p n K, ∀ (F : Type) [Field F] [ZeroCast F p]
      [PerfectRing F p] (φ : K →+* F), Good (L.map φ) (map φ ∘ v)
  root {K : Type} [Field K] [IsAlgClosed K] [ZeroCast K p] [PerfectRing K p] {n d : ℕ}
      (L : Lat p n K) (h : L ≤ Lat.std ..) (m : L.mass = -(d:ℤ))
      {v : Fin d → Vec p n K} (hv : Good L v) (e) : ∃ z, In L (e - mix v z)

end OAI.NumberTheory.Langlands.LatticeModifications.Witness
