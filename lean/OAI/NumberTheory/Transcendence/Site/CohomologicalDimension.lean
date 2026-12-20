module

public import OAI.NumberTheory.Transcendence.Geo.Topos.AbCohom

/-! # Cohomological dimension and stabilization -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

open Function

universe u v

def AbSh.Inverts {S : Site} (A : AbSh S) (N : ℕ → Prop) : Prop :=
  ∀ p n, N n → Bijective (n • · : A.stalk p → A.stalk p)

def CxSh.Inverts {S : Site} (A : CxSh S) (N : ℕ → Prop) : Prop :=
  ∀ i, (A.term i).Inverts N

def Site.CD (S : Site.{u}) (N : ℕ → Prop) (c : ℕ) : Prop :=
  ∀ A : AbSh.{u,v} S, A.Inverts N → ∀ i : ℤ, c < i → Subsingleton (A.H i)

class CDStability : Prop where
  bijective {S : Site.{1}} {N : ℕ → Prop} {c : ℕ} (cd : S.CD.{1,1} N c)
    {X Y : CxSh.{1,0} S} (hx : X.Inverts N) (hy : Y.Inverts N)
    (f : X.Hom Y) (b : ℤ)
    (hf : ∀ p i, b ≤ i → Bijective ((f.app p).H i))
    (i : ℤ) (hi : b + c + 1 ≤ i) : Bijective (f.rg.H i)

end OAI.NumberTheory.Transcendence
