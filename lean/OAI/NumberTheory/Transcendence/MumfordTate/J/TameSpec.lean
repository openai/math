module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.Common
public import OAI.NumberTheory.Transcendence.MumfordTate.J.TameFrob


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Matrix Arith.Local

variable {n : Type} [DecidableEq n] [Fintype n]
variable {K : IntermediateField ℚ ℂ}

def Zp_Cp (p : Nat.Primes) : ℤ_[p] →+* ℂ_[p] :=
  (algebraMap (Qpbar p) _).comp (Zp_Qpbar p)

def galCp (p : Nat.Primes) (g : GQp p) : ℂ_[p] →+* ℂ_[p] :=
  MulSemiringAction.toRingHom _ _ g

def cycCp (p : Nat.Primes) : GQp p →* ℂ_[p]ˣ :=
  (Units.map (Zp_Cp p).toMonoidHom).comp (cyc p)

def Cochar.atCp (p : Nat.Primes) (ι : qbar →+* Qpbar p) (μ : Cochar n qbar) :
    Cochar n ℂ_[p] :=
  (μ.map ι).base ℂ_[p]

def Cochar.red (p : Nat.Primes) (ι : qbar →+* Qpbar p) (μ : Cochar n qbar) :
    Cochar n (kbar p) :=
  (μ.1, reduceGL p (μ.map ι).2)

variable (G : Model n) (μ : Cochar n qbar) (ρ : GK K →* GL n ZHat)
variable (p : Nat.Primes)

def localRepCp : GK K →* GL n ℂ_[p] :=
  (GeneralLinearGroup.map (Zp_Cp p)).comp (localRep ρ p)

/-- Hodge–Tate condition with specified cocharacter, over subgroup `D`. -/
structure HasHT (ι : qbar →+* Qpbar p) (D : Subgroup (GQp p)) : Prop where
  le : D ≤ localGal K ι
  fixed : ∀ g ∈ D, (μ.map ι).map g.toRingHom = μ.map ι
  comparison : ∃ U ∈ G.pts ℂ_[p], ∀ g, ∀ hg : g ∈ D,
    localRepCp ρ p (resK K ι ⟨g, le hg⟩) * GeneralLinearGroup.map (galCp p g) U =
      U * (μ.atCp p ι).hom ((cycCp p g)⁻¹)

/-- Hodge–Tate comparison at every prime after finite extension. -/
def HT : Prop :=
  ∀ p : Nat.Primes, ∀ ι : qbar →+* Qpbar p, ∃ D : Subgroup (GQp p),
    IsOpen (D : Set (GQp p)) ∧ HasHT G μ ρ p ι D

/-- For large primes: Hodge–Tate comparison with full inertia group. -/
def HTLarge : Prop :=
  ∀ ι : qbar →+* Qpbar p, HasHT G μ ρ p ι (inertia p)

def localRedInertia (ι : qbar →+* Qpbar p) : Subgroup (GL n (kbar p)) :=
  (inertiaAt K ι).map (redRep ρ p)


theorem localRedInertia_le (ι : qbar →+* Qpbar p) :
    localRedInertia ρ p ι ≤ S ρ p := by
  rw [← map_globalInertia_redRep]
  exact Subgroup.map_mono (inertiaAt_le p ι)

theorem iSup_localRedInertia :
    (⨆ ι, localRedInertia ρ p ι) = S ρ p := by
  rw [← map_globalInertia_redRep, globalInertia, Subgroup.map_iSup]
  rfl

variable {G}

/-- One tuple (given by its first cocharacter) and its relationship with inertia image `I`. -/
structure TameTuple (c : Cover G) (p : Nat.Primes) (b : ℕ)
    (I : Subgroup (GL n (kbar p))) (ν : Cochar (Fin c.m) (kbar p)) : Prop where
  commute : ν.FrCommute p.val
  period : (ν.fr p.val b).hom = ν.hom
  mem (i x) : (ν.fr p.val i).hom x ∈ c.H.pts (kbar p)
  prod_mem (x) : ν.frProd p.val b x ∈ c.H.pts (kbar p)
  prod_inertia (x) : x ^ p.val ^ b = x → c.q (ν.frProd p.val b x) ∈ I
  generate (s) : s ∈ I → ∃ x, x ^ p.val ^ b = x ∧
    ∃ t ∈ I, s = c.q (ν.frProd p.val b x) * t ∧ ∃ k : ℕ, t ^ p.val ^ k = 1

abbrev tameLevel (n : Type) [Fintype n] : ℕ := (Fintype.card n).factorial


/-- For large primes: at each place a tame tuple in the cover, conjugate
to the reduced lifted cocharacter. -/
structure Tame (c : Cover G) (μ' : Cochar (Fin c.m) qbar)
    (ρ : GK K →* GL n ZHat) (p : Nat.Primes) : Prop where
  le (ι : qbar →+* Qpbar p) : inertia p ≤ localGal K ι
  int (ι : qbar →+* Qpbar p) : IsInt (p := p) (μ'.map ι).2
  tuple (ι : qbar →+* Qpbar p) : ∃ y ∈ c.H.pts (kbar p),
    TameTuple c p (tameLevel n) (localRedInertia ρ p ι) ((μ'.red p ι).conj y)

variable {p} {c : Cover G} {b : ℕ} {I : Subgroup (GL n (kbar p))}
variable {ν : Cochar (Fin c.m) (kbar p)}

theorem TameTuple.prod_fixed (h : TameTuple c p b I ν)
    (x : (kbar p)ˣ) (hx : x ^ p.val ^ b = x) :
    GeneralLinearGroup.map (frobenius _ p.val) (ν.frProd p.val b x) =
      ν.frProd p.val b x :=
  h.commute.frProd_fixed h.period hx

end OAI.NumberTheory.Transcendence.MumfordTate.J
