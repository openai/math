/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Standard
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Depth
public meta import OAI.Internal.ProofLocalInstance

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

structure Atlas (k₀ : StationField) (p : Nat.Primes) (n : ℕ) (b : ℝ) where
  g : Mesh p
  J : ℤ
  window : b ≤ rho p J
  P (v : FinEmb k₀.K p) : WPrism v J
  fine : g.err ≤ Real.exp (-n)
  tiny (v) : (P v).μ ≤ Real.exp (-n)


variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

instance [PrismAPI] : Nonempty (Atlas k₀ p n b) := by
  have pos := Real.exp_pos (-n)
  obtain ⟨g,hg⟩ := Mesh.fine p pos
  obtain ⟨J,hJ⟩ := rho_high p b
  choose P h using fun v : FinEmb k₀.K p => PrismAPI.fine v J _ pos
  exact ⟨⟨g,J,hJ,P,hg,fun v => (h v).le⟩⟩

def k (_A : Atlas k₀ p n b) := ⌈b^2*n/ell p⌉₊

structure Chip where
  v : FinEmb k₀.K p
  i : A.g.Tile

namespace Chip
variable {A} (c : A.Chip)

abbrev P := A.P c.v
abbrev cell := A.g.cell c.i
def beat := A.g.depth c.P (b/4*n) c.i
def D : c.P.Pane := ⟨A.k,8*c.beat⟩

lemma fits : c.cell.b * (2*b*n) ≤ c.D.d * c.P.μ := by
  simp only [D,Nat.cast_mul,Nat.cast_ofNat,beat]
  linarith [A.g.depth_fit c.P (b/4*n) c.i]

end Chip

def scanner (v) {S} (E : Spectrum.Frame S) : Scanner A.g (A.P v) S where
  E := E
  k := A.k
  d i := (⟨v,i⟩ : A.Chip).D.d

lemma fits (v) {S} (E : Spectrum.Frame S) : (A.scanner v E).Fits (2*b*n) :=
  fun i => (⟨v,i⟩ : A.Chip).fits

end Atlas

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

@[internal] def atlases := ★[k := z.k, n := z.n,b := z.bar](∀ p, Atlas k p n b)

def maps : z.atlases := ★(fun _ => Classical.ofNonempty)

@[internal] def platesOf (p : HPrime) := ★[k := z.k,n := z.n,b := z.bar](Atlas k p n b)

@[internal] def atlas (p : HPrime) : z.platesOf p := ★[As := z.maps](As p)

@[internal] def chip (p : HPrime) := ★[A := z.atlas p](A.Chip)

end Params

/-- Like zstd, assumes `z` and `p`. Also names a₀ : Atlas, bar := z.bar. -/
scoped syntax &"astd" (" with" (ppSpace colGt ident)+)? : tactic

open Lean in
macro_rules
| `(tactic| astd $[with $hs:ident*]?) => do
    let i := mkIdent ∘ Name.mkSimple
    let z := i "z"
    `(tactic|
      (std_named [$(i "fld") := ($z).k, $(i "kit") := ($z).kit, $(i "L") := ($z).L,
        $(i "n") := ($z).n, $(i "hn") := ($z).n_pos, $(i "bar") := ($z).bar,
        hl := ($z).complex, hf := ($z).finite, he := ($z).nonempty,
        $(i "maps") := ($z).maps,
        $(i "a₀") := ($z).atlas $(i "p")] $[with $hs*]?
       proof_local_instance := hl
       proof_local_instance := hf
       proof_local_instance := Fintype.ofFinite $(i "L")
       proof_local_instance := he))

end OAI.NumberTheory.RankCircuits.Square
