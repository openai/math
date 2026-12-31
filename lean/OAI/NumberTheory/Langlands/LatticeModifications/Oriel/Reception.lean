module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AmberFlare
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Income
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTProgram.State
public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Spec
public import OAI.NumberTheory.Langlands.LatticeModifications.BP.Credit
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Gap
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Invitation
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Brilliance
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.TraceBill

/-!
# Receiving the trace

Width formula interface. The plaque relation allows choices of torches;
the bounty is fixed. Geometry through the flare, trace, width dial;
`σ` is a normalization factor on trace amounts.

`Reception`: era, illumination and wage assumptions.
`ReceptionAPI`: the center trace theorem at an ordinary seed under reception
assumptions and geometry (amber, chamber WT state and moment formula).
Further callers will establish these assumptions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open Lab Wall AG AG.Space
open Supply PIT Emission XP
open scoped Ac


variable {R : Wall.Roster} {S : Wall.Shape R} (j : S.Flare)
  {A : Ordnance S} {F : Face} {d : Wall.Dial S F}
  (k : j.Seal A.D)
  (ν : A.D.Trace) (σ : ℝ) (N : Set A.D.Stone)
  [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} (a : ℚ) {m : T.Records}
  (b : x.Buttons) (s : ℕ → ℕ)
  (admitTorch : Set A.D.Stone → Narrow x → Prop)
  {c : Seal.Mode}
  (p : (A.alcove d).Bounty (x.venue U c F m))

/-- Divided-power factor including sign and normalization. -/
def ribbon (y : ℚ) : ℝ :=
  -σ * ((y : ℝ) ^ j.m / j.m.factorial)

/-- Width version of the leading moment property. -/
def Resonant (d : Wall.Dial S F) :=
  ∀ (l : S.Panel → F → ℝ), d.Lifts l →
    ∀ (P : MvPolynomial F ℂ) (u : S.Panel → ℝ) (g : ℂ) (y : ℝ),
    (∀ q : F → ℝ, MvPolynomial.eval (rc q) P = g * j.form.R (u + d.width q) y) →
    j.seer.width l P = g * ((y:ℂ)^j.m / j.m.factorial) * j.scale

/-- Fare form at a width. -/
def rateCard {D : Wall.Setting R} (ν : D.Trace) (σ : ℝ)
    (d : Wall.Dial S F) (M : Set D.Stone) (u : Qty) (y : ℚ) : ℝ :=
  σ * ν.amount M * j.form.R (d.width (qr (F.pack u))) y

/-- A coin under N. -/
abbrev guest {D : Wall.Setting R} (N M : Set D.Stone) :=
  D.Coin M ∧ M ⊆ N

/-- Adequate wage credit on a plaque for tracing: any anthem issuing
a scaled seer formula against a plaque coupon spends the corresponding
scaled bare width charge exactly up to no-writer credit. -/
def Indemnity (M : Set A.D.Stone) (t : Narrow x) :=
  ∀ (l : S.Panel → F → ℝ), d.Lifts l →
    ∀ (s : A.Anthem d F.cone.unit j.m) (r : ℚ),
      (∀ n, j.Prices k n M (s.award n).X (s.award n).fee) →
      (∀ n, (s.award n).Report j.seer l False r) →
      ∃ z K, BP.Credit c (railPath F) (t.gadget U F a m z) none K
        (fun Z => s.inspect (p.stamp Z) - r * j.seer.width l ((x.venue U c F m).P.χ Z))

structure Reception : Prop where
  usable : A.Usable
  epoch : Nonempty A.Epoch
  dial : d.Valid
  lift : ∃ l, d.Lifts l
  coin : A.D.Coin N
  mode : c.up
  pays : ∃ K, p.Pays K

  find {M} : guest N M → ∃ t, admitTorch M t
  backed {M t} : guest N M → admitTorch M t → t.Backed U F a m b s
  split {M M' t v q} : guest N M → guest N M' → Disjoint M M' →
    admitTorch M t → admitTorch M' v → admitTorch (M ∪ M') q →
    ∀ u y, Live F a u y → Cloven t v q U F m u y
  lit {M t} : guest N M → admitTorch M t →
    ∃ fare n, XP.Brilliance t U F a m n fare ∧
      ∀ u y, Live F a u y → fare u y = rateCard j ν σ d M u y
  safe {M t} : guest N M → admitTorch M t → Indemnity j k a p M t

class ReceptionAPI : Prop where
  trace
      {R : Wall.Roster} {S : Wall.Shape R} {j : S.Flare}
      {A : Ordnance S} {F : Face} {d : Wall.Dial S F}
      {k : j.Seal A.D}
      {ν : A.D.Trace} {σ : ℝ} {N : Set A.D.Stone}
      [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {x : Years K T} {U : UFrame I} {a : ℚ} {m : T.Records}
      {b : x.Buttons} {s : ℕ → ℕ}
      {admitTorch : Set A.D.Stone → Narrow x → Prop}
      {c : Seal.Mode}
      {p : (A.alcove d).Bounty (x.venue U c F m)}
      [ChowBM R.k] [Biv (AG.Space R.k)] [Good (pt R.k)]
      [Orientation R.k]
      [MarkActionLaws R.p R.k R.n R.E]
      [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]
      [WTProgram R]
      (amb : j.Amber) (res : Resonant j d)
      (h : Reception j k ν σ N a b s admitTorch p)
      (bal : A.D.Balanced ν)
      {e} (he : e ≤ j.base.profile.dim)
      (state : WTProgram.State A d j.base.i j.m e)
      {t} (mem : admitTorch N t)
      {w : (x.scene U F m).seed.Obj} (ord : Ordinary w)
      {y : ℚ} (hy : 0 ≤ y)
      (α : MarkCH A.D.wtRep j.base.profile.word) :
    gap x U b s c F m w (brow t m y) (p.income j.base.i j.m e α) =
      ribbon j σ y * ν.mean bal N
        (MarkCH.echo A.D.wtRep
          (MarkCH.act A.D.wtRep (Corr.transpose (j.made (j.base.profile.dim - e))) α))

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel

