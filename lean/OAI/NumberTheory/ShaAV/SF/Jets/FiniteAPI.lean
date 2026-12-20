module

public import OAI.NumberTheory.ShaAV.SF.Jets.ArchKit
public import OAI.NumberTheory.ShaAV.SF.Jets.Press
public import OAI.NumberTheory.ShaFiniteness.Jets.Stamp
public import OAI.NumberTheory.ShaFiniteness.Jets.PairTrack
public import OAI.NumberTheory.ShaFiniteness.Jets.RamTrack

/-!
# Finite-stage transfer hypotheses

Interface to the geometric construction. There are independent families at
each grid level `d ∣ u.D`. The geometry supplies unpadded packets and
forward transfer matrices: shifts are sites plus formal paths; entries are
power series in the probe variable. No denominators are cleared here.

The hypotheses include gauge/pair records at finite places, rank-cost
comparisons for ordinary probe shifts and exact filtered overlap for
the Fekete packet, and displacement localization for two test types.
All asymptotics here refer to standard packet-scale lengths `j → ∞`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.Raw

open OAI.NumberTheory.RankCircuits EC Filter Classical

section
variable {I J : Type}

/-- A finite matrix's coefficient field. -/
def Based (K : Amb) (M : Matrix I I ℂ) : Prop :=
  ∀ x y, M x y ∈ K

/-- Joint logarithmic height bound. -/
def Cost (M : Matrix I J ℂ) (c : ℝ) : Prop :=
  ∃ f : World → ℝ, WFinite f ∧ (∀ w, 0 ≤ f w) ∧ asum f ≤ c ∧
    ∀ w x y, w.v (M x y) ≤ Real.exp (f w)

/-- Series growth, log-linear in probe degree and packet scale. -/
def SeriesCost (j : ℕ) (M : Matrix I J (PowerSeries ℂ)) (c : ℝ) : Prop :=
  ∃ f : World → ℝ, WFinite f ∧ (∀ w, 0 ≤ f w) ∧ asum f ≤ c ∧
    ∀ w x y (n : ℕ), w.v (PowerSeries.coeff n (M x y)) ≤ Real.exp ((j + (n : ℝ)) * f w)

/-- Series growth with specified slope function (for clearing denominators). -/
def SlopedCost (j : ℕ) (slope : World → ℝ) (M : Matrix I J (PowerSeries ℂ)) (c : ℝ) : Prop :=
  WFinite slope ∧ (∀ w, 0 ≤ slope w) ∧
  ∃ f : World → ℝ, WFinite f ∧ (∀ w, 0 ≤ f w) ∧ asum f + asum slope ≤ c ∧
    ∀ w x y (n : ℕ), w.v (PowerSeries.coeff n (M x y)) ≤ Real.exp (j * f w + n * slope w)

/-- Joint record of a power-series matrix at each finite probe length. -/
def Records (K : Amb) {p : Nat.Primes} (e : ℂ ≃+* Cp p)
    {T : Type} (Y : T → Polynomial ℂ) (M : T → Matrix I I (PowerSeries ℂ)) : Prop :=
  ∀ k x y, Record K e Y (fun t ↦ Jet.psCut k (M t x y))

/-- Coordinates supporting local automorphisms, including the determinant condition. -/
structure LocalGL [Fintype I] [DecidableEq I] {p : Nat.Primes} (e : ℂ ≃+* Cp p)
    (M : Matrix I I ℂ) : Prop where
  entry : ∀ x y, ‖e (M x y)‖ ≤ 1
  det : ‖e M.det‖ = 1

end

/-- A slot-index flag is chosen when replicating. The weight conditions
record how the index level will behave under a weighted order drop. A
degree-zero move costs nothing because the filtered comparison uses
an operator with unchanged center matrix in probe degree zero. -/
def FitsPad (g j : ℕ) {I : Type} [Fintype I]
    (wt : I → ℝ) (edge : ℝ) (fek : Prop) (ε : ℝ) : Prop :=
  ∃ n : ℕ, (1 - ε) * Fintype.card (PadV g j) ≤ (n : ℝ) * Fintype.card I ∧
    ∃ f : Fin n × I ↪ PadV g j, fek →
      (∀ s x y (m : ℕ), 0 < m → wt y ≤ wt x + m →
        (f (s, y)).2.val ≤ (f (s, x)).2.val + m) ∧
      (∀ s x (m : ℕ), edge ≤ wt x + m → j ≤ (f (s, x)).2.val + m)

/-- Packet slots at a particular scale. The family can choose the type
itself as well as the weights. -/
structure Shape where
  I : Type
  [ft : Fintype I]
  [dec : DecidableEq I]
  wt : I → ℝ
  edge : ℝ

attribute [instance] Shape.ft Shape.dec

variable {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]

/-- Packet-independent data: the possible targets include torsion
endpoints and the sites of *all* switches, and a fixed set of paths
is available at them. Only sites for terms at this level need be included. -/
structure Domain (A : ArenaV u K) (d : ℕ) where
  Site : A.Zone → Prop
  tor : u.Γ → A.Zone
  tor_zero : tor 0 = 0
  site_tor : ∀ t, Site (tor t)
  site_z : ∀ {M : Type} (S : SwitchV A M) i, u.lvl i = d → ∀ σ, Site (S.z i σ)
  Path : Type
  still : Path
  axis : Fin u.dim → Path

variable {A : ArenaV u K} {d : ℕ} [NeZero d] {D : Domain A d}

abbrev Slot (u : ParamV) (d : ℕ) (I : Type) := u.Grid d × I
abbrev Spur (u : ParamV) (d : ℕ) (I : Type) (k : ℕ) := Slot u d I × Fin k

/-- Raw matrices of a fixed size, over all arcs at once.
`center` is the probe-degree zero part. -/
structure Pack (D : Domain A d) (shape : Shape) where
  eval : A.Zone → D.Path → Matrix (Slot u d shape.I) (Slot u d shape.I) (PowerSeries ℂ)
  center : A.Zone → Matrix (Slot u d shape.I) (Slot u d shape.I) ℂ

variable {s : Shape}

def Pack.forward (P : Pack D s) (z : A.Zone) (a : D.Path) (k : ℕ) :
    Matrix (Spur u d s.I k) (Spur u d s.I k) ℂ :=
  Jet.press k (P.eval z a)

/-- The allowed center price per unit packet scale. -/
def charge (u : ParamV) : u.Index → ℝ
  | none => u.X ^ 33
  | some _ => u.D ^ 2 / u.P ^ (Param.C + 200 * Param.A)

/-- Basic correctness and costs uniform across sites.
The center matrix at zero is *exact*. -/
structure Static (j : ℕ) (P : Pack D s) : Prop where
  based : ∀ z, D.Site z → ∀ a x y n, PowerSeries.coeff n (P.eval z a x y) ∈ K
  center : ∀ z, D.Site z → ∀ a x y,
    PowerSeries.constantCoeff (P.eval z a x y) = P.center z x y
  still : ∀ z, D.Site z → ∀ x y, P.eval z D.still x y = PowerSeries.C (P.center z x y)
  identity : P.center 0 = 1
  gl : ∀ z, D.Site z → ∀ q, q = A.p ∨ A.Hot q →
    ∀ e : ℂ ≃+* Cp q, LocalGL e (P.center z)
  price : ∀ {M : Type} (S : SwitchV A M) i, u.lvl i = d →
    ∀ σ, Cost (P.center (S.z i σ)) (j * charge u i)

/-- Off-block localization modulo a low-rank matrix plus exponentially
small error. Input amplifications are permitted to reflect the place's
actual coefficient growth bound. -/
def Localized (A : ArenaV u K) {ι : Type} [Fintype ι]
    (j : ℕ) (rev : ι → ℕ) (point : ι → u.Grid d)
    (t : Xtor u.dim) (ε τ R : ℝ) (M : Matrix ι ι ℂ) : Prop :=
  ∀ v : Arch K, ∃ e : AutC, (∀ x : K, e x = v x) ∧
    ∀ a : ℝ, 0 ≤ a →
    (∀ x y, ‖e (M x y)‖ ≤ Real.exp (((j : ℝ) + rev y - rev x) * a)) →
    ∃ src dst : u.Grid d → u.Grid u.D,
      (t = 0 → src = dst) ∧
      (∀ g : u.Grid d, dist (A.lens v g.val) (src g).val ≤ R) ∧
      (∀ g : u.Grid d, dist (A.lens v (g.val + t)) (dst g).val ≤ R) ∧
      ∃ F : Matrix ι ι ℂ,
        (F.rank : ℝ) ≤ ε * Fintype.card ι ∧
          ∀ x y, ‖(if dst (point x) = src (point y) then 0 else e (M x y)) - F x y‖ ≤
            Real.exp (((j : ℝ) + rev y - rev x) * a - τ)

structure TestLoc (j : ℕ) (P : Pack D s) (factor : ℝ) : Prop where
  tor : d < u.D → ∀ t, Localized A j (fun _ ↦ 0) Prod.fst (A.iso t).val
    (factor / u.L^30) (j * u.L ^ 3505) (u.L^2000 / d) (P.center (D.tor t))
  formal : d = u.D → ∀ e (k : ℕ), (k : ℝ) ≤ formalTauV u j →
    Localized A j (fun x : Spur u d s.I k ↦ x.2.val) (fun x ↦ x.1.1) 0
      (factor / u.P ^ (160 * Param.A)) (formalTauV u j * u.L^5)
      (1 / u.P ^ (2000 * Param.A)) (P.forward 0 (D.axis e) k)

/-- A surrounding matrix. Preserves site label; upper triangular on probe. -/
structure Margin (K : Amb) {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}
    (M : Matrix (Spur u d I k) (Spur u d I k) ℂ) (b : ℝ) : Prop where
  based : Based K M
  cost : Cost M b
  unit : IsUnit M
  edge : ∀ x y, M x y ≠ 0 → x.1.1 = y.1.1 ∧ x.2 ≤ y.2

/-- Ordinary probe step (`a → b`). Buy it by one axis test
sandwiched between surrounding matrices, up to a rank loss. -/
def Step (P : Pack D s) (z : A.Zone) (a b : D.Path) (e : Fin u.dim) (j : ℕ) (c : ℝ) : Prop :=
  ∀ k : ℕ, ∃ L R : Matrix (Spur u d s.I k) (Spur u d s.I k) ℂ,
    Margin K L (((j : ℝ) + k) * c) ∧ Margin K R (((j : ℝ) + k) * c) ∧
    ((P.forward z b k - L * P.forward 0 (D.axis e) k * R * P.forward z a k).rank : ℝ)
      ≤ (1 / u.P ^ (20 * Param.A)) * Fintype.card (Spur u d s.I k)

/-- Exact Fekete probe comparison modulo filtered overflow.
It suffices for the correction to have marked coefficient restrictions. -/
def Overlap (P : Pack D s) (z : A.Zone) (a : D.Path) (j : ℕ) (c : ℝ) : Prop :=
  let wt := s.wt
  ∀ k, ∃ M : Matrix (Spur u d s.I k) (Spur u d s.I k) ℂ,
    Based K M ∧ Cost M (((j : ℝ) + k) * c) ∧
    (∀ x y, M x y ≠ 0 → x = y ∨
      (x.1.1 = y.1.1 ∧ x.2 < y.2 ∧ wt y.1.2 + x.2.val ≤ wt x.1.2 + y.2.val)) ∧
    ∀ x y, (P.forward z a k - M * P.forward z D.still k) x y ≠ 0 →
      x.2 ≤ y.2 ∧ s.edge + x.2.val ≤ wt x.1.2 + y.2.val

/-- Static and growth conditions. -/
structure SolCost {t : ℕ → Shape} (P : ∀ j, Pack D (t j)) : Prop where
  static : ∀ᶠ j in atTop, Static j (P j)
  tor : d < u.D → ∀ᶠ (j : ℕ) in atTop, ∀ v, Cost ((P j).center (D.tor v)) (j * u.L ^ 900)
  formal : d = u.D → ∃ slope : World → ℝ, ∀ᶠ j in atTop,
    ∀ e, SlopedCost j slope ((P j).eval 0 (D.axis e)) (u.L^2 / 4)
  growth : ∀ z, D.Site z → ∀ a, ∃ c : ℝ, ∀ᶠ j in atTop, SeriesCost j ((P j).eval z a) c

/-- Comparison chains fixed independently of scale. -/
structure SolPath {t : ℕ → Shape} (P : ∀ j, Pack D (t j)) : Prop where
  walk : d = u.D → ∀ z, D.Site z → ∀ a, ∃ b : ℕ → D.Path, b 0 = D.still ∧
    b (2*u.dim) = a ∧ ∀ i < 2*u.dim, b i = b (i+1) ∨ ∃ e c,
      ∀ᶠ j in atTop, Step (P j) z (b i) (b (i+1)) e j c
  overlap : d = u.dF → ∀ z, D.Site z → ∀ a, ∃ c,
    ∀ᶠ j in atTop, Overlap (P j) z a j c

/-- Local bridge paths fixed independently of scale. -/
structure SolBridge {t : ℕ → Shape} (P : ∀ j, Pack D (t j)) : Prop where
  ram : ∀ {M : Type} (S : SwitchV A M) i, u.lvl i = d → ∀ q, A.Hot q →
    ∀ (w : FinEmb K q) (τ : Gal(K/ℚ)),
    ∃ e : ℂ ≃+* Cp q, (∀ x : K, e x = w (τ x)) ∧
      ∃ a : Circle w τ → D.Path,
        ((∀ σ : Circle w τ, S.z i σ.val = S.z i τ) → ∀ σ, a σ = D.still) ∧
        ∀ᶠ j in atTop, Records K e (fun σ : Circle w τ ↦ rowVar (A.h σ.val))
          (fun σ ↦ (P j).eval (S.z i σ.val) (a σ))
  meet : ∀ {M : Type} (S : SwitchV A M) i, u.lvl i = d →
    ∀ w σ t, S.Hit w σ t →
    ∃ e : ℂ ≃+* Cp A.p, (∀ x : K, e x = w (σ x)) ∧
      ∃ a b : D.Path, ∀ᶠ j in atTop,
        Records K e (pairNode A.p)
          (pair ((P j).eval (S.z i σ) a) ((P j).eval (D.tor (t i)) b))

/-- A scale-indexed family meeting the structural conditions. -/
structure Solid {t : ℕ → Shape} (P : ∀ j, Pack D (t j)) : Prop
    extends SolCost P, SolPath P, SolBridge P

/-- The hypotheses for one grid level. Includes the permutation-of-sites
behavior at full-level torsion endpoints. -/
structure Correct {t : ℕ → Shape} (P : ∀ j, Pack D (t j)) : Prop extends Solid P where
  fit : ∀ ε, 0 < ε → ∀ᶠ j in atTop,
    FitsPad u.dim j (t j).wt (t j).edge (d = u.dF) ε
  perm : d = u.D → ∀ᶠ j in atTop, ∀ v x y, (P j).center (D.tor v) x y ≠ 0 →
    y.1.val = x.1.val + (A.iso v).val
  loc : ∀ᶠ j in atTop, TestLoc j (P j) (1 / 2)

/-- Finite-stage input for all levels. -/
def Theory (A : ArenaV u K) : Prop :=
  ∀ d [NeZero d], d ∣ u.D →
    ∃ (D : Domain A d) (t : ℕ → Shape) (P : ∀ j, Pack D (t j)), Correct P

end OAI.NumberTheory.ShaFiniteness.Jets.Raw
