module

public import OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Steps
public import OAI.NumberTheory.Transcendence.Schanuel.Swap.Criterion
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Basic

/-!
# Geometry interface for the calibration loop

Over each waypoint a joint state: the external wire has the prescribed
split state; the main wire is a function of the site (with reference site)
at this macro-index. The exact analytic matrix of a travel leg has
uniformly small leakage, measured on ThermalSystem representatives, as
controlled by the mode parameter `η`. Cable/reflect legs have
vanishing displacement in the limit.
Cf. Schanuel K3.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.PathProfiles

open Presentation Circuit CAT Calibration Pairing Swap Leakage Filter Topology Holonomy PathTransport
open scoped PathTransport.Speed

variable {p : Plan}

/-- States parameterized by site and reference site. -/
abbrev SiteReadout (f : SelectedScales p) (E : StateFamily f) (P : Pole) (d : ℕ) (ι : Type)
    [Fintype ι] [DecidableEq ι] (B : ℕ → ℕ) :=
  ∀ i s, Holonomy.Site P ι → Holonomy.Site P ι → StateLimit (E i s) ((pathRack d ι B).post p (f.n i))

variable {f : SelectedScales p} {E : StateFamily f} {P : Pole} {d : ℕ} {ι : Type}
  [Fintype ι] [DecidableEq ι] {B : ℕ → ℕ}

noncomputable def SiteReadout.join (χ : SiteReadout f E P d ι B) (L : Lamp (pathRack d ι B))
    (x : Node f P ι) (i : f.I) (s : p.P) :
    StateLimit (E i s) ((duoRack d ι B).post p (f.n i)) :=
  L.on p (f.n i) (E i s) ⊠ χ i s (x.site i) x.ref

abbrev cableIso (p : Plan) (B : ℕ → ℕ) (n : ℕ) (u v : Ix d ι → ℤ) :
    (duoRack d ι B).post p n ⇝ (duoRack d ι B).post p n :=
  MatrixIso.perm (fun b => cable (B n) (Calibration.Site b) u v)

variable (d ι) in
abbrev mirrorIso (p : Plan) (B : ℕ → ℕ) (n : ℕ) :
    (duoRack d ι B).post p n ⇝ (duoRack d ι B).post p n :=
  MatrixIso.perm (fun b => mirror (B n) (Calibration.Site b) (Ix d ι))

variable (d B) in
/-- ReturnDisk of a travel leg (cf. `Leg.matrix`). -/
noncomputable def voyage (D : ℕ → ℕ → ℕ+) (x y : Node f P ι) (j : ι) (i : f.I) :
    PostMat ((wireRack d ι B D).post p (f.n i)) :=
  fun b => Meromorphic.exactTransport
    (mark d (B (f.n i)) (Calibration.Site b) j (x.actual i b (j,true)))
    (mark d (B (f.n i)) (Calibration.Site b) j (y.actual i b (j,true)))
    (D (f.n i) b)

structure Contract [∀ i s, (E i s).Buffered]
    (pal : ∀ i s, RowMaps (E i s).cold) (L : Lamp (pathRack d ι B))
    (χ : SiteReadout f E P d ι B) : Prop where
  valid : L.Valid p
  length (s) {t : f.I → Holonomy.Site P ι} {r}
      (ht : Tendsto t f.V (𝓝 r)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in f.V, dist (χ i s (t i) r) (StateLimit.cold _ _) ^ 2 ≤
      dist (L.on p (f.n i) (E i s)) (StateLimit.cold _ _) ^ 2 + ε
  stable (s) {t u : f.I → Holonomy.Site P ι} {r}
      (ht : Tendsto t f.V (𝓝 r)) (hu : Tendsto u f.V (𝓝 r))
      (fast : ∀ C : ℝ, 0 < C → ∀ᶠ i in f.V,
        dist (t i).z (u i).z ≤ Real.exp (-C * p.K (f.n i)))
      (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in f.V, dist (χ i s (t i) r) (χ i s (u i) r) ≤ ε
  tail (ε : ℝ) (hε : 0 < ε) :
    ∃ R > 0, ∀ s (x : Node f P ι), ∀ᶠ i in f.V,
      tailNorm (StateLimit.cold _ _) (χ.join L x i s) R ≤ ε
  cable (s) (x : Node f P ι) (u v : Ix d ι → ℤ)
      (h : ∀ᶠ i in f.V, Green v (x.site i)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in f.V, dist (run (cableIso p B (f.n i) u v) (χ.join L x i s)) (χ.join L x i s) ≤ ε
  mirror (s) (x : Node f P ι) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in f.V, dist (run (mirrorIso d ι p B (f.n i)) (χ.join L x i s)) (χ.join L x i s) ≤ ε
  travel (s) {η : ℝ} (hη : 0 < η) {D : ℕ → ℕ → ℕ+}
      (hm : ∀ᶠ i in f.V, Modes p (f.n i) η (D (f.n i)))
      (x y : Node f P ι) (j : ι)
      (h : ∀ᶠ i in f.V, Replace j (x.site i) (y.site i)) :
    ∀ᶠ i in f.V, ∀ {u v},
      UL.Lim u (χ.join L x i s) → UL.Lim v (χ.join L y i s) →
      ∀ᶠ n in hyperfilter ℕ,
        let o := (E i s).cold ((modeRack D).post p (f.n i))
        (pal i s).leak (o ⊠ u n) (o ⊠ v n) (voyage d B D x y j i) ≤ 10^6 * η

end OAI.NumberTheory.Transcendence.Schanuel.PathProfiles
