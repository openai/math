module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxLight
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Annual
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Zoom
public import OAI.NumberTheory.Langlands.LatticeModifications.LucentCord

/-!
# Light lamp

Term-level input-output contract for a packing season (including dust
and powers). Caller supplies exact bound chart plus a frame estimate
on slits of the packed pricing chart.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Lucent

def Depot.reindex {I J : Type*} (P : Depot I) (f : J → I) : Depot J where
  racks j := P.racks (f j)

def Sliver.zoom {J : Type} {V : UFrame J} (e : Sliver V) : Zoom V :=
  ⟨e.η, e.pos⟩

namespace Lucent

open CategoryTheory.Langlands

open Filter Crystal

universe u
variable {I : Type u} {J : Type} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [Serre.Available.{u}]
  {ι : Type} [Fintype ι]

/-- Exact archive term. -/
structure Estate (c : I → Ac.{0}) [∀ i, Abel (c i)]
    [∀ i, TauDepth (c i)] [∀ i, Measured (c i)]
    (V : UFrame J) (P : Depot J) (v : Viewport U)
    (K : Set (ι → ℝ)) (F : Type) [Preorder F] [Zero F] where
  air : Aerial c
  factor : F → ℝ
  nonneg (s) : 0 ≤ factor s
  base : factor 0 = 1
  coeff : ℝ
  chart : Chart ι F (ordinary V P v air).packed
  clear : ClearChart K factor chart coeff
  pages : (ordinary V P v air).Shelf ι F
  tidy : ∀ᶠ j in V.f, ∀ r, Tidy (wing K) factor (pages j r)
  binds : (ordinary V P v air).Binds (wing K) pages chart

variable {V : UFrame J} {P : Depot J} {v : Viewport U}
  {K : Set (ι → ℝ)} {F : Type} [Preorder F] [Zero F]

section

/-- Amplification of a spectrum. -/
def Cord.display [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    [∀ i, Subsingleton (Eval (C i))]
    {X : Aerial C} {b : X.Watt} (f : Cord v b)
    (s : Spectrum ((X.sound v).shutter f.src) ι) :
    Spectrum ((b.target.sound v).shutter f.tgt) ι where
  μ := s.μ
  finite := s.finite
  Reads g x := ∃ y, s.Reads g y ∧ x = f.play y
  integrable h := s.integrable h.choose_spec.1
  plane u h := f.play (s.plane u h)
  mask r := f.play (s.mask r)
  read_plane _ _ := ⟨_, s.read_plane .., rfl⟩
  read_mask hr := ⟨_, s.read_mask hr, rfl⟩
  lower := by
    rintro g x t ⟨y, hy, rfl⟩ ht
    exact ⟨_, s.lower hy ht, (f.play_push y t).symm⟩
  sup := by
    rintro g h x x' ⟨_, hy, rfl⟩ ⟨_, hy', rfl⟩
    exact ⟨_, s.sup hy hy', (f.play_sup ..).symm⟩
  inf := by
    rintro g h x x' ⟨_, hy, rfl⟩ ⟨_, hy', rfl⟩
    exact ⟨_, s.inf hy hy', (f.play_inf ..).symm⟩
  eGap := by
    rintro g h x x' ⟨_, hy, rfl⟩ ⟨_, hy', rfl⟩
    rw [f.play_eGap, s.eGap hy hy']
end

namespace Estate
variable (X Y Z : Estate C V P v K F)

def Matches (z : ι → ℝ) (D : Rectangles P v X.air) :=
  ∀ᶠ j in V.f, ∀ r t, 0 < t → ∀ h,
    D j r t h = X.pages j r 0 (t • z) h

variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))] [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]

def Couple (s : Aerial.Sends X.air Y.air Z.air) :=
  ∀ᶠ j in V.f, ∀ r, ∀ z ∈ wing K, ∀ h g, (s.split v).Sees
    (X.pages j r 0 z h) (Y.pages j r 0 z g) (Z.pages j r 0 z (h+g))

variable {T : Type} {W : UFrame T}

/-- A frame probe of this pricing term, in a powered packed slit. -/
structure Probe (e : Sliver W)
    (y : T → ι → ℝ) (b : T → ℝ) (z : ι → ℝ) (B : ℝ) where
  pos : 0 < X.coeff
  b_pos : 0 < B
  wide : e.zoom.Wide K y b
  slit : e.zoom.Slit X.chart X.factor X.coeff z B y b
  power : ((X.air.outer V).outer W).Watt
  cut : Sb (((P.outer I).reindex Prod.snd).base (e.viewport (v.outer V)) power.target)
  layer :
    let f := ((P.outer I).reindex Prod.snd).cord (e.viewport (v.outer V)) power
    cut ∈ Set.Icc (f.play ((slit.spec 0).plane 0 0)) (f.play ((slit.spec 0).plane 0 1))

namespace Probe
variable {e : Sliver W} {y : T → ι → ℝ} {b c : T → ℝ} {z : ι → ℝ} {A B : ℝ} {X Y Z}
  (p : X.Probe e y b z A)

abbrev cord := ((P.outer I).reindex Prod.snd).cord (e.viewport (v.outer V)) p.power

abbrev spec (s : F) := p.cord.display (p.slit.spec s)

def cost := (p.spec 0).cost p.cut

/-- Test on the packed cuts, for some powering datum. -/
def Test (q : Y.Probe e y c z B) (r : Z.Probe e y (b+c) z (A+B))
    (s : Aerial.Sends X.air Y.air Z.air) :=
  ∃ f : p.power.gain.Feeds q.power.gain r.power.gain,
    (((P.outer I).reindex Prod.snd).split (e.viewport (v.outer V))
      (((s.outer V).outer W).watt p.power q.power r.power f)).Test p.cut q.cut r.cut

end Probe
end Estate

variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))] [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]

/--
Family frame estimate in original spectral coordinates.
-/
def Frame {n : Type} [Fintype n] [Nonempty n]
    (z : ι → ℝ) (Q : Aperture ι) (t : Tolerance)
    (X Y : n → Estate C V P v K F) (Z : Estate C V P v K F)
    (s : ∀ i, Aerial.Sends (X i).air (Y i).air Z.air) :=
  0 < Fintype.card ι →
  ∀ {T : Type} {W : UFrame T} [W.CI] {e : Sliver W}
    {y : T → ι → ℝ} {b c : T → ℝ} {A B : ℝ}
    (p : ∀ i, (X i).Probe e y b z A) (q : ∀ i, (Y i).Probe e y c z B)
    (r : Z.Probe e y (b+c) z (A+B)),
    (∀ i, (p i).Test (q i) r (s i)) →
    ∀ u v a₁ a₂, 0 < a₁ → 0 < a₂ → a₂ < t.δ * a₁ →
      Q.packet u a₁ ⊆ interior (simplex z A) →
      Q.packet v a₂ ⊆ interior (simplex z B) →
      (∀ i, ((p i).spec 0).mask (Q.packet u a₁)ᶜ ≤ (p i).cut) →
      (∀ i, ((q i).spec 0).mask (Q.packet v a₂)ᶜ ≤ (q i).cut) →
      (r.spec 0).mask (Q.packet (u+v) (a₁+a₂))ᶜ ≤ r.cut →
      Pass t (fun i => (p i).cost (Q.packet u a₁)) (fun i => (q i).cost (Q.packet v a₂))
        (r.cost (Q.packet (u+v) (a₁+a₂)))

variable (C V P v K F)

/-- Installs jet/dust machinery for every exact term at this wing aperture. -/
structure Lamp (z : ι → ℝ) (Q : Aperture ι) where
  window (X : Estate C V P v K F) : BoxWindow V P v X.air (Fintype.card ι)
  density (X) : (window X).density = X.coeff / ∏ i, z i
  welcome {X D} : Estate.Matches X z D → (window X).Welcome D
  pair {X Y Z s} : Estate.Couple X Y Z s →
    (window X).Pair (window Y) (window Z) (s.outer V)
  bank {n : Type} [Fintype n] [Nonempty n] {X Y : n → Estate C V P v K F} {Z s t} :
    (∀ i, (X i).Couple (Y i) Z (s i)) →
    Frame z Q t X Y Z s →
    BoxWindow.Bank ι (fun i => window (X i)) (fun i => window (Y i)) (window Z)
      (fun i => (s i).outer V) t
  light : BoxLight ι
  photos (X) : BoxWindow.Photos light (window X)
  snap {X Y Z s T} :
    Estate.Couple X Y Z s →
    (∀ t ∈ T, Frame z Q t (fun _ : Unit => X) (fun _ => Y) Z (fun _ => s)) →
    BoxWindow.Snap T (photos X) (photos Y) (photos Z) (s.outer V)

/-- Light-layer API. -/
class LampAPI : Prop where
  openLamp {I : Type u} {J : Type} {U : UFrame I} {V : UFrame J}
    [(V.prod U).CI]
    {P : Depot J} {v : Viewport U}
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [Serre.Available.{u}]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    [∀ i, Subsingleton (Eval (C i))] [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
    {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} (valid : GoodCone K)
    {z : ι → ℝ} (hz : z ∈ wing K) {Q : Aperture ι}
    {F : Type} [Preorder F] [Zero F] :
    Nonempty (Lamp C V P v K F z Q)

end Lucent
end OAI.NumberTheory.Langlands.LatticeModifications
