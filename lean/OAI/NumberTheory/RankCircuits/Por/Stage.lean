/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Grove
public import OAI.NumberTheory.RankCircuits.Pas.PORSeam

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

/-- θ is nondegenerate at good primes of this Archive. -/
def Bright (z : Archive) := ∀ p : Nat.Primes, p ∉ z.E.bad → Real.sin (z.E.θ p) ≠ 0

@[trop_unfold] def Step (x : ℝˢ) : Prop :=
  0 < x ∧ x ≼ 1 ∧ 1 ≼ₐ[Q 1000] x

structure Span (_F : Cab z) (ξ ε : ℝˢ) : Prop where
  xi : Step ξ
  e : Step ε

/-- Context for hot machines at one sector (ε possibly macroscopic). -/
structure Stage (F : Cab z) (ξ ε : ℝˢ) (r : Grove) : Prop extends Span F ξ ε where
  bright : Bright z
  good : r.prime ∉ z.E.bad
  zone : r.Zone
  arc : Size r.ell ξ

-- Amplify ordinary scores.
set_option linter.unusedSectionVars false
namespace Span

variable (s : Span F ξ ε)

include s in
lemma mod : z.main.G.Mod ε⁻¹ := by trop [s.e]

def cold (a : Slot) := (F.lamp a y₀).scale ε⁻¹ s.mod
def sectionY (w) := ((F.ret y₀).K w).scale ε⁻¹ s.mod


omit [PlaceAPI] in
lemma base_NS : NS y₀ := ⟨_,near_std _⟩

include s

lemma dawn : VF.Dawn (F.ret y₀) := F.dawn_ret base_NS

lemma cold_fits (a) : (s.cold a).Fits gS :=
  ((s.dawn.boxY a).fits (by trop)).scale (by trop [s.e])

lemma section_fits (w) : (s.sectionY w).Fits gS :=
  ((s.dawn.boxK w).fits (by trop)).scale (by trop [s.e])

lemma cut_cold (a t) : (s.cold a).cut t = ((F.ret y₀).Y a).cut (t / ε⁻¹) :=
  Flag.cut_scale (inv_pos.mpr s.e.1)
lemma cut_section (w t) : (s.sectionY w).cut t = ((F.ret y₀).K w).cut (t / ε⁻¹) :=
  Flag.cut_scale (inv_pos.mpr s.e.1)

lemma slot {a} (h : Sector ξ ε a) : a.Good gS := by trop [s.e,s.xi]

end Span

namespace Stage

variable (S : Stage F ξ ε r)
  {a b : Slot} {i j : ℤ} {w h : ℝˢ}

include S

lemma sin : Real.sin (r.θ z) ≠ 0 := S.bright _ S.good
lemma has : z.main.Has r.p := r.has z

lemma test : TestPrime z.E r.p := by
  have g : r.prime ∉ z.E.bad := S.good
  have h : r.p.num ≤ master z.E := by trop [r.num]
  unfold Grove.p at *
  standardize with h
  exact ⟨g,by exact_mod_cast h⟩


lemma well : r.Well ξ := ⟨S.zone.1,S.zone.2.1,S.arc⟩

lemma sector (ha : r.Tag ε i a) : Sector ξ ε a := ha.sector S.well

lemma sound (ha : r.Tag ε i a) : a.Good gS := S.slot (S.sector ha)

lemma live (ha : r.Tag ε i a) : z.main.Live a := ha.live S.zone S.e.2.1 _

lemma pairing (ha : r.Tag ε i a) (hb : r.Tag ε j b) (ij : i < j) :
    z.main.Pairing a b r.p (std (j-i).toNat) := ha.pairing hb ij S.zone S.e.2.1 z

lemma land (ha : r.Tag ε i a) : Landing z a r.p .canon :=
  ⟨S.live ha,S.has,S.test,by trop⟩

lemma ok (W : Size w ε) (H : Size h ε) : (r.pane w h).OK z.main :=
  S.zone.ok W H S.e.2.1 z


lemma fits (ha : r.Tag ε i a) (W : Size w ε) (H : Size h ε)
    (f : w + h*a.b ≤ a.t*r.p.log) : (r.pane w h).Fits z.main a :=
  ⟨S.ok W H,S.live ha,ha.aligned w h,f⟩

lemma fitting (W : Size w ε) (H : Size h ε) (i : ℤ) :
    ∃ a, r.Tag ε i a ∧ (r.pane w h).Fits z.main a ∧ w + h*a.b = a.t*r.p.log := by
  obtain ⟨a,ha,t⟩ := S.zone.slot i (show Size ((w + h*(r.b*r.p.num^i))/r.p.log) ε by
    trop [r.power i,r.log,S.zone])
  have e : w + h*a.b = a.t*r.p.log := by
    rw [ha.2.1,t,div_mul_cancel₀ _ r.log.1.ne']
  exact ⟨_,ha,S.fits ha W H e.le,e⟩

lemma pos (H : Size h ε) : 0 < z.main.G.res h := by rtrop [S.e]
lemma below (H : Size h ε) : z.main.G.res h ≤ z.main.B := by rtrop [S.e]
lemma mod_size (H : Size h ε) : z.main.G.Mod h := by trop [S.e]
