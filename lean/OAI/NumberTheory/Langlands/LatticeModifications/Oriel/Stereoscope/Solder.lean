module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Iris
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Both

/-! # Joining the two reels along an entry -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP
open scoped Ac

open CategoryTheory.Functor

-- Composite frame projections.
set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {c z : Seal.Mode} {Y : Mint (bare x U F m).studio.heart}
  {σ : Type} [Fintype σ] {d : σ → ℕ}

variable (k : Stereoscope t U F a m d) (v : Monocle t U F a m)
  (S : (bare x U F m).studio.Sightline F.cone c Y)
  (S' : (t.bill U F a m).studio.Sightline (wedge F a).cone z (v.mint Y))
  {F₀ : (x.venue U c F m).C ⟶ (tab t U F a m z).C}
  (V : Voucher F₀)

namespace Stereoscope

section
variable (Y)
abbrev bareReel :=
  ((bare x U F m).studio.film k.cal.pencil).post Y.up
abbrev paidReel :=
  ((t.bill U F a m).studio.film k.cal'.pencil).post (v.mint Y).up

structure Solder where
  join : ((paidReel Y k v).pre (t.entrance U F a m)).Match (bareReel Y k)
  valuable w i (_ : (bareReel Y k).live w i) :
    Valuable (m.station U F) (XP.head F a) (k.slot w i)
  fits w i (h : (bareReel Y k).live w i) :
    (join.iso w i h).hom ≫
      Y.up.map ((step x U).totalIso _ (v.ok (valuable w i h))).hom =
    Y.up.map (v.ι (valuable w i h))
end

omit [Serre.Available.{0}] in
private theorem dart
    {C D : Type} [Category C] [Category D] (e : C ⥤ D)
    {X Y : D} {A B S T P Q Z : C}
    (f : X ⟶ Y)
    (a : X ⟶ e.obj A) (b : Y ⟶ e.obj B)
    (s : A ⟶ S) (t : B ⟶ T)
    (c : S ⟶ P) (d : T ⟶ Q)
    (n : Q ⟶ P)
    (u : P ⟶ Z) (v : Q ⟶ Z)
    (h : a ≫ e.map (s ≫ c) = f ≫ b ≫ e.map ((t ≫ d) ≫ n))
    (m : n ≫ u = v) :
    (a ≫ e.map s) ≫ e.map (c ≫ u) = f ≫ (b ≫ e.map t) ≫ e.map (d ≫ v) := by
  subst v
  simpa only [Functor.map_comp, Category.assoc] using congrArg (· ≫ e.map u) h

variable [SealLaw] [ComparisonAPI] [PrismLaw] [PackLaw] [RoofLaw]

section
variable (c z Y)
abbrev bareLamp := (bare x U F m).studio.lamp F.cone c Y k.cal.pencil
abbrev paidLamp := (t.bill U F a m).studio.lamp (wedge F a).cone z (v.mint Y) k.cal'.pencil
end

theorem iris_of_light
    {r r' : ℝ} (ready : (x.scene U F m).Ready)
    (gm : Y.metal.Good)
    (pos : (Y.metal.portrait d).Positive (bareReel Y k))
    (weld : Solder Y k v)
    {j : Light (tab t U F a m z).C (silver Y.metal) d}
    (h : pour t U F a m z ≫ j =
      Light.post (N := silver Y.metal) (paidLamp z Y k v) (silverIn Y.metal))
    (gl : Light.Shines (bareLamp c Y k) F.cone k.s (x.venue U c F m).P.price r)
    (gf : Light.Shines (F₀ ≫ j) F.cone k.s (x.venue U c F m).P.price r') (i) :
    Nonempty (Iris k v S S' V i (Light.trace j i)) := by
  let back := ((Studio.Sightline.frame S' k.cal'.pencil).fpre (t.entrance U F a m)).usingMatch weld.join
  obtain ⟨z₁,z₂,sq⟩ := both ready gm (Metal.pack_good (fun _ => gm)) pos
    (Studio.Sightline.frame S k.cal.pencil) back V h gm.shows_pack k.covers gl gf i
  let e := (silverIn Y.metal).h
  let l₁ := (bare x U F m).studio.lampTrace F.cone c Y k.cal.pencil i
  let l₂ := (t.bill U F a m).studio.lampTrace (wedge F a).cone z (v.mint Y) k.cal'.pencil i
  refine ⟨z₁ ≪≫ isoWhiskerRight l₁ e, z₂ ≪≫ isoWhiskerRight l₂ e, fun w u =>
    ⟨weld.join.live u, weld.valuable w i u, ?_⟩⟩
  exact dart e ((Light.trace j i).map (V.hom.app w))
    (z₁.hom.app _) (z₂.hom.app _) (l₁.hom.app _) (l₂.hom.app _)
    (Studio.Sightline.iso S w _ u).hom (Studio.Sightline.iso S' _ _ (weld.join.live u)).hom
    _ _ _ (sq w u) (weld.fits w i u)

end Stereoscope
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
