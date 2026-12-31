module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Kite.Tone
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Track

/-!
# Kite kinematics API
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Lab Probe Filter Topology

variable [PricingAPI] [RoofLaw]

class KiteAPI : Prop where
  loft {C E : DGCat.{0}} [Stable C] [Stable E] {P : Price C.triCat}
    (D : Drum E) {f : C ⟶ E} (h : f.Shows P D.P 1)
    (d : ℕ) (z : ℍ) (v) :
    Sweep.loft P d z v = (D.sound d z).fare ((pipe d f).obj v)

  wave_sound {X : Dial} {ι : Type} {U : Test ι} {C : DGCat.{0}} [Stable C]
    {d : ℕ} (t : Tuner X U C) {D : Drum C} (h : t.Reads d D) (p : t.Rod d) :
    (t.sonar D p).TruePrice

  tone {X Y : Dial} {M : Type} {d : ℕ} {k : Kite M X Y}
    (h : k.Ready d) (p q : k.x.Rod d) (v : X.C.Obj) :
    k.tone p v = k.tone q v

  suff {X Y : Dial} {M : Type} {d : ℕ} {k : Kite M X Y}
    {m : Meter} {t : ℚ} {a r : ℝ}
    (h : k.Ready d) (p : k.x.Rod d) (s : Sonar d Y)
    (st : s.TruePrice)
    (left : ∀ x, ∃ b, k.x.Tuned b x ∧
      m.Clutches X Y (k.rack.SAt b).tgt.h.obj a ((x:ℝ)-t) r)
    (right : ∀ y, m.Clutches X (s.base.shell d)
      ((k.line p).tgt.h ⋙ (s.listen y).h).obj a ((y:ℝ)-t) r) :
    k.Flies d m t a r

  cross {X Y : Dial} {M : Type} {d : ℕ} {k : Kite M X Y}
    {m : Meter} {t : ℚ} {a r : ℝ} {N : Type} {X' Y' : Dial} {k' : Kite N X' Y'}
    (h : k.Ready d) (h' : k'.Ready d)
    (p : k.x.Rod d) (p' : k'.x.Rod d)
    (f : k'.Flies d m t a r)
    (eq : ∀ v, ∃ w, Track X X' v w ∧ k.tone p v = k'.tone p' w) :
    k.Flies d m t a r

  sample {X Y : Dial} {M : Type} {d : ℕ} {k : Kite M X Y}
    {m : Meter} {t : ℚ} {a r : ℝ}
    {I : Type} {U : UFrame I} {c : I → ℝ} {A B : I → Dial}
    {N : I → Type} {L : ∀ i, Kite (N i) (A i) (B i)}
    (hr : 0 < r) (tc : Tendsto c U.f (𝓝 r))
    (h : k.Ready d)
    (p : k.x.Rod d) (q : ∀ i, (L i).x.Rod d)
    (rY : ∀ i, Nonempty ((L i).y.Rod d))
    (hs : ∀ᶠ i in U.f, (L i).Ready d)
    (f : ∀ᶠ i in U.f, (L i).Flies d m t a (c i))
    (eq : ∀ v, ∃ w, Floe U X A v w ∧
      ∀ z z', Tendsto (fun i => (L i).tone (q i) (w i) z z') U.f (𝓝 (k.tone p v z z'))) :
    k.Flies d m t a r

  steady {X Y : Dial} {M : Type} {d : ℕ} {k : Kite M X Y}
    {t y : ℚ} {a r : ℝ} {b : k.v.Packet} {m : Meter}
    (h : k.Ready d) (f : k.Flies d m t a r) (s : k.Sync y b) :
    m.Clutches X X (k.rack.T b).tgt.h.obj a ((y:ℝ)-t) r

  taut {X Y : Dial} {M : Type} {d : ℕ} {k : Kite M X Y}
    {t y : ℚ} {a r : ℝ} {b : k.v.Packet} {R : Rigging}
    {home : ℚ → Set X.C.Obj} {w : M} {ξ : ℝ}
    (h : k.Ready d) (f : k.Flies d R.meter t a r)
    (hr : 0 < r) (ty : t ≤ y) (s : k.Sync y b)
    (cov : k.Covers R.bulletin home w t y a ξ r)
    (src : ∀ u : ℚ, y ≤ u → ∃ b', k.Sync u b' ∧
      ∀ v l, (X.price I).Ge l v → (X.price I).Ge l ((k.rack.T b').src.h.obj v))
    (p : k.x.Rod d) (q : k.y.Rod d) :
    (k.cable p b w t y a r).Taut (k.y.sonar k.drum q) R home ξ

  coverOne {X Y : Dial} {M : Type} {d : ℕ} {k : Kite M X Y}
    {t y : ℚ} {a r : ℝ} {b : k.v.Packet}
    {home : ℚ → Set X.C.Obj} {w : M} {ξ : ℝ}
    {B : Bulletin}
    (h : k.Ready d) (s : k.Sync y b)
    (cov : B.Quote home (k.push b w) a ((y:ℝ)-t) ξ r) :
    k.Covers B home w t y a ξ r


end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
