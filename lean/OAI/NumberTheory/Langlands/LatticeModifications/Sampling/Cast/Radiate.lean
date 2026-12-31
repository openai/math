module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cast.Radiance
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.BadgeLink

/-! # Motion of bright reads -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cast

open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level] {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s₀ : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s₀ d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
open Shape MulOpposite Filter _root_.Topology
open scoped Ultra

variable {l : Lantern H} {t : unitBall F.K}
variable {c : Foil l F} {b q : ℝ} (a : Cast c W ct b)
    {z : World.Dial S F σ} {p' : World.Display C σ X}
    {v : Vec d F.K} {n : Node d F.K}

variable {g : C.Framed} {w : F.Vec σ} {x : X}

lemma base (hx : W.has g w x) (h : c.Reads ct ℓ q v g w) : W.Base a.f x := by
  refine ⟨?_,g,w,hx,fun i => F.residue_eq_zero.mp ?_⟩
  · rw [a.valid.eq hx]
    exact Scene.near_badge (a.anchored.1.trans h.1.symm)
  have v : R.ray (Y.vec.app (ct.pt ℓ g w)) i = w i := (ct.arrived ..).vec i
  change F.red (w i) = 0
  rw [← v,← R.ray_map,← Y.vec.naturality,h.2.red,
      funext (a.still _ (H.sub _ l.endPt))]
  exact R.ray_zero _


lemma motion (hx : W.has g w x) (h : c.Reads ct ℓ c.bright v g w)
    (hv : InShell c.deck.Ω v) (hz : World.Wide z) (near : W.near b (a.p.site z) x) :
    (∃ n, c.deck.Has n ∧ a.dial n = z) ∧
      ∀ n, c.deck.Has n → a.dial n = z → Lead v n.y := by
  have d := a.polar.check hz (a.base hx h) a.lt near
  obtain ⟨p,u,rfl⟩ := a.polar.pose d a.lt near
  have i := a.illum le_rfl u d
  have k := a.crosses h hv.2 hx (u.ok.has d) i.badge
  obtain ⟨n,hn,e,_⟩ := i.scan hv k
  refine ⟨⟨n,hn,e⟩,?_⟩
  rintro n hn rfl
  exact k.lead (i.read hn h.event)

lemma reach (hx : W.has g w x) (h : c.Reads ct ℓ c.bright v g w)
    (hv : InShell c.deck.Ω v) {t} (ht : b ≤ t) :
    ∃ n, c.deck.At (heights v) n ∧ W.near t (a.seat n) x := by
  obtain ⟨z,hz,e⟩ := a.polar.cover (a.base hx h) t
  obtain ⟨⟨n,hn,rfl⟩,u⟩ := a.motion hx h hv hz (a.valid.mono e ht)
  exact ⟨n,⟨hn,(u n hn rfl).height.symm⟩,e⟩

lemma follow (hn : c.deck.Has n) (hz : World.Wide z)
    (near : W.near b (a.seat n) (a.p.site z)) :
    (∃ n, c.deck.Has n ∧ a.dial n = z) ∧
      ∀ n', c.deck.Has n' → a.dial n' = z → Lead n.y n'.y := by
  obtain ⟨ℓ,e⟩ : (l.root.event r).Nonempty :=
    r.surj (K := R.k) _ _ l.root.low.symm
  exact a.motion (a.polar.has (a.good hn))
    ((a.self (a.good hn)).read hn e) hn.1 hz ((a.valid.equiv _).symm near)

/-- Read at any site near a seat. -/
lemma path (hn : c.deck.Has n) {t} (ht : b ≤ t)
    (hx : W.near t (a.seat n) x) :
    ∃ p, W.Harmonious a.τ p ∧ p.site (a.dial n) = x ∧
      ∀ m, c.deck.Has m →
        W.near t (a.seat m) (p.site (a.dial m)) ∧
        ∀ ℓ ∈ l.root.event r, c.Reads ct ℓ c.bright m.y (p.frame (a.dial m)) (p.vec (a.dial m)) := by
  obtain ⟨p,h,rfl⟩ := a.polar.pose (a.good hn) (a.lt.trans_le ht) hx
  exact ⟨p,h.ok,rfl,fun m hm =>
      ⟨h.site (a.good hm),fun _ => (a.illum ht h (a.good hm)).read hm⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cast
