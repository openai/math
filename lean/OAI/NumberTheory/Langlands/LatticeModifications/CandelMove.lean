module

public import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Candel
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Twinkle
public import OAI.NumberTheory.Langlands.LatticeModifications.VendorTicket
import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Tour.Kick
import OAI.NumberTheory.Langlands.LatticeModifications.Armor.ArmorLamp
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone

/-!
# Torch passage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

open Filter Supply PIT Emission

variable [Serre.Available.{0}]

namespace Lens.Rel

variable {B : Bench} {p : Lamp B}
  {I : Type} {U : UFrame I} {B' : I → Bench} {q : ∀ i, Lamp (B' i)}
  {L : Lens p.eye U (fun i => (q i).eye)} {X Y : B.N} {X' Y' : ∀ i, (B' i).N}
  {x : L.Cross X X'} {y : L.Cross Y Y'}
  {f : B.Arr X Y} {f' : ∀ i, (B' i).Arr (X' i) (Y' i)}

private lemma rangeTints (h : L.Rel x y f f') :
    (L.clasp y).Tints (p.eye.map f).range (fun i => ((q i).eye.map (f' i)).range) := by
  have k := (RangePair.top (p := p) (q := q) x).tints.push h.clasp L.scales.exact
  simpa only [Mor.push_top] using k

lemma row (h : L.Rel x y f f') (a : p.Good) (b : ∀ᶠ i in U.f, (q i).Good)
    {Q : ∀ i, (q i).Cut (Y' i)} (w : ∀ᶠ i in U.f, ((q i).eye.map (f' i)).range = Q i) :
    Row p U q L y (p.eye.map f).range Q where
  tints := h.rangeTints.congr w
  wr e := by
    rw [a.bright.wr_range_map]
    apply (h.wr e).rangeTints.congr
    filter_upwards [b,w] with i bi wi
    rw [← wi,bi.bright.wr_range_map]

end Lens.Rel

namespace Costume.Tour
variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script} {I : Type} {T : Theme I}
  {x : Costume E S} {v : x.View}
  {y : Yearly E T} {w : ∀ i, (y i).View}
  (g : x.Tour v y w) (U : UFrame I)
variable {a : S.Record} {b : T.Records}

omit [Serre.Available.{0}] in
private lemma again (r : x.Treasury) (D) (c) {A : Tokens}
    (p : A.Plain) (z : Spigot (E.currency D A)) (u : z.Rotor E.rank) (t : D = a.tray) :
    r.mint a c A ((z.map x.wire.toSTFun).post (r.soak D c A ≫ₐ x.billAt a D A)) := by
  subst D
  rw [billAt_self]
  exact ⟨p,z,u,rfl⟩

omit [Serre.Available.{0}] in
private lemma seen (r : x.Treasury) (D) (c) (A : Tokens) (t : D = a.tray) :
    ((x.eye v).eval.map (r.soak D c A ≫ₐ x.billAt a D A)).range = r.coupon v a c A := by
  subst D
  rw [billAt_self]
  rfl

variable {g U} {φ : Foot ((x.year v).rod a) U ((y.years w).rod b)}

/-- A printed foot twinkles whenever it matches absorption on plain words. -/
lemma Ticket.twinkle (h : g.Ticket φ)
    (s : ∀ᶠ i in U.f, (y i).Staffed)
    (F) (r : x.Treasury) (t : y.Treasuries)
    (ok : ∀ A ⊆ a.tray.kit.tokens, A.Fits F → A.Plain → ∀ c,
      φ.lens.Pas (φ.src.cross _) (φ.src.cross _)
        (r.soak a.tray c A) (fun i => (t i).soak a.tray c A)) :
    XP.Twinkle φ F (r.torch v) (t.narrow w) where
  spark := by
    rintro c A l k p _ ⟨-,z,u,rfl⟩ -
    refine ⟨_, kick ((ok A l k p c).seq (h.bill l p)) z, ?_⟩
    filter_upwards [h.admits.reaches,s] with i e g
    have j := again (t i) _ c p z u e.2
    exact ⟨j,Treasury.rank g j⟩
  coupon c d A l k p := by
    have u : (x.year v).lamp.Good := x.a.lamp_good v
    have e : ∀ᶠ i in U.f, (y.years w i).lamp.Good :=
      .of_forall fun i => (y i).a.lamp_good (w i)
    cases d
    case true => exact (RangePair.bot _).row u e
    by_cases n : c = 0
    · subst c; exact (RangePair.top _).row u e
    simp only [Yearly.Treasuries.narrow,Treasury.torch, Bool.false_eq_true, ↓reduceIte, ite_eq_right n]
    exact ((ok A l k p c).seq (h.bill l p)).rel.row u e
      (h.admits.reaches.mono fun i hi => seen _ _ _ _ hi.2)

end Costume.Tour
end OAI.NumberTheory.Langlands.LatticeModifications
