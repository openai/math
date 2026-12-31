module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Billing
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.RAM
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Gap
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Current.Blending

/-!
# Battery costs and current recovery
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open PIT Filter

namespace Backup

variable {I : Type} {d : Desk I} {E : Cord d} (e : Tariff.Battery E)
include e

lemma unit (X : Cord d) : (X * E).unit =ᶠ[d.U.f] X.unit :=
  e.one.mono fun _ k => (congrArg (_ * ·) k).trans (mul_one _)

lemma tensor {X : Cord d} (x : Tariff.Battery X) : Tariff.Battery (X*E) where
  one := ((unit e X).and x.one).mono fun _ k => k.1.trans k.2
  rank := by
    filter_upwards [x.rank, e.rank] with i u v
    exact ((d.g i).isRank.tensor ..).trans
      ((congrArg₂ (· * ·) u v).trans (mul_one _))

variable {X : Cord d}

lemma thrifty (x : X.Thrifty) : (X*E).Thrifty := by
  filter_upwards [unit e X,x] with i u v
  rw [u]; exact v

lemma loss (A B : X.Cut) :
    (X*E).loss (X.frame E A) (X.frame E B) = X.loss A B := by
  apply Bud.lot_congr
  filter_upwards [unit e X, e.rank] with i u v
  have g := (d.c i).gap_wr (A i) (B i) (E.wire i)
  change (d.c i).rank (E.wire i) = 1 at v
  rw [v, mul_one] at g
  exact congrArg₂ _ g (congrArg (_ * ·) u)

lemma close {A B : X.Cut} (h : X.Close A B) :
    (X*E).Close (X.frame E A) (X.frame E B) :=
  ⟨(loss e _ _).trans h.1, (loss e _ _).trans h.2⟩

end Backup

open PIT Ministry Worth Custodian Supply Filter

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L} {r : PIT.Station I}
  {Q : Floor r h e}

namespace Current

variable {allows : Province l → Prop}
  (k : Current Q allows) [PrintingKit]
  {d : Bool} {F : Filament I} (f : F.Red (wing r s d))
  {D : Cord (table Q).d} (u : Tariff.Battery D)
include k f u

local notation "X" => Atlas.wire (table Q) F

omit f in
lemma loss_battery (A B : (X * D).Cut) {G : Filament I} (g : G.Red (wing r s d))
    (hg : F.m = G.m) :
    (X*D).loss A B =
      Bud.lot r.U (fun i => gap (A i) (B i) / ((Q.unary d).coin G.a).unit i) := by
  apply Bud.lot_congr
  filter_upwards [Backup.unit u X, (k.billed g).coin] with i ui ci
  have same : (X).unit = ((table Q).wire G).unit := congrArg r.unit hg
  exact congrArg (_ / ·) ((congrArg (_ * ·) (ui.trans (congrFun same _))).trans ci)

variable {a : e.P.O.Fee}

lemma max (ha : e.P.O.Valid a) (B : (X*D).Cut) {δ : ℝ}
    (b : (X*D).loss ((X).frame D ((ask Q d F).pay (here s e.P a))) B
       < (table Q).d.bill δ) :
    ((Q.unary d).coin F.a).max δ
      (fun i => gap (((Q.unary d).panel a).withWr F.a D.wire i) (B i)) := by
  have g := ((Backup.thrifty u (k.thrifty f)).left (Backup.close u (k.close f ha)).2 B).trans b.le
  rw [k.loss_battery u _ _ f rfl] at g
  exact Bud.lot_le.mp g

lemma charge (ha : e.P.O.Valid a) (A : (X*D).Cut)
    {G : Filament I} (g : G.Red (wing r s d)) (hg : F.m = G.m) :
    (X*D).loss A ((X).frame D ((ask Q d F).pay (here s e.P a))) =
      Bud.lot r.U (fun i =>
        (Q.unary d).charge F.a a D.wire A i / ((Q.unary d).coin G.a).unit i) :=
  let pos := Backup.thrifty u (k.thrifty f)
  (pos.congr (pos.refl A) (Backup.close u (k.close f ha))).trans
    (k.loss_battery u _ _ g hg)

omit u

lemma recover {G H : Filament I}
    (g : G.Red (wing r s d)) (z : H.Red (wing r s d)) (hx : H.m = F.m)
    {b : e.P.O.Fee} (ha : e.P.O.Valid a) (hb : e.P.O.Valid b)
    (r : (Q.unary d).Recovers F.a G.a H.a a b) :
    (ask Q d F).Wins (ask Q d G) (ask Q d H)
      ((table Q).mul F G H) (here s e.P a) (here s e.P b) := by
  intro ε he
  obtain ⟨δ,hd,o⟩ := r _ he
  refine ⟨δ,hd,?_⟩
  intro D E u v B _ h A
  have c := o D.wire E.wire A B u.rank v.rank
    (k.instruments.live.mono fun _ l => l.sal _) (k.max g v hb B h)
  rw [k.charge f u ha A f rfl,
    show here s e.P a + here s e.P b = here s e.P (a+b) from rfl,
    k.charge z (Backup.tensor v u) (ha.add hb) _ f hx, ← sub_le_iff_le_add', ← Bud.lot_sub]
  simp_rw [← sub_div]
  exact Bud.lot_le.mpr c

end Current

lemma Vista.shifted (v : Vista e) (s₀ : e.P.O.Sound) (w : e.P.O.Free)
    {g y} (p : v.g.Shifted (y/2) g) :
    ∃ a, e.P.O.Live (y • v.u) a ∧ here s e.P a = g := by
  obtain ⟨_,c,p,_,hc,rfl⟩ := p
  obtain ⟨a,h,rfl⟩ := v.paid p
  have k := h.add (w.live h.wide) s₀
  rw [add_zero, ← add_smul, add_halves] at k
  exact ⟨_, k.shift s₀ hc,rfl⟩

theorem Current.trades
    {allows : Province l → Prop} (k : Current Q allows)
    [PrintingKit] [RecoveryKit] {v : Vista e} {H : Qty}
    (p : hue Q false H = v.u) {x y : ℚ} {F G : Filament I}
    (t : House.Route (s := s) (r := r) H x y F G) :
    (stage Q allows).Trades v x y F G where
  blend := k.blend (d := false) t.root t.add t.total t.fits
  wins _ hf hg := by
    have d := k.paid.good false
    obtain ⟨a,ha,rfl⟩ := v.paid hf
    obtain ⟨b,hb,rfl⟩ := v.shifted d.sound d.free hg
    apply k.recover (d := false) t.root t.add t.total rfl ha.valid hb.valid
    exact RecoveryKit.recovers d (k.joint t.root t.add t.total t.fits)
      (k.steady t.root) (k.steady t.add) ha.valid
      (by rw [k.color (d := false) t.add, hue_width p t.plus]; exact hb)

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
