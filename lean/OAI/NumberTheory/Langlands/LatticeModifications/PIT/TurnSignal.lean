module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Track
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SignalFog
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fog.Turnstile
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TariffJar
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StillJoin

/-!
Pulse square transport
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace Semaphore

open Track Tariff Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I} {s : Station I}
    {p : Lamps M} {k : Kite.Provider M} {m : I → Marker}

private abbrev unitCarry (p : Lamps M) {i : I} {X : Tokens} (f : EntryCoin M i X) :=
  Payload.carry (p i).eye.active ((p i).eye.map f) (tUnit _)

private theorem kick_swap {i} {A B C AB AC E}
    {f : EntryCoin M i B} {g : EntryCoin M i C}
    (h : (p i).eye.active.Commute ((p i).eye.map f) (unitCarry p g))
    (a : deg A + deg B = deg AB) (b : deg AB + deg C = deg E)
    (c : deg A + deg C = deg AC) (d : deg AC + deg B = deg E) :
    Tariff.kick (p i) A AB f ≫ₐ Tariff.kick (p i) AB E g =
      Tariff.kick (p i) A AC g ≫ₐ Tariff.kick (p i) AC E f := by
  have t := fee h a b c d
  unfold unitCarry at t
  rw [← kick_carry,← kick_carry,← Active.wr_seq,← Active.wr_seq] at t
  rw [← ((p i).eval.iso (tRUnit (M.V i A))).hom_isIso.cancel_left]
  change (p i).eval.map (tRUnit _).hom ≫ₐ _ = (p i).eval.map (tRUnit _).hom ≫ₐ _
  rw [← (p i).eye.active.wr_unit,← (p i).eye.active.wr_unit,t]

variable {Y A : I → Tokens} {x y : Qty} {e r t : ∀ i, Slip M i}

abbrev bar (p : Lamps M) (A : I → Tokens) (P : Plate p) :=
  fun i => P.cut i (A i)

/--
At a marked site with receipts, compare to the root beam at
some ordinary submark, with ordinary prices.
-/
theorem compare [Serre.Available.{0}] (w : Anchor s p k) (a : Site s x A m)
    (h : Extra s y Y) (white : s.F.White (x+y)) (c : Auth s Y e)
    (z : Fits s A m Y)
    (u : Auth s A r) (v : Auth s (addenda A Y) t)
    {f : Coins M Y} {g : Coins M (Tariff.base e)}
    (q : ∀ᶠ i in s.U.f, f i = g i ≫ₐ (e i).map (Y i)) :
    ∃ X l n,
      OrdMark s x X m ∧ s.Open X ∧ Fits s X m (Tariff.base e) ∧
      (∀ P : Plate p, Protected s k x P →
        (stampGauge s p m).Mobile l (bar p X P) (note P A r)) ∧
      (∀ Q : Plate p, Protected s k (x+y) Q →
        (stampGauge s p m).Mobile n (bar p (addenda X (Tariff.base e)) Q)
          (note Q (addenda A Y) t)) ∧
      (∀ᶠ i in s.U.f, beam p g X i ≫ₐ n i = l i ≫ₐ beam p f A i) := by
  let B := Tariff.base e
  have ex : ∀ᶠ i in s.U.f, ∃ j : Slip M i, j.Valid (A i) ∧
      (p i).eye.active.Commute ((p i).eye.map j.fee) (unitCarry p (g i)) := by
    filter_upwards [a.nonneg] with i hi
    obtain ⟨j,b,c⟩ := slip_apart (p i) (fun _ : Unit => unitCarry p (g i)) w.wealth hi
    exact ⟨j,b,c ()⟩
  let (i : I) : Nonempty (Slip M i) := ⟨r i⟩
  obtain ⟨j,hj⟩ := s.U.eventually_exists.mp ex
  let X := Tariff.base j
  have d : Auth s A j := hj.mono fun _ => And.left
  have ax := a.root w.toAdjusted d
  have b := h.root c
  have f₁ := fits_right z (base_sub c)
  have f₂ := fits_left f₁ (base_sub d)
  have src := fromBase a d
  have add := along a d f₁
  refine ⟨X,insertMap p X A (coins j),fun i =>
    insertMap p (addenda X B) (addenda A B) (coins j) i ≫ₐ
      insertMap p (addenda A B) (addenda A Y) (coins e) i,
    a.ord w.toAdjusted d, ax.use,f₂,fun P ha => ?_, fun Q ha => ?_,?_⟩
  · unfold bar; rw [← note_plain]
    exact src.mobile w ax a ha (plainAuth M (base_plain d)) u
  · have xb := ax.more w.toAdjusted b white f₂
    have ab := a.more w.toAdjusted b white f₁
    have ay := a.more w.toAdjusted h white z
    obtain ⟨_,g⟩ := ab.auth w.wealth
    have plain : ∀ᶠ i in s.U.f, ((addenda X B) i).Plain := by
      filter_upwards [base_plain d,base_plain c] with i h h'
      intro t k
      exact (Finset.mem_union.mp k).elim (h t) (h' t)
    unfold bar; rw [← note_plain]
    exact (add.mobile w xb ab ha (plainAuth M plain) g).seq ((after h c z).mobile w ab ay ha g v)
  · filter_upwards [c,hj,q,z.disj,f₁.disj,f₂.disj,src.gains,add.gains]
      with i hc hj hq dy db dx ds dt
    have y : beam p f A i =
        beam p g A i ≫ₐ insertMap p (addenda A B) (addenda A Y) (coins e) i := by
      unfold beam PIT.kick
      erw [hq,Slip.map,put_extra ⟨db,rfl⟩ (cat_left hc dy) (cat hc) ⟨dy,rfl⟩,
        Bench.Eye.map_seq]
    rw [y,← Mor.seq_assoc, ← Mor.seq_assoc]
    exact congrArg (· ≫ₐ _) (kick_swap hj.2 ds (deg_union db).symm (deg_union dx).symm dt).symm

variable [Serre.Available.{0}] {f : Coins M Y} {g : Coins M (Tariff.base e)}
    (w : Anchor s p k) (h : Extra s y Y) (c : Auth s Y e)
    (q : ∀ᶠ i in s.U.f, f i = g i ≫ₐ (e i).map (Y i))

include w h c q

theorem earn {P Q : Plate p}
    (white : s.F.White (x+y))
    (pr : Protected s k x P) (pt : Protected s k (x+y) Q)
    (d : CoinEarn s x P Q g)
    (a : Site s x A m) (z : Fits s A m Y)
    (u : Auth s A r) (v : Auth s (addenda A Y) t) :
    Ble s p m (fun i => (beam p f A i).push (note P A r i)) (note Q (addenda A Y) t) := by
  obtain ⟨X,_,_,b,o,n,l,r,e⟩ := compare w a h white c z u v q
  exact ((l P pr).edge (r Q pt) e).mp (d X m b o n)

variable {D ι : Type} [AddCommGroup D] {d : Duplex p D} {n : Heading D ι}
    {z : Entry I D}

omit w h in
theorem via
    (a : Outpost s d n k) (l : Lane s z Y) (r : d.Raises z.width z.yaw)
    (pay : ∀ {x b}, d.zone x b → ∀ j,
      CoinEarn s x (d.cut b j) (d.cut (b+z.yaw) j) g)
    (sharp : ∀ {x b}, n.live x b → n.live (x+z.width) (b+z.yaw) →
      ∀ A m, OrdMark s x A m → s.Open A → Fits s A m (Tariff.base e) →
      Sharp s m (beam p g A) (bar p A (d.hi b)) (bar p A (d.lo b))
        (bar p (addenda A (Tariff.base e)) (d.hi (b+z.yaw)))
        (bar p (addenda A (Tariff.base e)) (d.lo (b+z.yaw)))) :
    Signal s d n z f where
  lane := l
  raises := r
  pay z b f u v j :=
    earn a.toAnchor l.extra c q (a.rates.white (r _ _ z))
      (a.protect z j) (a.protect (r _ _ z) j) (pay z j) b f u v
  sharp {x b A m _ _} s t h f u v := by
    obtain ⟨X,_,_,mark,o,f,left,right,e⟩ := compare a.toAnchor h l.extra
      (a.rates.white (a.rates.zone t)) c f u v q
    have L j := left _ (a.protect (a.rates.zone s) j)
    have R j := right _ (a.protect (a.rates.zone t) j)
    have g := sharp s t X m mark o f
    exact ⟨(((L false).inf ((R true).pull (L true).clear e)).blur (L true)).mp g.mono,
      ((R false).blur ((R true).sup ((L false).push (R true).clear e))).mp g.epi⟩

end Semaphore

open Supply Track Tariff Semaphore
open scoped Ac

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {s : Station I}
    {Y : I → Tokens} {o : Office M D} {k : Kite.Provider M}
    {n : Heading D ι} {z : Entry I D} [Serre.Available.{0}]

theorem Outpost.pulse (a : Outpost s o.duo n k) (f : Pulse M Y) (z : Entry I D)
    (h : Rooted s o n z f) :
    (o.orders s s.Open n).Pulses s.U z f := by
  obtain ⟨p,u,v,t,e,c,g,q,l⟩ := h
  have path : Lane s z Y := ⟨p,t,u,v⟩
  refine Signal.pulses f (via c q a path l.raises l.earn ?_) a.full
  intro x b r t A m h u f
  have y := path.extra.root c
  have k : Site s x A m := ⟨h.toMark,u⟩
  have endMark : OrdMark s (x+z.width) (addenda A (Tariff.base e)) m := by
    refine ⟨(k.more a.toAdjusted y (a.rates.white (a.rates.zone t)) f).toMark, ?_⟩
    filter_upwards [h.plain,base_plain c] with i x y
    intro t h
    exact (Finset.mem_union.mp h).elim (x t) (y t)
  have earn := l.earn (a.rates.zone r) false A m h u f
  have mono := l.mono r t A m h u f
  obtain ⟨_,_,le,c₁,c₂⟩ := l.close _ _ r t
  exact ⟨mono, (stampGauge s o.lamp m).turnstile (beam o.lamp g A)
    _ (bar _ _ (o.duo.lo b)) _ _ earn mono (a.rates.kill t _ _ endMark)
    (c₁ _ _ h) (c₂ _ _ endMark) le⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
