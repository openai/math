module

public import OAI.NumberTheory.Langlands.LatticeModifications.Subscribe
public import OAI.NumberTheory.Langlands.LatticeModifications.CrownSwing
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTExchangeAPI.ExchangeAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Diadem.Match

/-! Exchange tilt through the sunset palette. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

open Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab AG FieldSetup Scope.Quake

namespace Sunset.Tables

variable {l : S.Scope p}
variable {s : Sunset l} {q : l.Quake} {h : q.SoundWave}
variable {o : (s.diadem q h).Opens}
variable (H : (s.diadem q h).Header o)

abbrev shade (f : Face) (t : Schedule S.clock) :=
  H.edition (q.dyer h f (t.paint f))

variable {f v : Face} {a t : Schedule S.clock}

theorem Bank.left (m : Bank f a v t false) :
    ((s.ord q h).chamber (q.bankDial h false f a)).Into (shade H v t) (f.extendTo v) :=
  H.left _ _ _ rxExtend_nonneg (rxExtend_lit m.subset)
    (dyer_bank h false a t m.subset m.side m.color)

theorem Bank.right (m : Bank f a v t true) {O} (X : (s.ord q h).Cell O) (hx : H.On X) (x) :
    (shade H v t).price X (rx (f.extendTo v) x) =
      H.right X hx ((q.bankDial h true f a).width x ∘ ((s.diadem q h).rattle o).perm) :=
  H.blue _ X hx _ _ (dyer_bank h true a t m.subset m.side m.color x)

theorem Bank.valid (m : Bank f a v t false)
    (body : (s.ord q h).Body) (vh : H.Valid)
    (hd : ((s.ord q h).chamber (q.bankDial h false f a)).Valid)
    (bright : q.Brackets v (t.paint v)) :
    (shade H v t).Valid := by
  refine H.valid_edition _ body vh ?_ ?_ hd (m.left H)
  · obtain ⟨i⟩ := hd.nonempty
    exact ⟨⟨i, m.subset i.2⟩⟩
  · intro x hx
    apply (q.rise h).bright_split (fun _ => t.paint v x)
    exact fun _ => bright _ hx

variable {g : Face} {c : Schedule S.clock}

theorem Bank.meets (m : Bank f a v t false) (n : Bank g c v t true)
    (body : (s.ord q h).Body) (vh : H.Valid)
    (hd : (q.bankDial h false f a).Valid)
    (bright : q.Brackets v (t.paint v)) :
    H.Meets (q.bankDial h false f a) (q.bankDial h true g c)
      (shade H v t) (f.extendTo v) (g.extendTo v) where
  valid := m.valid H body vh (Ordnance.chamber_valid body hd) bright
  sends := fun _ => id
  «on» := id
  left := m.left H
  right := ⟨rxExtend_nonneg, fun _ => rxExtend_lit n.subset, n.right H⟩

end Sunset.Tables
namespace Sunset.Tables.Enamel

variable {l : S.Scope p}
variable {s : Sunset l} {b : s.Tables} {C : Census}
  (hb : b.Enamel C) (por : (l.setting Unit).Portrait)

include hb por

theorem wtReady (q : l.Quake) (h) (fit : s.Fits q) (div : q.Divided) :
    (s.ord q h).WTReady := by
  obtain ⟨k,-,-⟩ := hb.from_crown q h fit div
  exact ⟨inferInstanceAs (Subsingleton Unit), k.epoch.body, por⟩

open AG.Space

variable [BM (Space l.ground.k)] [Biv (Space l.ground.k)]
variable [Crossing p l.ground.k S.n S.Emb]
variable [Good (pt l.ground.k)] [MarkActionLaws p l.ground.k S.n S.Emb]
variable [WTProgram (l.roster Unit)]

theorem exchanges (w : Kollege) (mate : C.Mates w)
    [WTExchangeAPI (l.roster Unit) w] : b.Exchanges := by
  intro q h u f g v a c t fit div A B hd hd' bright
  have left := hb.wtReady por q h fit div
  have right := hb.wtReady por _ (h.bank true) (fit.bank true)
    (.inl (q.bank_ordinary true))
  obtain ⟨k,accept,tab⟩ := hb.from_crown q h fit div
  obtain ⟨H,ah,align⟩ := mate accept
  let D := s.diadem q h
  let r := D.rattle k.opens
  let z : r.Hot := ⟨(), u.data, D.rattle_some k.opens (i := ()) u⟩
  refine ⟨r.Responds id, ?_, ?_⟩
  · rintro x y ⟨hl,hs⟩
    exact hb.rattle_responds h k.opens fit x y hl hs
  intro j e
  have book : (b.table q h).book v (t.paint v) = (shade H v t).chart := by
    rw [tab]
    exact (align.chart _).symm
  rw [book]
  exact WTExchangeAPI.tilt (k := w) z (s.ord q h) (s.ord _ (h.bank true))
    ah left right (D.rattle_match k.opens)
    (fun _ _ _ => ⟨rfl,rfl⟩) hd hd'
    (A.meets H B left.body align.valid hd bright) j e

end Sunset.Tables.Enamel
end OAI.NumberTheory.Langlands.LatticeModifications
