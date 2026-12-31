module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Hatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Moonbow

/-! # Lunar motion at one station -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open scoped Ac
open PIT Supply Filter Cuisine Emission Tube Antennas Gear Stereo ArithmeticShtukas Jewel _root_.CategoryTheory
open scoped Stores

namespace Dock

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {M : Type} [GeneralizedBooleanAlgebra M]
  {t : Twin} {σ : Tide.Strait t} {s : ℕ → ℕ}
  {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
  {m : S.Records} {h : Perch x U t.fx t.fy m}
  {p : x.Buttons} {r : Recipe U (x.lamp m) M}
  (H : h.Listed p s σ r)

open Atoll

variable (Ω : M) [Stores] {l : Aglet I} (e : h.Moon l)
include e

theorem reel (v v' : h.seed) (q q' : h.tX.Packet)
    (hot : Cache.Open σ.left (labelX h v q)) (eq : labelX h v q = labelX h v' q')
    (mass : massX h v q = massX h v' q') :
    Nonempty (Cockle (car H Ω l) (car H Ω l) v q v' q' (𝟙 _) Rod.Self) := by
  obtain ⟨_,g⟩ := (DaylightLaw.lighted H Ω).rayY
  obtain ⟨j⟩ := (MicLaw.current H.valid.gy).dial g.ok
  have song := FlatLaw.own j Rod.Self H.valid.gy (DaylightLaw.sunny g.white) Rod.Self.refl
  have reg := regL H (upright _ _ _ _ j) g.white (AF.Exact.id _) (pin h)
  have calm := (soundL H).calm (rigL H) reg
    (fun _ _ _ h g => ⟨garden_legal h g,fun _ => h⟩)
  obtain ⟨d⟩ := even_till (b := (L H).b) (p := q) (p' := q') calm.bank calm.left
    v.grown v'.grown hot eq mass
  exact hatch H H Ω song reg reg e e
    ((d.slip false reg calm.board calm.count ⟨hot,v.grown,e.root⟩).solo (fun _ => unison.id _))

theorem roll (b : Aglet I) (e' : h.Moon b) (eq : l.width = b.width)
    (R : Region (x.machine m)) (le : ∀ᶠ i in U.f, R i ≤ h.gapX i) (bank : BankZone U R)
    (v : h.seed) (hot : Cache.Open σ.left (labelX h v (unitX h))) :
    Nonempty (Pearl (car H Ω l) (car H Ω b) v (unitX h) R) := by
  obtain ⟨_,g⟩ := (DaylightLaw.lighted H Ω).rayY
  obtain ⟨j⟩ := (MicLaw.current H.valid.gy).dial g.ok
  have ok := visa_ok h.ey U t.fy m false
  obtain ⟨z,s⟩ := FlatLaw.own j Rod.Self H.valid.gy
    (DaylightLaw.sunny g.white) Rod.Self.refl ok ok
  let a := upright _ _ _ _ j
  let o := visa h.ey U t.fy m false
  have reg := regL H a g.white (AF.Exact.id _) o
  obtain ⟨w,n,r⟩ := moonbow H e e' eq bank
  let dance := lunarWaltz (a := a.flute o) n r
    ((le.and H.valid.layout).mono (fun _ h => h.1.trans h.2.gapX_le))
    (fun _ _ _ g => ⟨g,nofun⟩)
  have order : (L H).b.Order (a.flute o) v.grain (unitX h) (l.root _) :=
    ⟨hot,v.grown,e.root⟩
  exact ⟨_,_,_,_,z.A,s.left,reg.high e.root,reg.high e'.root,(unisonBeat a).gate o o,
    (dance.slip false reg (soundL H).right (soundL H).count order).solo (fun _ => unison.id _),
    w,n,r,(dance.surf false reg (soundL H).right order).haul_valid,rfl⟩
