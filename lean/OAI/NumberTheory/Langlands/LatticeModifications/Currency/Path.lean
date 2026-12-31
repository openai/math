module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal.Plays.Walk
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Venue
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Pose.Canonical
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Future
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Pose.Localize

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Emission Supply PIT Pair Pair.Illum DG Exchange.Borealis

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {U : UFrame I}
variable {e : Spool f U} {c : Seal.Mode}
  {F G : Face} {m : f.records I}
  {u v : Qty → Prop} {Z : Type} [GeneralizedBooleanAlgebra Z]
variable (x : Bare e F m c u) (y : Bare e G m c v)

def InTube (P : Price x.hall.cat) : Prop :=
  ∃ z ∈ x.O.L.tube, P = x.O.venue.P.price z

def Payment (d : Deal y.hall x.hall Z)
    (χ : x.hall.cat → ℂ) (ψ : y.hall.cat → ℂ) : Prop :=
  ∃ (p : Pose (.id _) x.venue.batch) (q : Pose (.id _) y.venue.batch)
    (k : Imprint p.wire q.wire Z),
    p.Good ∧ q.Good ∧ p.Paired q k d.swap.batch ∧
    InTube x p.price ∧ InTube y q.price ∧
    p.CQuoted (f.bank U) χ ∧ q.CQuoted (f.bank U) ψ

abbrev Form :=
  (x.hall.cat → ℂ) →ₗ[ℂ] (y.hall.cat → ℂ) →ₗ[ℂ] ℂ

/-- Pairing specification for a single mask. We don't prescribe unrelated
values like evaluations with non-additive inputs outside the paying span.
See the Path card especially W1. -/
structure Path (d : Deal y.hall x.hall Z) (Ω : Z) (b : Form x y) : Prop where
  pose {p : Pose (.id _) x.venue.batch} {q : Pose (.id _) y.venue.batch}
      {k : Imprint p.wire q.wire Z} :
    p.Good → q.Good → p.Paired q k d.swap.batch →
    InTube x p.price → InTube y q.price →
    ∀ {χ ψ}, p.CQuoted (f.bank U) χ → q.CQuoted (f.bank U) ψ →
      ColorReading p.station q.station k (f.bank U) Ω χ ψ (b χ ψ)
  booth {g : Booth x.hall.batch} {h : Booth y.hall.batch} :
    g.Good → h.Good → ∀ {χ ψ}, CQuoted g.station (f.bank U) χ → CQuoted h.station (f.bank U) ψ →
      ColorReading g.station h.station (imprint g h d.swap.batch)
        (f.bank U) Ω χ ψ (b χ ψ)

variable {x y}

omit [Serre.Available] [Db.Law] in
lemma CQuoted.additive {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] {b : Base S}
    {s : Format} {x : Station b s} {bank : Bank S} {χ} (h : CQuoted x bank χ) :
    IsCharge χ := by
  obtain ⟨⟨_,hx⟩,⟨_,hy⟩⟩ := h
  exact fun _ _ _ a => Complex.ext (hx.range.1 a) (hy.range.1 a)

theorem pose_good (play : x.hall.Plays)
    {p : Pose (.id _) x.venue.batch} (gp : p.Good) : p.station.Good :=
  gp.station_good play.batch e.shared.bank

variable {d : Deal y.hall x.hall Z}

omit [GeneralizedBooleanAlgebra Z] in
theorem Payment.additive {χ ψ} (pay : Payment x y d χ ψ) : IsCharge χ ∧ IsCharge ψ := by
  obtain ⟨p,q,_,_,_,_,_,_,qx,qy⟩ := pay
  exact ⟨CQuoted.additive (x := p.station) qx, CQuoted.additive (x := q.station) qy⟩

section
variable {g : Booth x.hall.batch} {h : Booth y.hall.batch}
    {χ : x.hall.cat → ℂ} {ψ : y.hall.cat → ℂ}

omit [GeneralizedBooleanAlgebra Z] in
theorem Payment.canonical (hg : g.Good) (hh : h.Good)
    (pg : InTube x g.price) (ph : InTube y h.price)
    (qx : CQuoted g.station (f.bank U) χ) (qy : CQuoted h.station (f.bank U) ψ) :
    Payment x y d χ ψ :=
  ⟨Pose.canonical g, Pose.canonical h, _,
    Pose.canonical_good (v := x.venue.batch) g hg,
    Pose.canonical_good (v := y.venue.batch) h hh,
    Pose.canonical_paired .., pg, ph,
    (Pose.canonical_cquoted (v := x.venue.batch) g).mpr qx,
    (Pose.canonical_cquoted (v := y.venue.batch) h).mpr qy⟩

theorem Path.agree {Ω b} (hb : Path x y d Ω b) (play : d.Plays (f.bank U))
    (hg : g.Good) (hh : h.Good)
    (qx : CQuoted g.station (f.bank U) χ) (qy : CQuoted h.station (f.bank U) ψ) :
    b χ ψ = d.color (f.bank U) Ω ψ χ :=
  (hb.booth hg hh qx qy).unique qx qy (play.canonical hg hh qx qy Ω).1

theorem Path.canonical {Ω b} (hb : Path x y d Ω b) (play : d.Plays (f.bank U))
    (hg : g.Good) (hh : h.Good)
    (pg : InTube x g.price) (ph : InTube y h.price)
    (qx : CQuoted g.station (f.bank U) χ) (qy : CQuoted h.station (f.bank U) ψ) :
    Payment x y d χ ψ ∧ b χ ψ = d.color (f.bank U) Ω ψ χ :=
  ⟨Payment.canonical hg hh pg ph qx qy, hb.agree play hg hh qx qy⟩

end

theorem Path.unique {Ω b b'} (hb : Path x y d Ω b) (hb' : Path x y d Ω b')
    {χ ψ} (pay : Payment x y d χ ψ) :
    b χ ψ = b' χ ψ := by
  obtain ⟨_,_,_,gp,gq,h,pp,pq,qx,qy⟩ := pay
  exact (hb.pose gp gq h pp pq qx qy).unique qx qy (hb'.pose gp gq h pp pq qx qy)

theorem Path.unique_span {Ω b b'} (hb : Path x y d Ω b) (hb' : Path x y d Ω b')
    (cross : ∀ {χ ψ χ' ψ'}, Payment x y d χ ψ → Payment x y d χ' ψ' → Payment x y d χ ψ')
    {χ ψ}
    (hx : χ ∈ Submodule.span ℂ {χ | ∃ ψ, Payment x y d χ ψ})
    (hy : ψ ∈ Submodule.span ℂ {ψ | ∃ χ, Payment x y d χ ψ}) :
    b χ ψ = b' χ ψ := by
  refine LinearMap.eqOn_span ?_ hy
  rintro w ⟨_, hw⟩
  change b.flip w χ = b'.flip w χ
  refine LinearMap.eqOn_span ?_ hx
  rintro v ⟨_, hv⟩
  exact hb.unique hb' (cross hv hw)

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
