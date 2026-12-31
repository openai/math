module

public import OAI.NumberTheory.Langlands.LatticeModifications.Patchwork.Mount.Loom
public import OAI.NumberTheory.Langlands.LatticeModifications.Patchwork.Mount.Route
public import OAI.NumberTheory.Langlands.LatticeModifications.Patchwork.Surgery
public import OAI.NumberTheory.Langlands.LatticeModifications.Patchwork.Mount.Seam
public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Contract
public import OAI.NumberTheory.Langlands.LatticeModifications.SiestaLaw.BridgeLaw

/-!
# Sew a three-lane route

Station/gear authenticity assertions here hold literally annually
(a.e.), in the indicated sewn years.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Patchwork


open Filter Supply Vacuum Easel Dust PIT Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {U : UFrame I}

abbrev Fibres (x : Years K T) :=
  ∀ i, Weave (x i).bench.N Badge

namespace Mount
variable (p : Mount U) (x : Years K T) (m n : T.Records)
  (r : I → RateCard) (w : Fibres x) (vol : (Col → ℝ) → ℝ)

structure Stitch : Prop where
  valid : p.Valid
  equipped : ∃ buttons, x.Equipped U buttons
  spigot : ∀ᶠ i in U.f, Spigot.Supply (x i).bench.rank
  records : ∀ᶠ i in U.f,
    (m i).tray = ({p.a} : Deck U).tray i ∧ (n i).tray = p.all.tray i ∧
    (m i).Sound ∧ (n i).Sound ∧ (n i).Enlarges (m i)
  rate : ∀ᶠ i in U.f, ∀ t ∈ (m.kit i).tokens, (∃ n b, t.kind = .mark n b) →
    (m i).scale.factor t = (r i).scale.factor t
  old : ∀ᶠ i in U.f, ∃ b : Book (x i).bench.N Token,
    Book.Agrees (m.kit i).tokens ((m i).tray.weaveBook (w i)) b ∧
    b.Valid (m.kit i).tokens ∧
    (x i).gear (m i) = b.grade (m.kit i).tokens
  primed : p.scheme.Primed p.all p.tempo r (fun i => (x i).lamp.cost) w vol
  ashes : ∀ᶠ i in U.f, Fire.Ashes (p.all.epoch.inn i) ((p.all.tray i).shelf p.F)
    p.d r (fun j => (x j).lamp.cost) (fun j => (w j).b)

def sew : Sew x m where
  all i := (p.all.kit i).tokens
  b i := p.scheme.book (p.draft i) (w i)

abbrev scale (i : I) : Scale := p.scheme.scale (p.draft i) (r i)

/-- Certificate before going to venues. -/
structure Fit (d : Deck U) (k : T.Records) : Prop where
  seam : p.Seam n (p.scale r) d k
  legible : ∀ᶠ i in U.f, p.scheme.Legible (p.draft i) (k i).tray
  valid : ∀ᶠ i in U.f, ((p.sew x m w).b i).Valid (k.kit i).tokens
  writes : ∀ᶠ i in U.f, p.scheme.Writes (p.draft i) (k i).tray (w i).b ((p.sew x m w).b i)
  gear : ∀ᶠ i in U.f, ((p.sew x m w).y i).gear (k i) = p.scheme.gear (p.draft i) (w i) (k i).tray
  positive : Positive U k.kit p.F k.scale ((p.sew x m w).y.machine k).book
    (fun i => (x i).lamp.cost) vol

/-- Endpoint certificate on the route. -/
structure Edge [Serre.Available.{0}] (d : Deck U) (k : T.Records) : Prop extends
    p.Fit x m n r w vol d k where
  short_day : (p.sew x m w).y.ShortDay U (p.sew x m w).buttons p.dims d p.F k
  sheen :
    let a := ((p.sew x m w).y.stage U).bill p.F k
    a.Polished p.F.cone (p.F.light p.dims) ∧
    Nonempty (a.test.Pencil (p.F.degrees p.dims) (p.F.window p.F))

end Mount

structure Weal [Serre.Available.{0}] {p : Mount U} {x : Years K T} {m : T.Records}
    (z : p.Route x m) (n : T.Records)
    (r : I → RateCard) (w : Fibres x) (vol : (Col → ℝ) → ℝ) : Prop where
  years : z.y = (p.sew x m w).y
  buttons : HEq z.buttons (p.sew x m w).buttons
  start : p.Edge x m n r w vol {p.a} m
  ab : p.Edge x m n r w vol p.ab z.ab
  mid : p.Edge x m n r w vol {p.b} z.mid
  bc : p.Edge x m n r w vol p.bc z.bc
  dst : p.Edge x m n r w vol {p.c} z.dst

class SewLaw : Prop where
  route [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K]
    {T : Theme I} {U : UFrame I} {p : Mount U} {x : Years K T} {m n r w vol} :
    p.Stitch x m n r w vol → ∃ z : p.Route x m, Weal z n r w vol

end OAI.NumberTheory.Langlands.LatticeModifications.Patchwork
