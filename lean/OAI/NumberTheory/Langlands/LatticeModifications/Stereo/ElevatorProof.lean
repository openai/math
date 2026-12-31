module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Elevator
public import OAI.NumberTheory.Langlands.LatticeModifications.ChartKit
import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.BeaconProof
import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Louder

/-!
# Speaking in unison through record enlargement
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open Filter _root_.Topology Supply PIT Anchor Almanac Emission Cuisine.Tide
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {s : g.Shop}
  {I J : Type} {W : I → WireSys B.N} {Y : J → WireSys B.N}
  {U : UFrame I} {V : UFrame J}


variable [Serre.Available.{0}]

omit [Serre.Available.{0}] in
private lemma heq_jump {A : Ac} [Abel A] {X Y : A} (e : X = Y)
    {p : Sb X} {q : Sb Y} (h : p ≍ q) :
    (ULPlan.jump X Y).push p = q := by
  subst Y
  simp [eq_of_heq h]

private lemma vote_jump {H : I → Heart} {X Y : ∀ i, (H i).C}
    (e : ∀ᶠ i in U.f, X i = Y i)
    (hx : (Heart.plan U H).ok X) (hy : (Heart.plan U H).ok Y)
    {p : ∀ i, Sb (X i)} {q : ∀ i, Sb (Y i)}
    (h : ∀ᶠ i in U.f, p i ≍ q i) :
    (ULPlan.rankedJump e).hom.push (Table.vote ⟨U,H,X⟩ p) =
      Table.vote ⟨U,H,Y⟩ q := by
  let P := Heart.plan U H
  let f := fun i => ULPlan.jump (X i) (Y i)
  change (P.totalMap X Y f).push _ = _
  apply (P.totalIso Y hy).hom_monic.push_injective
  rw [← Mor.seq_push, P.totalMap_hom X Y hx hy, Mor.seq_push]
  rw [Table.push ⟨U,H,X⟩ hx p, Table.push ⟨U,H,Y⟩ hy q,
    ← P.sub_push]
  exact P.sub_congr_ae _ ((e.and h).mono fun _ i => heq_jump i.1 i.2)

variable [Dust.ChartKit] {K : Career s U W} {f : Face} {m : (B.theme S W).Records}

private lemma speak
    (h : Rise U K.f K.m f m) (r : K.Runs) (r' : (K.extend f m).Runs)
    (t : Buoy I B.N.op)
    (v : t.Valid K.lot) (v' : t.Valid (K.extend f m).lot)
    (e : climbs K.years K.m m U (t.batch K.lot))
    (x : (K.radio t).Cut) (y : ((K.extend f m).radio t).Cut)
    (eq : ∀ᶠ i in U.f, x i ≍ y i) :
    (climb e).hom.push ((K.radio t).speak U x) =
      ((K.extend f m).radio t).speak U y := by
  apply vote_jump (H := K.lot.H) e v.holds v'.holds
  filter_upwards [h.larger, r.keyed, eq,
    v.focal.allowed.valid, v.focal.plain, r.sound, r'.sound] with i hi hk eq sub pl s s'
  exact (K.radio t i).louder hk s s' hi sub pl eq

omit [Dust.ChartKit] [Serre.Available.{0}] in
private lemma exists_eq {r r' : I → Sigils} (e : ∀ᶠ i in U.f, r i = r' i)
    (x : Remote S W r) :
    ∃ y : Remote S W r', ∀ᶠ i in U.f, x i ≍ y i := by
  apply U.eventually_exists.mp
  filter_upwards [e] with i hi
  rw [← hi]
  exact ⟨_, .refl _⟩

omit [Dust.ChartKit] [Serre.Available.{0}] in
private lemma mic_put {X Y Z : Type*}
    [Lattice X] [Lattice Y] [OrderTop X] [OrderTop Y]
    [MetricSpace X] [MetricSpace Y] [GeneralizedBooleanAlgebra Z]
    {p : Z → X} {q : Z → Y} {Ω : Z} {x y}
    (a : Heard p Ω x) (b : Heard q Ω y)
    {f : X → Y} (h : Mic f) (e : ∀ i, f (p i) = q i) :
    f x = y := by
  have g := (h.heard ..).mp a
  rw [funext e] at g
  exact tendsto_nhds_unique g b

private lemma agree
    (h : Rise U K.f K.m f m) (r : K.Runs) (r' : (K.extend f m).Runs)
    {t : Buoy I B.N.op}
    (v : t.Valid K.lot) (v' : t.Valid (K.extend f m).lot)
    (e : climbs K.years K.m m U (t.batch K.lot))
    {p : Plaque S → (K.radio t).Cut}
    {x y} (sa : (K.radio t).Says U p x)
    (sa' : ∀ q : Plaque S → ((K.extend f m).radio t).Cut, (∀ Ω, ∀ᶠ i in U.f, p Ω i ≍ q Ω i) →
      ((K.extend f m).radio t).Says U q y) (Ω) :
    (climb e).hom.push (x Ω) = y Ω := by
  have en := K.extend_note h r' 0 0 v.focal.toLit
  choose q eq using fun Ω => exists_eq (en.mono fun _ h => congrArg Shipment.w h) (p Ω)
  let i := climb e
  have mic := Mic.push i
  have a := mic_put (sa Ω) (sa' q eq Ω) mic
    (fun ω => speak h r r' _ v v' e (p ω) (q ω) (eq ω))
  exact a

variable [GenericKit.{0}] [VelocityKit.{0}]

theorem elevator (s : g.Shop) : Elevator s := by
  constructor
  · intro I W U K f m wide μ ν x y M r h l n a t v d v' e Ω
    have := l.runs.ci
    have u : K.Covers wide t.toSticker := ⟨d,v.focal⟩
    apply agree h l.runs n.runs v v' e (l.voices t d v _ (l.reads u)) _ Ω
    intro q eq
    apply n.voices t d v'
    intro ω
    obtain ⟨_,good⟩ := l.audited _ u
    obtain ⟨_,good'⟩ := n.audited _ ⟨d,v'.focal⟩
    exact Encore.copy (M := M) good (v.focal.toLit.inFrame ..)
      (K.extend_note h n.runs _ _ v.focal.toLit) good' a (l.reads u ω) (eq ω)
  · intro I U o l a K f m wide μ ν x y T T' b w α w' β h g g' mir t v d v' e Ω
    have := g.runs.ci
    choose p hp using fun Ω => (K.offer T b t.toSticker).exists_earns U Ω
    apply agree h g.runs g'.runs v v' e (g.says d v p hp) _ Ω
    intro q eq
    apply g'.says d v'
    intro ω
    refine Replay.earns (φ := .id U) (f := K.f) ?_
      (g.redeemed ⟨d,v.focal⟩).invests
      (g'.redeemed ⟨d,v'.focal⟩).invests (hp ω) (eq ω)
    filter_upwards [mir, v.focal.toLit.inFrame K.tray b.x b.z,
      K.extend_note h g'.runs b.x b.z v.focal.toLit] with i t u e
    exact ⟨t,u,e⟩
  · intros; apply speak <;> assumption

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
