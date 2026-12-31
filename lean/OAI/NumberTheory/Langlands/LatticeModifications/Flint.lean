module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glow
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.LatticeModifications.LensLimits
import Mathlib.Topology.Algebra.Order.Field

/-!
# Building foot pairings from daily relations on active global arrows
-/

@[expose] public section
noncomputable section

open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac

namespace Bench

variable {B : Bench} {K : Ac.{0}} [Tensor K]

abbrev Global (B : Bench) (G : TFun K B.N) (X Y : K) :=
  B.Arr (G X) (G Y)

def wrapLeft (B : Bench) (G : TFun K B.N) (Z : K) {X Y}
    (f : B.Global G X Y) : B.Global G (Z ⊗ₒ X) (Z ⊗ₒ Y) :=
  B.F.map (G.mul Z X).inv ≫ₐ B.A.wl (G Z) f ≫ₐ B.F.map (G.mul Z Y).hom

/-- Candidate daily relation. -/
abbrev Flint (B : Bench) (G : TFun K B.N) :=
  ∀ (X Y : K), B.Global G X Y → B.Global G X Y → Prop

variable {G : TFun K B.N} {H : Heart}

structure Bright (e : B.Eye H) (R : B.Flint G) : Prop where
  seq {X Y Z f f' g g'} : R X Y f f' → R Y Z g g' → R X Z (f ≫ₐ g) (f' ≫ₐ g')
  add {X Y f f' g g'} : R X Y f f' → R X Y g g' → R X Y (f+g) (f'+g')
  left (Z) {X Y f f'} : R X Y f f' → R _ _ (B.wrapLeft G Z f) (B.wrapLeft G Z f')

  rank {X Y f f'} : R X Y f f' → (len H.C).rk (e.map f) = (len H.C).rk (e.map f')

/-- Old wires used in `Emission.Projector.Blade`. -/
structure Full (e : B.Eye H) (G : TFun K B.N) : Prop where
  objects (X : H.C) :
    ∃ Z, ∃ s : Mor X (e.eval (G Z)), ∃ t : Mor (e.eval (G Z)) X, s ≫ₐ t = aid _
  spectator (W : B.N) :
    ∃ Z, ∃ s : B.Arr W (G Z), ∃ t : B.Arr (G Z) W, s ≫ₐ t = aid _ ∧ B.s.Supports ⊥ t
end Bench

namespace Lens

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
    {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
    {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)}
    {K : Ac.{0}} [Tensor K]
    {G : TFun K B.N} {G' : ∀ i, TFun K (B' i).N}
    {L : Lens e U e'}
    (k : L.From G G')
    (R : ∀ i, (B' i).Flint (G' i))

structure Alight : Prop where
  full : B.Full e G
  bright : ∀ᶠ i in U.f, (B' i).Bright (e' i) (R i)
  fixed (X Y) (a : Mor (e.eval (G X)) (e.eval (G Y))) :
    ∃ f, L.dawn (k.cross X) (k.cross Y) f = L.E.map a ∧
      ∀ᶠ i in U.f, R i X Y (f i) (f i)


open scoped Topology

section Dawn
variable {X Y : B.N} {X' Y' : ∀ i, (B' i).N}
    (x : L.Cross X X') (y : L.Cross Y Y')

theorem dawn_congr {f g} (h : ∀ᶠ i in U.f, f i = g i) :
    L.dawn x y f = L.dawn x y g := by
  unfold dawn Heart.Clasp.dawn
  rw [Heart.Clasp.map_congr _ _ (g := fun i => (e' i).map (g i)) (by
    filter_upwards [h] with i hi
    rw [hi])]

theorem dawn_rank (f) :
    Tendsto (fun i => (len _).rk ((e' i).map (f i))) U.f
      (𝓝 ((len _).rk (L.dawn x y f))) := by
  rw [dawn, Heart.Clasp.dawn, Length.rk_epic_seq _ (L.clasp x).iso.hom_epic,
    Length.rk_seq_monic _ _ (L.clasp y).iso.inv_monic]
  exact (U.ranked_transfers _).rk (L.clasp x).obj (L.clasp y).obj _

theorem dawn_add (f g) : L.dawn x y f + L.dawn x y g = L.dawn x y (fun i => f i + g i) := by
  simp only [dawn, Bench.Eye.map_add, Heart.Clasp.dawn_add]

end Dawn


def Sees (p : AF.Pairs L.E L.E) : Prop :=
  ∀ X Y f g, (∀ᶠ i in U.f, R i X Y (f i) (g i)) →
    L.Duo p (k.cross X) (k.cross Y) f g

variable {k R}

theorem Alight.sees (h : Alight k R) : ∃ p, Sees k R p := by
  let D X Y := L.dawn (k.cross X) (k.cross Y)
  let r X Y u v := ∃ f g, D X Y f = u ∧ D X Y g = v ∧ ∀ᶠ i in U.f, R i X Y (f i) (g i)
  refine Exists.imp (fun {p} hp X Y f g hfg => hp _ _ _ _ ⟨f,g,rfl,rfl,hfg⟩)
    (AF.Pairs.extend (L := L.E) (R := L.E) _ h.full.objects r ?_ ?_ ?_ ?_)
  · intro X Y a
    obtain ⟨f,eqn,hf⟩ := h.fixed X Y a
    exact ⟨f,f,eqn,eqn,hf⟩
  · rintro X Y Z _ _ _ _ ⟨f,g,rfl,rfl,hf⟩ ⟨f',g',rfl,rfl,hg⟩
    refine ⟨_,_,(dawn_seq ..).symm,(dawn_seq ..).symm,?_⟩
    filter_upwards [hf,hg,h.bright] with i hi hj hb
    exact hb.seq hi hj

  · rintro X Y _ _ _ _ ⟨f,g,rfl,rfl,hf⟩ ⟨f',g',rfl,rfl,hg⟩
    refine ⟨_,_,(dawn_add ..).symm,(dawn_add ..).symm,?_⟩
    filter_upwards [hf,hg,h.bright] with i hi hj hb
    exact hb.add hi hj
  · rintro X Y _ _ ⟨f,g,rfl,rfl,hf⟩
    apply tendsto_nhds_unique_of_eventuallyEq (dawn_rank ..) (dawn_rank ..)
    filter_upwards [hf,h.bright] with i hi hb
    exact hb.rank hi

variable {p : AF.Pairs L.E L.E} {X Y : K} {f g : ∀ i, (B' i).Global (G' i) X Y}

omit [Serre.Available] in
private theorem unwrap {B : Bench} {G : TFun K B.N}
    (Z : K) (f : B.Global G X Y) :
    (B.F.map (G.mul Z X).hom ≫ₐ B.wrapLeft G Z f) ≫ₐ B.F.map (G.mul Z Y).inv =
      B.A.wl (G Z) f := by
  unfold Bench.wrapLeft
  rw [← Mor.seq_assoc _ _ (B.A.wl _ f ≫ₐ _), ← AF.map_seq,
    IsoA.hom_inv, AF.map_aid, Mor.aid_seq, Mor.seq_assoc, ← AF.map_seq,
    IsoA.hom_inv, AF.map_aid, Mor.seq_aid]

theorem Sees.duoAt (h : Sees k R p) (a : Alight k R)
    (hf : ∀ᶠ i in U.f, R i X Y (f i) (g i)) (Z : K) :
    L.DuoAt p (k.cross X) (k.cross Y) (k.cross Z) f g := by
  have q := h _ _
    (fun i => (B' i).wrapLeft (G' i) Z (f i))
    (fun i => (B' i).wrapLeft (G' i) Z (g i)) (by
      filter_upwards [hf,a.bright] with i hi hb
      exact hb.left Z hi)
  simpa only [DuoAt, unwrap] using
    (((k.mul Z X).rel.duo p).seq q).seq ((k.mul Z Y).inv.rel.duo p)


theorem Gleam.ae {X Y : B.N} {X' Y' : ∀ i, (B' i).N}
    {x : L.Cross X X'} {y : L.Cross Y Y'} {f g f' g'}
    (h : L.Gleam p x y f g)
    (hf : ∀ᶠ i in U.f, f i = f' i)
    (hg : ∀ᶠ i in U.f, g i = g' i) : L.Gleam p x y f' g' := by
  intro _ _ z
  unfold Duo
  rw [dawn_congr _ _ (g := fun i => (B' i).A.wl _ (f i)) (hf.mono (by
      intro i hi; rw [hi]))]
  conv_rhs => rw [dawn_congr _ _ (g := fun i => (B' i).A.wl _ (g i)) (hg.mono (by
    intro i hi; rw [hi]))]
  exact h z

theorem Sees.gleam (h : Sees k R p) (a : Alight k R)
    (hf : ∀ᶠ i in U.f, R i X Y (f i) (g i))
    {t : ∀ i, (B' i).S.Region} (shade : L.Issues ⊥ t)
    (legal : ∀ᶠ i in U.f,
      (B' i).s.Supports (t i)ᶜ (f i) ∧ (B' i).s.Supports (t i)ᶜ (g i)) :
    L.Gleam p (k.cross X) (k.cross Y) f g := by
  classical
  let trim (i) (u : (B' i).Global (G' i) X Y) :=
    if (B' i).s.Supports (t i)ᶜ u then u else 0

  have good (i u) : (B' i).s.Supports (t i)ᶜ (trim i u) := by
    unfold trim; split
    · assumption
    · exact (B' i).s.supports_zero ..
  have ef : ∀ᶠ i in U.f, trim i (f i) = f i := legal.mono fun _ hi => ite_eq_left hi.1
  have eg : ∀ᶠ i in U.f, trim i (g i) = g i := legal.mono fun _ hi => ite_eq_left hi.2
  have ok : ∀ᶠ i in U.f, R i X Y (trim i (f i)) (trim i (g i)) := by
    filter_upwards [hf,ef,eg] with i hi he he'
    rwa [he,he']
  refine Gleam.ae ?_ ef eg
  intro W W' z
  obtain ⟨Z,s,t',st,ht⟩ := a.full.spectator W
  obtain ⟨u,v,sail,close⟩ := shade (k.cross Z) z t' ht
  exact (h.duoAt a ok Z).change st sail
    (fun i => (close i).1.commute (good i _) disjoint_compl_right)
    (fun i => (close i).2.commute (good i _) disjoint_compl_right)
    (fun i => (close i).1.commute (good i _) disjoint_compl_right)
    (fun i => (close i).2.commute (good i _) disjoint_compl_right)

end Lens
end OAI.NumberTheory.Langlands.LatticeModifications
