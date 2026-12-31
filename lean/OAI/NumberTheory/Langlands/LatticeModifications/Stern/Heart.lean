module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Registry
public import OAI.NumberTheory.Langlands.Cuts.CohExact
import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Rules
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Flow

/-!
# Common hearts

For each phase tolerance we can find prices on the venue eventually
narrowing all positive records, including their cones. In particular
any finite diagram reads in a common heart, the records monic there.
A record already narrowed stays narrowed when slit as in `Active.step`,
by periodicity.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stern

open _root_.CategoryTheory DG Lab Probe _root_.Filter
open Supply PIT Emission Oriel XP
open scoped Ac

section
variable {C : TriCat.{0}} {X Y Z U : C}

/-- The arrow lies in this band along with its cone. -/
structure Thin (P : Price C) (a b : ℝ) (f : X ⟶ U) : Prop where
  source : P.Ioc a b X
  target : P.Ioc a b U
  cone : ∃ V, ∃ g : U ⟶ V, C.tri f g ∧ P.Ioc a b V

variable {P : Price C} {a b : ℝ} {f : X ⟶ U}

theorem Thin.monic (h : Thin P a (a+1) f) :
    (.heart f : @Mor (P.heart a) ⟨_,h.source⟩ ⟨_,h.target⟩).Monic := by
  obtain ⟨_,_,t,k⟩ := h.cone
  exact (Cuts.heart_monic t).mpr k.2

theorem Thin.slit (h : Thin P a b f)
    {i : Y ⟶ X} {p : X ⟶ Z} {j : Z ⟶ X} {q : X ⟶ Y}
    (t : C.tri i p) (u : C.tri j q) :
    Thin P a b (i ≫ f) := by
  obtain ⟨y,z⟩ := period_range P.toCuts t.ext u.ext h.source h.source
  obtain ⟨_,_,r,v⟩ := h.cone
  obtain ⟨_,_,s⟩ := C.cone (i ≫ f)
  have l := t.oct_ext r s
  exact ⟨y, h.target, _,_,s, P.high_ext l z.1 v.1, P.low_ext l z.2 v.2⟩
end

/-- Eventually any positive record, over any seed in the venue,
is narrow (phase tolerance fixed in advance). -/
def CommonHearts : Prop :=
  ∀ [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {t : Narrow x} {U F a m b s}, t.Backed U F a m b s →
  ∀ (c : Seal.Mode) (e : ℝ), 0 < e →
  ∃ l : Filter F.cone.tube, l.NeBot ∧
    ∀ ⦃w P X⦄ ⦃f : X ⟶ seed (x := x) U F m c w⦄, Pos U F m c w P f →
      ∀ᶠ v : F.cone.tube in l, Thin ((x.venue U c F m).P.price v) (-e) e f

private theorem focus {ι σ : Type} [Fintype σ] {d : σ → ℕ}
    [PricingAPI] {L : Lab ι} {V : Venue L} {s : Stencil σ ι}
    {M : Metal} {j : Light V.C M d} {r : ℝ}
    (h : Light.Shines j L s V.P.price r) (m : M.Good) (c : s.Covers L)
    {e : ℝ} (he : 0 < e) :
    ∃ l : Filter L.tube, l.NeBot ∧
    ∀ ⦃X Y : V.C.Obj⦄ ⦃f : X ⟶ Y⦄, Bright j f →
      ∀ᶠ v : L.tube in l, Thin (V.P.price v) (-e) e f := by
  choose z _ hz hz' using fun a => h.narrow m c a he
  let l := map (fun a => (⟨_,hz a⟩ : L.tube)) atTop
  have nar {X} (x : j.Lit X) : ∀ᶠ v : L.tube in l, (V.P.price v).Ioc (-e) e X := by
    obtain ⟨b,hb⟩ := eventually_atTop.mp x
    refine eventually_map.mpr ((eventually_ge_atTop b).mono ?_)
    exact fun a ha => hz' a _ (fun _ hu => hb _ (ha.trans hu))
  refine ⟨l,by unfold l; infer_instance,?_⟩
  intro X Y f b
  obtain ⟨_,_,t⟩ := V.C.triCat.cone f
  filter_upwards [nar b.source, nar b.target, nar (b.cone t)] with _ x y k
  exact ⟨x,y,_,_,t,k⟩

-- Composite evaluations.
set_option backward.isDefEq.lazyProjDelta false

theorem commonHeartsAssembly [CastLaw] [Service] [OpenWater] [HarborCore]
    [MonocleAPI] [CanvasLaw] [DayLaw] [HoodAPI] :
    CommonHearts := by
  intro _ I K _ T x t U F a m b s hb c e he
  obtain ⟨_,_,_,k,-,grow⟩ := (HoodAPI.hood hb).wheel
  have pr := hb.choose_spec.age.polished.toProduction
  have g := (Oriel.bare x U F m).studio.heart.master.toGood
  obtain ⟨l,ne,n⟩ := focus (V := x.venue U c F m) (pr.valid.shines c g k.cal.pencil)
    g.metal k.covers he
  refine ⟨l,ne,?_⟩
  intro w P X f p
  let D := flowing c w k.cal.pencil pr grow g (pr.valid.sightline c g).some
  apply n
  change Bright D.lamp f
  filter_upwards [D.has_slot hb, D.wide.eventually (high_iff.mp (pos_iff.mp p))]
    with t z h
  exact back_green (D.through t) ((h (viewer D.good D.sight z) rfl).green D.good)

theorem CommonHearts.rigid (ch : CommonHearts)
    [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {t : Narrow x} {U F a m b s} (hb : t.Backed U F a m b s)
    {c : Seal.Mode} {w w' P Q X Y}
    {f : X ⟶ seed (x := x) U F m c w} {g : Y ⟶ seed (x := x) U F m c w'}
    (p : Pos U F m c w P f) (q : Pos U F m c w' Q g) {i j : X ⟶ Y} :
    i ≫ g = j ≫ g → i = j := by
  obtain ⟨_,ne,h⟩ := ch hb c (1/2) (by norm_num)
  obtain ⟨_,hf,hg⟩ := ((h p).and (h q)).exists
  obtain ⟨_,_,r,_,l⟩ := hg.cone
  exact Cuts.lift_ext _ r (Cuts.low_mono _ l (by norm_num)) hf.source.1

end OAI.NumberTheory.Langlands.LatticeModifications.Stern
