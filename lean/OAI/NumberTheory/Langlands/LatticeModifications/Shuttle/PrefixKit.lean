module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Forecast
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Nest.Takeoff

/-!
# Acquire dressed prefixes and cash them
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG Supply PIT _root_.Filter Parking
open scoped Ac

section
variable {I : Type} {M : Machine I} {H : Hedge M}
    {A : Face} {s : Lot H} {G Z : I → Tokens}

structure Snow (A : Face) (s : Lot H) (G Z : I → Tokens) : Prop where
  sub : A ⊆ H.st.F
  usage : Usage H.st.U H.st.K A H.roles Z
  zero : ∀ᶠ i in H.st.U.f, (Z i).width = 0
  cover : ∀ a ∈ s.goods, ∀ᶠ i in H.st.U.f, a.w i ⊆ G i
  fresh : ∀ a ∈ s.goods, ∀ᶠ i in H.st.U.f, Disjoint (a.w i) (Z i)

namespace Snow

lemma schedule (sub : A ⊆ H.st.F) (stock : WellStocked H.st.U H.st.K H.st.F)
    (role : ManyRoles H.st.U H.roles)
    {g : I → Tokens} {c : ℕ → Col → ℚ}
    (ok : ∀ᶠ i in H.st.U.f, g i ⊆ (H.st.K i).tokens) (sp : BatchSpare H.st.U g)
    (supp : ∀ n, A.supports (c n)) (mono : Monotone c) (s : Lot H) :
    ∃ G Z T, (∀ᶠ i in H.st.U.f, g i ⊆ G i) ∧
      PrefixSchedule H.st.U H.st.K A H.roles G c Z T ∧ Snow A s G Z := by
  let := s.small.to_subtype
  obtain ⟨D,u,f⟩ := stock.inflating.usage_cover (W := fun x : s.goods => x.val.w)
    (fun x => (s.grown x.property).usage)
  let G := fun i => g i ∪ D i
  obtain ⟨Z,T,p⟩ := PrefixSchedule.build (G := G) (stock.face sub) role.has
    ((ok.and u.valid).mono fun _ i => Finset.union_subset i.1 i.2)
    (sp.union u.spare.batchSpare) supp (fun k => mono (Nat.le_succ k))
  have cv (a) (ha : a ∈ s.goods) : ∀ᶠ i in H.st.U.f, a.w i ⊆ G i :=
    (f ⟨a,ha⟩).mono fun _ i => i.trans Finset.subset_union_right
  refine ⟨G,Z,T,.of_forall fun _ => Finset.subset_union_left, p,
    sub,p.usage,p.width_zero,cv,fun a ha => ?_⟩
  exact ((cv a ha).and p.before).mono fun _ i => i.2.disjoint.mono_left i.1

def white (M : Machine I) (Z : I → Tokens) : Grain M.N where
  w := Z
  width := 0
  aux _ := tUnit _

variable (x : Snow A s G Z) (v : Viewer M)
include x

lemma good : (faceAt H A).Grown (white M Z) where
  usage := x.usage
  width :=
    { supports := fun _ _ => rfl
      current := x.zero.mono fun i hi => by
        change A.supports (Z i).width; rw [hi]; intro; intros; rfl
      le := x.zero.mono fun _ hi => hi.ge
      tendsto := tendsto_const_nhds.congr' (x.zero.mono fun _ hi => hi.symm) }
  bound := ⟨1,.of_forall fun i => (M.bench i).rank_unit.le⟩

lemma fits : Dress.Fits s (white M Z) := ⟨faceAt_le H x.sub _ x.good, x.fresh⟩

def suit : Outfit s v := x.fits.dress v (t := (white M Z).box)
  (.patch (.of_forall fun _ => ⟨⟨.refl _, fun _ => rfl, fun _ => .refl _⟩⟩))

lemma retains : (x.suit v).Retains A where
  width a := add_zero a.grain.width
  face a h := Dress.grown h x.good (x.fresh _ a.grown)

lemma full {w} (hi : s.High w) : (x.suit v).site.Full (-w) G Z where
  range := by
    rintro _ ⟨a,rfl⟩
    rw [neg_neg, (x.retains v).width]
    exact hi _ a.grown
  layers := by
    rintro _ ⟨a,rfl⟩
    exact (x.cover _ a.grown).mono fun _ i =>
      ⟨Finset.subset_union_right,Finset.union_subset_union i (subset_refl _)⟩

lemma light : Filler.Feathery H.st (x.suit v).batch where
  terms :=
    (((x.fits.good.usage.valid.and x.fits.good.usage.fits).and x.zero)).mono fun i h _ =>
      ⟨Z i,rfl,h.1.1,h.1.2,h.2⟩
  wt := tendsto_const_nhds.congr' (.of_forall fun i => by
    change 1 = PIT.weight M (white M Z).box i
    rw [Grain.weight_box]
    exact (M.bench i).rank_unit.symm)

lemma use : (x.suit v).batch.use = Z := (white M Z).box_use

lemma way (a) : ((Outfit.base s v).obj a).Forward ((x.suit v).obj a) := by
  filter_upwards [Dress.year (x.fits.fresh _ a.grown), x.zero] with i e z
  exact le_trans (le_add_of_nonneg_right z.ge) e.ge

end Snow

end

open _root_.CategoryTheory DG PIT Emission Supply _root_.Filter

namespace Nest

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {L : Type} [SmallCategory L]
variable [Serre.Available.{0}] (n : Nest K T L)

variable {n} [MoritaLaw] [Filler.Law]

theorem Valid.prefixes {pb j d} (h : n.Valid) (age : n.x.Age n.U pb j d n.F n.m)
    {A : Face} (sub : A ⊆ n.F) : PrefixOutfits n.j h.hinge A := by
  intro s w hi p g c ok sp supp mono
  obtain ⟨G,Z,T,cover,sched,x⟩ :=
    Snow.schedule sub age.aboard.stock age.scenery.rolesSeed ok sp supp mono s
  refine ⟨G,Z,T,cover,sched,x.suit n.v,x.full n.v hi,x.retains n.v,?_⟩
  refine h.cash age.aboard age.lamp p _ (x.light n.v) ?_ ?_ (x.way n.v)
  · rw [x.use]
    exact x.fits.good.usage
  · rw [x.use]
    exact x.fresh

theorem Valid.sweeps {pb j d} (h : n.Valid) (age : n.x.Age n.U pb j d n.F n.m) :
    SweepsLots n :=
  fun _ sub _ _ _ => (h.prefixes age sub).floats

end Nest

theorem TicketLaw.activate [DayLaw] [SealLaw] [RoofLaw] [Winter]
    [MintLaw] [Probe.PricingAPI] [PrismLaw] [CoinLaw] [CastLaw] [CanvasLaw]
    [Test.RFLaw] [Bare.Hand] [Forge.DialLaw] [Filler.Law] :
    TicketLaw :=
  Nest.ticket (by
    intro _ _ _ _ _ _ _ _ _ _ _ h age
    exact ⟨h.rises age, h.sweeps age⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
