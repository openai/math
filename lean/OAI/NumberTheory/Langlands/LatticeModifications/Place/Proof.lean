module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Bullet.Rack
public import OAI.NumberTheory.Langlands.LatticeModifications.Tender.Pools.Pool
import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Valid

/-!
# Closing era funding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter
open scoped _root_.Topology Ac

open Supply ArithmeticShtukas
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}

variable {b : I → Bullet B} {x : Stock b l y}
variable {A : Badges} {z : I → Badge → ℕ} {f : Face} {r : ℝ}

open Tender.Pools

namespace Bullet

/-- More precisely, suffices multislot bounds via singles. -/
lemma bounded
    (s : ∀ i, (b i).Visible (x i))
    (small : ∀ A, Tender.Rate U f A z → Bounded U b x A z)
    (hne : A.Nonempty) :
    Terrain.On U f A z → Bounded U b x A z := by
  refine by_slots (motive := fun A => Terrain.On U f A z → Bounded U b x A z) ?_ ?_ hne
  · exact fun A h h' => small A ⟨h',h⟩
  intro D E A cat _ _ _ d e a
  obtain ⟨u,du⟩ := d (a.sub cat.left)
  obtain ⟨v,dv⟩ := e (a.sub cat.right)
  refine ⟨u * v, ?_⟩
  filter_upwards [du,dv] with i p q n r hr
  obtain ⟨m,hm,j,hj,rfl⟩ := (s i).split (aligned i cat) hr
  rw [(b i).rk_glue (aligned i cat)]
  change _ ≤ _ * price _ _ _
  rw [price_pair i cat,mul_mul_mul_comm]
  exact mul_le_mul (p n _ hm) (q n _ hj)
    ((b i).sys.rk_nonneg _) (((b i).sys.rk_nonneg _).trans (p n _ hm))

variable (b x z) in
abbrev pools : Tender.Pools S (fun i => (b i).sys) z :=
  fun A => boxes b x A z

lemma relief
    (s : ∀ i, (b i).Visible (x i))
    (small : ∀ A, Tender.Rate U f A z → Bounded U b x A z)
    (a : Terrain.On U f A z) :
    (pools b x z).Relief U A where
  strong := strong
  independent := .of_forall fun i => (b i).independent
  split D E _ he cat n := by
    obtain ⟨c,h⟩ := bounded s small he (a.sub cat.right)
    refine ⟨n,c,?_⟩
    filter_upwards [h] with i p r hr
    obtain ⟨m,hm,j,hj,e⟩ := (s i).split (aligned i cat) hr
    exact ⟨_,hm,j,p n j hj,e⟩

lemma supple
    (s : ∀ i, (b i).Visible (x i))
    (good : ∀ A z, Tender.Rate U f A z →
      (∃ r, Volume b x A U r) ∧ Bounded U b x A z) :
    Tender.Supple (purse b x) U f := by
  intro A z a p hp q hq
  obtain ⟨r,v⟩ := (good A z a).1
  have g := (pass_test_iff s v p).mp hp
  refine (pass_test_iff s v _).mpr ⟨g.fits.mono (.of_forall (repair_le a.single p q)), ?_⟩
  have r := relief s (fun A ha => (good A z ha).2) a.toOn
  apply r.repair_hits a.single g.hits q
  intro D hd dc
  obtain ⟨r,v⟩ := (good D z ⟨a.toOn.sub hd.1,dc⟩).1
  exact ((pass_test_iff s v _).mp (hq D hd dc)).hits

end Bullet

open Bullet
namespace Funds

variable (h : Funds b x U f)
include h

lemma small (a : Tender.Rate U f A z) : Bounded U b x A z := by
  obtain ⟨_,v⟩ := h.solvent A z a
  exact bounded_of v.sky.efficient

lemma ripe : Tender.Ripe (purse b x) U f where
  rich := h.rich
  supple := by
    apply Bullet.supple h.visible
    intro A z a
    obtain ⟨_,v⟩ := h.solvent A z a
    exact ⟨⟨_,v.volume⟩, h.small a⟩

variable (p : Plans S fun i => (b i).sys)

lemma hits (a : Terrain.On U f A z)
    (on : ∀ᶠ i in U.f, (p i).On (lots A z i))
    (ok : Agenda.Checks (Tender.agendas (purse b x)) U (lots A z) p) :
    (pools b x z).Hits U A (pick p z A) := by
  apply (relief h.visible (fun _ => h.small) a).assemble_hits on
  intro D hd dc
  obtain ⟨_,_,m⟩ := meets_single h ⟨a.sub hd,dc⟩ (pick p z D)
    (fun n => (ok n).mono fun _ hi => hi _ (Badges.withZoom_mono hd))
  exact ((meets_iff h.visible _).mp m).2

lemma meets (hne : A.Nonempty) :
    Terrain.On U f A z →
    (∀ᶠ i in U.f, (p i).On (lots A z i)) →
    Agenda.Checks (Tender.agendas (purse b x)) U (lots A z) p →
    ∃ r, Volume b x A U r ∧ Meets b x A z U r (pick p z A) := by
  refine by_slots (motive := fun A =>
    Terrain.On U f A z →
    (∀ᶠ i in U.f, (p i).On (lots A z i)) →
    Agenda.Checks (Tender.agendas (purse b x)) U (lots A z) p →
    ∃ r, Volume b x A U r ∧ Meets b x A z U r (pick p z A)) ?_ ?_ hne
  · intro A single a _ ok
    exact meets_single h ⟨a,single⟩ _
      (fun n => (ok n).mono fun _ hi => hi _ Finset.Subset.rfl)
  intro D E A cat dis _ _ d e a on ok
  obtain ⟨u,du,mu⟩ := d (a.sub cat.left)
    (on.mono fun _ hi _ he => hi _ (he.trans (Badges.withZoom_mono cat.left)))
    (fun n => (ok n).mono fun _ hi _ he => hi _ (he.trans (Badges.withZoom_mono cat.left)))
  obtain ⟨v,dv,mv⟩ := e (a.sub cat.right)
    (on.mono fun _ hi _ he => hi _ (he.trans (Badges.withZoom_mono cat.right)))
    (fun n => (ok n).mono fun _ hi _ he => hi _ (he.trans (Badges.withZoom_mono cat.right)))
  refine ⟨u*v, ?_, (meets_iff h.visible _).mpr ⟨?_, h.hits p a on ok⟩⟩
  · exact (Tendsto.mul du dv).congr (fun i => (harvest_pair cat dis _).symm)
  · apply (((meets_iff h.visible _).mp mu).1.mul
      ((meets_iff h.visible _).mp mv).1).congr'
    filter_upwards [on] with i pi
    have := (b i).independent
    have r : rk (pick p z A i) = rk (pick p z D i) * rk (pick p z E i) :=
      ((Ordinary.role_iff _ _).mp pi).rk_assemble strong (aligned i cat)
        (by simpa only [Tender.lot,Badges.forget_withZoom] using dis) Finset.Subset.rfl
    have c : rate b x A z i = rate b x D z i * rate b x E z i :=
      unit_pair cat dis _ _ _
    rw [r,c,div_mul_div_comm]

lemma paid : Paid b x U f where
  toFunds := h
  pass _ _ _ := pass_iff (fun i => (h.visible i).toSound)
  ripe := h.ripe
  meets _ _ he ha p := h.meets p he ha

end Funds

theorem fundsLaw : FundsLaw := ⟨fun h => h.paid⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Place
