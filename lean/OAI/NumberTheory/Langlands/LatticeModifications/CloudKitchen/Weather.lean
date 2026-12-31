module

public import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Toolbelt
public import OAI.NumberTheory.Langlands.LatticeModifications.EntryMorning
import OAI.NumberTheory.Langlands.LatticeModifications.BookMap

/-!
# Weather: licenses for roasting a literal station

These are general stocks: beyond a single-slot appointment, too.

* `Receipt`: syntax – which grains, equations, pages.
* `Served`: volume charges, thermostatic and oven guarantees.
* `Weather`: one set of signed pages; this works for all subpalettes.

The same license stocks will pay both the literal bridge (Patchwork,
P5) and the literal Sleeve (P4).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen

open scoped Ac
open Supply Vacuum Filter Costume Dust Needle Soot

set_option autoImplicit false

variable {K : Ac.{0}} [Tensor K] {E : Costumer K}
  {I : Type} {U : UFrame I} {T : Theme I}
  {x : Yearly E T} {v : ∀ i, (x i).View}
  {A : T.Patch} {m n : T.Records} {d D : Deck U}

open Emission
open scoped Topology

abbrev tariffs (x : Yearly E T) (v : ∀ i, (x i).View) :=
  fun i => ((x i).lamp (v i)).cost

structure Served (D : Deck U) (n : T.Records) (x : Yearly E T) (v : ∀ i, (x i).View)
    (ar : Arity) (R : Roll x n)
    (z : ℕ) (r : I → RateCard) (F : Face) (vol : (Col → ℝ) → ℝ) : Prop where
  continuous : Continuous vol
  pos {w} : F.White w → 0 < vol (fun j => (w j : ℝ))
  traces : ∃ (V : Album) (θ : I → V.Θ) (t : Tune),
    (∀ x, 0 ≤ x → F.supports x → V.total F x = vol x) ∧
    Tendsto θ U.f (𝓝 V.center) ∧
    ∀ᶠ i in U.f,
      Oracle (D.epoch.inn i) ((D.tray i).shelf F)
        t r (tariffs x v) (Lander.pages x n) (V.vol (θ i)) ∧
      Yield (D.epoch.inn i) ((D.tray i).shelf F)
        t r (tariffs x v) R.pages ar (V.vol (θ i))
  ashes : ∀ᶠ i in U.f, Fire.Ashes (D.epoch.inn i) ((D.tray i).shelf F)
    z r (tariffs x v) (fun j => (R.pages j).b)
  prices : ∀ᶠ i in U.f, (D.tray i).Prices (D.epoch.inn i) r

structure Weather (d D : Deck U) (A : T.Patch) (m n : T.Records)
    (x : Yearly E T) (v : ∀ i, (x i).View)
    (ar : Arity) (old : Bands) (L : Ribbon K) (R : Roll x n)
    (z : ℕ) (r : I → RateCard) : Prop extends Receipt d D A m n x v ar old L R where
  fees : ∀ᶠ i in U.f, ∀ t ∈ (m i).tray.kit.tokens, t.IsMark →
    (m i).scale.factor t = (r i).scale.factor t
  fees_big : ∀ᶠ i in U.f, ∀ t ∈ (n i).tray.kit.tokens, t.IsMark →
    (n i).scale.factor t = (r i).scale.factor t
  workshop i : (tariffs x v i).Workshop
  food {F} : D.Covers F → ∃ vol, Served D n x v ar R z r F vol

variable {ar : Arity} {old : Bands} {L : Ribbon K} {R : Roll x n}
  {z : ℕ} {r : I → RateCard}

open scoped Classical in
theorem vintage_iff {B j : Badges} : j ∈ vintage old B ↔ j ∈ B.powerset ∧ old j :=
  Finset.mem_filter

namespace Receipt

variable (c : Receipt d D A m n x v ar old L R)
include c

theorem spigot : ∀ᶠ i in U.f, Spigot.Supply (x.years v i).bench.rank :=
  .of_forall fun i => (c.tall i).supply

/-- Regress onto legacy badges. -/
theorem same (past : ∀ᶠ i in U.f, ∀ j ∈ (d.tray i).badges.powerset, old j) :
    ∀ᶠ i in U.f, Weave.Same (d.tray i).badges (Lander.pages x n i) (R.pages i) := by
  filter_upwards [c.year,past] with i yr t
  obtain ⟨_,h⟩ := yr.replaced
  have sub := Tray.badges_mono (Deck.tray_mono c.sub i)
  have s := h.same sub (fun j hj => vintage_iff.mpr
    ⟨Finset.powerset_mono.mpr sub hj,t j hj⟩)
  exact ⟨s.base.symm,s.carrier.symm,fun k => (s.inc k).symm,fun k => (s.retract k).symm⟩

theorem oldGear [ChartKit] (past : ∀ᶠ i in U.f, ∀ j ∈ (d.tray i).badges.powerset, old j) :
    ∀ᶠ i in U.f, ∃ b : Book (x.years v i).bench.N Token,
      Book.Agrees (m.kit i).tokens ((m i).tray.weaveBook (R.pages i)) b ∧
      b.Valid (m.kit i).tokens ∧
      (x.years v i).gear (m i) = b.grade (m.kit i).tokens := by
  exact (c.legacy (fun i => (c.tall i).toReady) (c.same past)).mono
    fun _ ⟨valid,h⟩ => ⟨_,h.symm,valid,rfl⟩

end Receipt

theorem Weather.stock (h : Weather d D A m n x v ar old L R z r) :
    ∀ᶠ i in U.f,
      Stock (D.tray i).badges (tariffs x v i) (R.pages i) ∧
      (R.pages i).Flat (D.tray i).badges ∧
      Stock (D.tray i).badges (tariffs x v i) (Lander.pages x n i) ∧
      (Lander.pages x n i).Flat (D.tray i).badges := by
  filter_upwards [h.records,h.year] with i recs yr
  obtain ⟨_,e,_,s,_⟩ := recs
  rw [← e] at yr ⊢
  have l := (h.tall i).valid _ s
  exact ⟨⟨h.workshop i,yr.clean.actor,yr.light,l.separates,yr.sep⟩,yr.flat,
    ⟨h.workshop i,l.signed,Lander.chart_light h.on (h.tall i).toStaffed s.names,
      l.separates,l.signed_sep⟩,(h.tall i).flat _ s⟩

/-- Clearance to order, on enlarged tray `D`. -/
def Menu (x : Yearly E T) (v : ∀ i, (x i).View) (z : ℕ) (A : T.Patch) (D : Deck U)
    (r : I → RateCard) : Prop :=
  ∀ {d : Deck U} {m : T.Records} {L : Ribbon K} (ar : Arity) (old : Bands),
    d.Nonempty → d ⊆ D → A.OK d m → Correct E L → (∀ j, old j → ar j = 1) →
      ∃ n R, Weather d D A m n x v ar old L R z r

end OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen
