module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.LowShuttle
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Flow
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.BareDock
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.NorthWind
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Haul
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Ripe
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts
import OAI.NumberTheory.Langlands.LatticeModifications.EntryAdjust
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Backing

/-!
# Using maturity for bounty and low sampling
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open PIT Supply Emission Tide Filter Stereo
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
variable {Z : Type} [GeneralizedBooleanAlgebra Z]

variable {p : x.Buttons} {s : ℕ → ℕ} {t : Twin} {m : S.Records}
    {r : Recipe U (x.lamp m) Z} {n : ℕ}

variable [Crosswind] [Haul.Ready]

lemma ripen {wide : Qty → Prop} {F G : Face}
    (h : Primed U p s F m)
    (live : Live (m.station U F) r wide)
    (white : ∀ {y}, wide y → F.White y)
    (up : ∀ {x y}, wide x → F.Sunray y → wide (x+y))
    (sub : G ⊆ F)
    (mint : BareMint (m.station U F) (m.station U G) (x.viewer m) r wide n) :
    Ripe (m.station U F) (m.station U G) (x.viewer m) r wide n := by
  have b := backed h live white
  have := b.ci
  refine ripe_of (Theme.Records.adjusted h.age.choose_spec.decks) b.still b.seats b.even ⟨rfl,rfl,sub⟩ ?_ mint
  rintro y sun z _ ⟨w,rfl⟩
  exact ⟨up w (sun.mono sub), add_zero _⟩

variable {σ : Strait t}

private lemma both
    (h : Ready U p s t m) (b : Bloom σ m r n) :
    Ripe (m.station U t.face) (m.station U t.fx) (x.viewer m) r σ.Wide n ∧
    Ripe (m.station U t.face) (m.station U t.fy) (x.viewer m) r σ.Wide n := by
  have up : ∀ {x y}, σ.Wide x → t.face.Sunray y → σ.Wide (x+y) :=
    fun w sun => w.add sun.supports sun.nonneg
  exact ⟨ripen h.xy b.live (fun w => w.1) up Finset.subset_union_left b.left,
    ripen h.xy b.live (fun w => w.1) up Finset.subset_union_right b.right⟩

variable {J : Type} {W : UFrame J} {N : J → Type} {V : ∀ j, UFrame (N j)}
    {π : (W.bind V).Reindex U}
    {r' : ∀ j, Recipe (V j) (rowLamp π x m j) Z}

variable [Bare.Hand] [OpenWater]

private lemma shuttles
    (bij : Function.Bijective π)
    (h : Ready U p s t m)
    (hr : ∀ᶠ j in W.f, Ready (V j) (rowButtons π p j) s t (rowRecords π m j))
    (ren : Kept σ m r)
    (b : ∀ᶠ j in W.f, Bloom σ (rowRecords π m j) (r' j) n) :
    Ridge.Shuttles π x t.face m r r' σ.Wide
      (fun y => t.fx.Sunray y ∨ t.fy.Sunray y) := by
  intro y sun A spare
  have rows := (hr.and b).mono fun j e => both e.1 e.2
  obtain ⟨F,sub,hf,sun,renew,ripe⟩ :
      ∃ F, F ⊆ t.face ∧ Primed U p s F m ∧ F.Sunray y ∧
        r.Lasts (m.station U t.face) (x.viewer m) σ.Wide (dry (m.station U F) (x.viewer m)) ∧
        ∀ᶠ j in W.f, Ripe (rowStation π t.face m j) (rowStation π F m j)
          ((rowYears π x j).viewer (rowRecords π m j)) (r' j) σ.Wide n :=
    sun.elim
      (fun y => ⟨_, Finset.subset_union_left,h.l,y,ren.left,rows.mono fun _ e => e.1⟩)
      (fun y => ⟨_, Finset.subset_union_right,h.r,y,ren.right,rows.mono fun _ e => e.2⟩)
  let u : Woof I W N := ⟨V,slice π⟩
  have hu : u.Holds (m.station U t.face).U :=
    ⟨π.eventually_iff.symm.trans (Woof.sigma_holds V).iff⟩
  have dock : Bare.Dock (m.station U F) (x.lamp m) := by
    obtain ⟨_,age⟩ := hf.age
    exact ⟨age.aboard, fun i => (age.lamp i).dark, fun i => (age.lamp i).factor⟩
  have g := (Bare.Hand.ready (v := x.viewer m) dock).fluent
  obtain ⟨φ,val,lic,bright,free,row⟩ :=
    charter (t := m.station U F) hu bij ⟨rfl,rfl,sub⟩ hf.age.choose_spec.aboard.stock
      g.aboard.toAdjusted g.regular.toRates
      (g.aboard.sail.peer _ _ rfl g.heading g.regular.toRates
        (fun x a h => (g.regular.stretch x a h x h le_rfl).2))
      renew (r' := r') ripe sun .univ spare
  exact ⟨_,φ,⟨val,lic⟩,bright.1.mono (fun _ e m h _ => e m h),free.apart,row⟩

lemma flow_of (lo : Ridge.LowShuttle) : KitFlow where
  bounty h _ b := by
    obtain ⟨x,y⟩ := both h b
    exact ⟨x.bountiful ⟨rfl,rfl,Finset.subset_union_left⟩ h.l.age.choose_spec.aboard.stock,
      y.bountiful ⟨rfl,rfl,Finset.subset_union_right⟩ h.r.age.choose_spec.aboard.stock⟩
  sampled bij h hr zone lev b :=
    lo h hr zone lev.live (b.mono fun _ g => g.live) (shuttles bij h hr lev.kept b)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
