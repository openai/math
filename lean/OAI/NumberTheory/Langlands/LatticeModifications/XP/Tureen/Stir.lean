module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Tureen.Simmer
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Loaded
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Tureen.Cloche

/-!
# Roll match after monocle
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP.Tureen

open Supply PIT Emission

open Oriel EyeYear _root_.CategoryTheory DG Probe Lab

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I}
  {F G : Face} {a : ℚ} {m : T.Records} {b : x.Buttons} {s : ℕ → ℕ}
  {t u : Narrow x} {σ : Type}
  [Serre.Available.{0}]

local notation "B" => t.bill U F a m
local notation "C" => u.bill U G a m
variable (j : (x.stage U).Includes F m G m)

abbrev into (t u : Narrow x) (a : ℚ) :
    (t.bill U F a m).seeds.Map (u.bill U G a m).seeds :=
  j.seeds _

lemma enter :
    (t.entrance U F a m).comp (into j t u a) =
    (j.seeds _).comp (u.entrance U G a m) := by
  unfold Torches.entrance into Hedge.Includes.seeds
  erw [Graph.Map.box_comp, Graph.Map.box_comp]; rfl

local notation "J" => into j t u a

private lemma shoot {v w} (e : (B).seeds.edge v w) :
    (C).grove.shoot _ ((J).map e) = (B).grove.shoot _ e := by
  cases e with
  | vertical => rfl
  | horizontal e c =>
    change e.shoot.clone _ = _
    apply funext
    intro i
    exact (Car.Twin.refl _).clone_eq

variable [Fintype σ] {d : σ → ℕ} {A : Abacus (x.machine m) ℚ (Line ℚ d)}
    {l : Stencil σ (Option F)} {r : Stencil σ (Option G)}

omit [Fintype σ] in
private lemma stroke {v w} (e : (B).seeds.edge v w) (i) :
    A.stroke C ((J).map e) i = A.stroke B e i := by
  unfold Abacus.stroke Grove.mx
  erw [shoot]; rfl

variable [Service]

lemma warm (ht : t.Backed U F a m b s)
    {H : Graph} {e : H.Map (B).seeds} (L : A.Valid B l 1 e)
    {c i} (hc : (A.roll B).live (e.obj c) i) :
    Warm U F a m (A.plate B (e.obj c) i) :=
  ((L.loaded ht.life.polished.toSetup).lit hc).valuable
    (by exact le_rfl) ht.life.polished.basic.heading

theorem replay [Atlas] [SwitchgearAPI]
    (sub : F ⊆ G) (slots : F.slots = G.slots)
    (ht : t.Backed U F a m b s) (hu : u.Backed U G a m b s)
    (echo : DishEcho t u U F a m)
    (L : A.Valid B l 1 (.id _)) (R : A.Valid C r 1 J)
    (v : Monocle t U F a m) (w : Monocle u U G a m) :
    Nonempty ((((A.roll C).pre J).post w.see.inRoll).Match
      ((A.roll B).post v.see.inRoll)) := by
  have leased := SwitchgearAPI.leased ht.life.sent ht.life.exterior
    ht.life.polished.toProduction L.calibrated.toRuns L.toPlaced
  have live {c i} (h : (A.roll B).live c i) : (A.roll C).live ((J).obj c) i :=
    enlarge sub slots h
  have rgt {c i} (h : (A.roll B).live c i) : Warm U G a m (A.plate B c i) :=
    warm hu R (live h)
  have lft {c i} (h : (A.roll B).live c i) : Warm U F a m (A.plate B c i) :=
    warm ht L h
  have reg := Atlas.bare ht.choose_spec.age
  let iso {c i} (h : (A.roll B).live c i) :=
    both v w reg echo (lft h) (rgt h)
  exact ⟨{
    live := live
    iso := fun c i h =>
      let f := iso h
      ⟨f.hom, f.inv, f.hom_inv, f.inv_hom⟩
    test := fun c _ _ e h k => both_square v w reg echo (lft h) (rgt h) (lft k) (rgt k)
      (leased.nav c e h k) rfl
    edge := fun e i h k => both_square v w reg echo (lft h) (rgt h) (lft k) (rgt k)
      (leased.stroke e i h k) (stroke j e i)
  }⟩

end OAI.NumberTheory.Langlands.LatticeModifications.XP.Tureen
