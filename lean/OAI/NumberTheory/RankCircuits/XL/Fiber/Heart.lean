module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Croon

/-!
# Global vertex rings

We use a point ring obtained as a union along our pages; and the
global valuation ring at each sail. At knots, point maximal ideals
are stable under the motions used for the graph argument.

At an incidence we also have an edge ring; we record the key
integral closure property for all three rings. On edges this uses
our geometry, specifically the groove analysis for slits.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

open Filter

/-- Union along a directed family. -/
def stably {P : Type*} [Preorder P] (F : P → Span X) : Span X :=
  Span.ofPred (fun x => ∀ᶠ i in atTop, x ∈ F i)
    (Eventually.of_forall fun _ => zero_mem _)
    (fun _ _ h k => (h.and k).mono fun _ e => sub_mem e.1 e.2)

lemma mem_stably {P : Type*} [Preorder P] {F : P → Span X} {x} :
    x ∈ stably F ↔ ∀ᶠ i in atTop, x ∈ F i :=
  Span.mem_ofPred ..

namespace Seat

variable [FiberAPI] (r : Seat q)

/-- Global point ring. -/
def heart : Span X := stopDelta (stably fun A : Page q => (A.land r).R)

/-- Dust on point. -/
def dust : Span X := stopDelta (stably fun A : Page q => (A.land r).m)

lemma mem_heart {x} : x ∈ r.heart ↔ ∀ᶠ A : Page q in atTop, x ∈ (A.land r).R := by
  rw [heart,stopDelta_eq,mem_stably]

lemma mem_dust {x} : x ∈ r.dust ↔ ∀ᶠ A : Page q in atTop, x ∈ (A.land r).m := by
  rw [dust,stopDelta_eq,mem_stably]

lemma heart_le (A : Page q) : (A.land r).R ≤ r.heart :=
  fun _ h => r.mem_heart.mpr <|
    (eventually_ge_atTop _).mono fun _ e => Page.mono_land e r h

lemma dust_le (A : Page q) : (A.land r).m ≤ r.dust :=
  fun _ h => r.mem_dust.mpr <|
    (eventually_ge_atTop _).mono fun _ e => Page.mono_m e r h

lemma center_ring : Local r.heart r.dust where
  box := ⟨Span.one_le.mpr (r.mem_heart.mpr (Eventually.of_forall fun _ =>
    (Page.Point.ring _).box.one_mem)), Span.mul_le.mpr fun _ _ h k =>
      r.mem_heart.mpr (((r.mem_heart.mp h).and (r.mem_heart.mp k)).mono fun _ e =>
        (Page.Point.ring _).box.mul_mem e.1 e.2)⟩
  pocket := ⟨Span.mul_le.mpr fun _ _ h k =>
      r.mem_dust.mpr (((r.mem_heart.mp h).and (r.mem_dust.mp k)).mono fun _ e =>
        (Page.Point.ring _).pocket.over.mul_mem e.1 e.2), fun _ h =>
      r.mem_heart.mpr ((r.mem_dust.mp h).mono fun _ e => (Page.Point.ring _).pocket.le e)⟩
  proper h := by
    obtain ⟨_,e⟩ := (r.mem_dust.mp (Span.one_le.mp h)).exists
    exact (Page.Point.ring _).proper (Span.one_le.mpr e)
  inv _ h n :=
    r.mem_heart.mpr ((r.mem_heart.mp h).mono fun _ e =>
      (Page.Point.ring _).inv e fun k => n (r.dust_le _ k))

lemma heart_root : RootClosed ⊤ r.heart :=
  fun _ _ _ p h =>
    r.mem_heart.mpr (((r.mem_heart.mp h).and (Page.eventual ..)).mono fun _ e =>
      (Page.Point.cuts _).cancel_pow p e.2 e.1)

end Seat

namespace Sail

variable (s : Sail q)

/-- Global vertical ring. -/
abbrev heart := disk s.w

/-- Vertical dust. -/
abbrev dust := core s.w

variable [FiberAPI]

lemma mem_heart {x} : x ∈ s.heart ↔ s.w x ≤ 1 := mem_disk s.na

lemma mem_dust {x} : x ∈ s.dust ↔ s.w x < 1 := mem_core s.na

lemma center_ring : Local s.heart s.dust := local_disk s.na

lemma heart_root : RootClosed ⊤ s.heart :=
  fun _ _ _ p h => s.mem_heart.mpr (by mist only [p,s.mem_heart.mp h])

lemma dust_move {a} (g : a ∈ harbor q) :
    Sends a s.dust (s.push g).dust := by
  simp [Sends,mem_dust,push_w]

end Sail

variable [FiberAPI]

namespace Seat.OverKnot

variable {r : Seat q} (k : r.OverKnot)
include k

lemma le (s : Sail q) : r.heart ≤ s.heart :=
  fun _ h =>
    let ⟨_,e⟩ := (r.mem_heart.mp h).exists
    ((k.all _).2 s).2 e

lemma edge (s : Sail q) : Local (r.heart + s.dust) (r.dust + s.dust) :=
  edge_local r.center_ring s.center_ring (k.le s)

lemma root (s : Sail q) : RootClosed ⊤ (r.heart + s.dust) := by
  intro x _ n p h
  obtain ⟨a,h,j,e⟩ := Span.mem_add.mp h
  obtain ⟨A,b,f⟩ := ((r.mem_heart.mp h).and (Page.eventual q x)).exists
  have i := ((A.land r).on_panel s).mp ((k.all A).2 s)
  have : x ∈ (A.land r).R + (A.panel s).W * ⌜A.z⌝ := by
    refine A.fabric.edge_root A.smooth i f p ?_
    change x ^ n ∈ (A.land r).R + (A.panel s).W * ⌜A.z⌝
    refine Span.mem_add.mpr ⟨_,b,j,(A.tick s).vanishes.mpr
      ⟨?_,s.mem_dust.mp e.1⟩,e.2⟩
    silk [A.safe,(A.land r).le]
  exact (add_le_add (r.heart_le A)
    (show (A.panel s).W * ⌜A.z⌝ ≤ s.dust from fun _ h =>
      s.mem_dust.mpr ((A.tick s).vanishes.mp h).2)) this

lemma power {a} (g : a ∈ harbor q) {n : ℕ}
    (law : ∀ x, glow q x ≤ 1 → glow q (a • x - x ^ n) < 1) :
    Sends a r.dust r.dust := by
  intro x h
  obtain ⟨A,m⟩ := (r.mem_dust.mp h).exists
  obtain ⟨B,l,f⟩ := ((eventually_ge_atTop A).and (Page.raise g A)).exists
  have s := (k.all B).1.by_power g f (Page.mono_land l r) ((k.all B).2 (mast q))
    one_ne_zero (k := n) (fun x hx => by
      rw [pow_one]
      exact law x ((A.land r).cuts.bound ((k.all _).2 (mast q)) hx))
  exact r.dust_le B (s.m g m)

lemma dawn_dust : Sends (dawn q) r.dust r.dust :=
  k.power (dawn_mem _) (fun _ => Dawn.power)

lemma croon_dust {τ : GLoc q} (i : τ ∈ inertia q) :
    Sends (croon q τ) r.dust r.dust :=
  k.power (croon_mem τ) (n := 1) fun _ => by rw [pow_one]; exact croon_small i

lemma stride_dust (g : FullReel q) :
    Sends (stride g) r.dust r.dust := by
  refine stride_induct (fun a => Sends a r.dust r.dust) (fun h => ?_)
    (fun x => k.power (leeward_mem x) (n := 1) (fun _ => by rw [pow_one]; exact leeward_small x))
    (fun _ _ s t => s.mul t) g
  intro x m
  obtain ⟨A,f⟩ := (r.mem_dust.mp m).exists
  obtain ⟨B,k⟩ := k
  obtain ⟨C,t,u⟩ := exists_ge_ge A B
  exact r.dust_le C (((k.up u).spin h).m (helm_harbor _) (Page.mono_m t r f))

end Seat.OverKnot

/-- Motion for the graph. -/
lemma gust_dust {a : CV} {g : Gq q} (ga : a.ga = hereG q g) {τ : GLoc q}
    (b : a.base = North.loc q τ) (i : τ ∈ inertia q)
    {r : Seat q} (k : r.OverKnot) :
    Sends (gust a τ b) r.dust r.dust := by
  obtain ⟨x,d,e,_⟩ := Glacier.slot_bow ga b i
  let c := stride (q := q) ⟨x,d⟩
  have h : a = cxCV (c * croon q τ) := by
    simpa only [map_mul,c,stride_cv,croon_cv i] using e
  have eq : gust a τ b = c * croon q τ :=
    Duo.ext (by have := congrArg Duo.ga h; exact this) (one_mul _).symm
  rw [eq]
  exact (k.stride_dust _).mul (k.croon_dust i)

end OAI.NumberTheory.RankCircuits.XL.Fiber
