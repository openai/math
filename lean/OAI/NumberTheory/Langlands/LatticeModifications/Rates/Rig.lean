module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Spool
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ignite


/-!
# Theater rig and burner-board decomposition
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Lab EN Bays

variable {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes} {t : Tuner}
variable {m : Micro} {B s : ℝ} {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {h : Chassis c} {w : Stock m} {R : Reel c}


variable {b : Band h R} {G : Geo K}

abbrev work (A : RateAtlas K) (b : Band h R) (g : R.Groups) := pack (b.bank A g)

abbrev Bench (A : RateAtlas K) (b : Band h R) (G : Geo K) :=
  ∀ j, State G (b.letter A j)

/-- Assembly along banks. -/
def bench (g : R.Groups) (x : Bench A b G) : State G (work A b g) :=
  tensPi (.pack _) fun i => tensPi (b.letters A g i) fun j => x j

lemma bench_zero (g : R.Groups) : bench g (0 : Bench A b G) = 0 := by
  unfold bench
  simp [tensPi_zero]

lemma warm_bench (g : R.Groups) (x : Bench A b G) (u : ℝ) :
    warm (bench g x) u = bench g (fun j => warm (x j) u) := by
  simp only [bench,warm_tensPi]

variable {α : Type*} {geo : α → Geo K}

lemma mark_bench (g : R.Groups) (x : ∀ a, Bench A b (geo a)) :
    mark geo _ (fun a => bench g (x a)) = ∏ j, mark geo _ (fun a => x a j) := by
  simp only [bench,work,mark_tensPi]
  exact Fintype.prod_fiberwise g.group (fun j => mark geo _ (fun a => x a j))

/-- Coordinates for each seat. -/
structure Panel (S L : Lab K) where
  pad : Lab K
  rest : Lab K
  screen : Gate S ((L.prod rest).prod pad)
  center : ℝ

/-- Common coefficients. -/
structure Firepower where
  work : ℝ
  pad : ℝ

namespace Panel

variable {S L : Lab K} (p : Panel S L)

abbrev out := (L.prod p.rest).prod p.pad

variable (f : Firepower)

/-- At heating unit u. -/
def play (u : ℝ) (y : State G L) (z : State G p.rest) : State G p.out :=
  (warm y (f.work*u) ⊗ₑ z) ⊗ₑ anchor G p.pad (f.pad*u)

abbrev base (G : Geo K) (u : ℝ) := p.play (G:=G) f u 0 0

/-- Heating guarantee, with range independent of sustainability at a site. -/
def Range (G : Geo K) (m : Micro) (r : ℝ) :=
  ∀ u : ℝ, 0 < u →
    dist 0 (p.base f G u) ^ 2 ≤ r * (u * m.M ^ (0.08 : ℝ)) ^ 2

structure Runs (B r : ℝ) (x : Echo G S) (y : Echo G L) : Prop where
  center {u} : 0 < u →
    |beta (x.push p.screen).dir 0 (p.base f G u) - r * p.center * u| ≤ r * (u/B^5)
  warms {u} : 0 < u →
    ∃ z : Echo G p.rest,
      let D := reach B u
      dist ((x.push p.screen).dir.ray (p.base f G u) D)
        (p.play f u (y.point D) (z.point D)) ^ 2 ≤ r * (D/B^1002)^2

end Panel

structure Rig (A : RateAtlas K) (t : Tuner) {h : Chassis c} (b : Band h R) (k : Hire w R) where
  g : R.Groups
  spool : Spool A t h k
  f : Firepower
  p (j : R.Slot) : Panel (seat A h m R j) (b.letter A j)

namespace Rig

variable {k : Hire w R} (r : Rig A t b k)

abbrev rests := pack (fun j => (r.p j).rest)
abbrev pads := pack (fun j => (r.p j).pad)
abbrev rest := r.rests.prod r.spool.passive

abbrev fromBus := (pack (seat A h m R)).prod r.spool.passive
abbrev toBoard := ((work A b r.g).prod r.pads).prod r.rest

abbrev chairs (G : Geo K) := ∀ j, State G (r.p j).rest

def chord (u : ℝ) (x : Bench A b G) (y : r.chairs G) (j : R.Slot) :=
  push (r.p j).screen.symm ((r.p j).play r.f u (x j) (y j))

def song (u : ℝ) (x : Bench A b G) (y : r.chairs G) :=
  tensPi (.pack _) (r.chord u x y)

private structure Request where
  geo : Geo K
  u : ℝ
  x : Bench A b geo
  y : r.chairs geo
  z : State geo r.spool.passive

private def deck (u : ℝ) (x : Bench A b G) (y : r.chairs G)
    (z : State G r.spool.passive) : State G r.toBoard :=
  (bench r.g (fun j => warm (x j) (r.f.work*u)) ⊗ₑ
    tensPi (.pack _) (fun j => anchor G (r.p j).pad (r.f.pad*u))) ⊗ₑ
    (tensPi (.pack _) y ⊗ₑ z)

def Correct (e : Gate r.fromBus r.toBoard) :=
  ∀ {G : Geo K} (u : ℝ) (x : Bench A b G) (y : r.chairs G) (z : State G r.spool.passive),
    push e (r.song u x y ⊗ₑ z) =
      (warm (bench r.g x) (r.f.work*u) ⊗ₑ anchor G r.pads (r.f.pad*u)) ⊗ₑ
      (tensPi (.pack _) y ⊗ₑ z)

lemma correct : ∃ e, r.Correct e := by
  have e : mark (fun a : r.Request => a.geo) r.fromBus
        (fun a => r.song a.u a.x a.y ⊗ₑ a.z) =
      mark _ r.toBoard (fun a => r.deck a.u a.x a.y a.z) := by
    simp only [fromBus,song,chord,toBoard,pads,rest,rests,deck,Panel.play,
      mark_tens,mark_tensPi,mark_push,mark_bench,Finset.prod_mul_distrib]
    ac_rfl
  obtain ⟨g,hg⟩ := mark_eq.mp e
  refine ⟨g,fun {G} u x y z => ?_⟩
  rw [warm_bench, ← tensPi_anchor (.pack fun j => (r.p j).pad)]
  exact hg ⟨G,u,x,y,z⟩

def link := r.correct.choose

def center := ∑ j : R.Slot, R.wt m j.1 * (r.p j).center

abbrev burner (B : ℝ) : b.Layout A r.g w where
  pad := r.pads
  rest := r.rest
  gate := r.spool.gate.trans r.link
  workCoeff := r.f.work
  padCoeff := r.f.pad
  lo := r.center - 8/B^3
  hi := r.center + 8/B^3

abbrev vault (B L : ℝ) : Vault A h m B where
  w := w
  R := R
  hire := k
  b := b
  L := L
  g := r.g
  M := r.burner B

lemma deck_board (B u : ℝ) (x : Bench A b G) (y : r.chairs G) (z : State G r.spool.passive) :
    push r.link (r.song u x y ⊗ₑ z) =
      (r.burner B).board u (bench r.g x) (tensPi (.pack _) y ⊗ₑ z) :=
  r.correct.choose_spec ..

lemma deck_base (B u : ℝ) :
    push r.link (r.song u 0 0 ⊗ₑ 0) = (r.burner B).base G u := by
  rw [r.deck_board B,bench_zero]
  simp only [Press.base,show (0 : r.chairs G) = (fun _ => 0) from rfl,tensPi_zero,zero_tens_zero]

end Rig
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
