module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Program

/-!
# Records for an active letter
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role

open CategoryTheory.Langlands


set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U}

open scoped Ac
open Depths

variable {k : ℕ} {N : Plinth r.v k} {a : Badge}

variable [Serre.Available.{u}]
  {X : Role U r} {b : Audio f C P v} {D : Program} {n : ℕ}

/-- An emission setup. -/
structure Reed (X : Role U r) (b : Audio f C P v) (a : Badge)
    (N : Plinth r.v k) (D : Program) (n : ℕ) where
  play : Plays X.A k
  atom : X.A = {a}
  hues : Drum.Tinting U X.d r b.vox (f.gears S.chassis) P X.A X.t
  race : Tempo r U N X.A a
  gem (t : ℝ) : Amber X b (cheap a t)
  wraps (t) {g} : g ∈ D.keys.notes → 0 < g →
    Wraps play (hot a t g) D.P n (strip r v a (D.far g)) (((gem t).wax play N).rub D.P)
  ok : S.OkLie

namespace Reed

variable (L : Reed X b a N D n)

abbrev stone (t) := (L.gem t).wax L.play N
abbrev foot (t) := (L.stone t).rub D.P

variable {i : I}

/-- A record: at a positive key, an item in the far band. -/
structure Mark (L : Reed X b a N D n) (m : Pass N i) where
  key : D.Key
  pos : 0 < key.1
  x : ((r.v i).quake k).Pair
  there : x ∈ m.band (strip r v a (D.far key) i)
  c : Badge → Offset S.n F
  site : Cube r X.A i c

variable {L} {m : Pass N i}

def Mark.item (t) (p : L.Mark m) :=
  X.bead b L.play (hot a t p.key) D.P m p.x p.c

lemma Mark.pays (p : L.Mark m) :
    p.x ∈ m.band (strip r v a D.pay i) :=
  m.anti (smul_le_smul_of_nonneg_right (D.near p.key.2 p.pos)
    (fun _ => (N.goodCone.pos (L.race.rush_mem (v.width_pos i)) _).le)) p.there

lemma Mark.sale (p : L.Mark m) (t) {g : ℝ} (le : g ≤ p.key.1) :
    p.item t ≤ X.bead b L.play (hot a t g) D.P m p.x p.c :=
  genTail_mono _ _ (L.hues.mono _ _ (fun j hj => by
    rw [L.atom, Finset.mem_singleton] at hj
    simpa only [hj, hot, cheap, Pi.add_apply, Pi.single_eq_same, add_le_add_iff_left] using le
  ) _ _)

variable (L)

lemma near (t) (ε : ℝ) (he : 0 < ε) :
    On N U n fun i m => ∀ p : L.Mark m,
      gap (p.item t) (L.foot t i m) ≤ ε * (v.width i * X.cent b i) := by
  filter_upwards [eventually_all.2 (fun g : {g : D.Key // 0 < g.1} =>
    L.wraps t g.1.2 g.2 _ he)] with i hi m hm p
  exact hi ⟨p.key, p.pos⟩ m hm p.x p.there p.c (cube_rim p.site)

variable {L}

def tail (s : Finset (L.Mark m)) (g : D.Key) :=
  s.filter fun p => g ≤ p.key

def head (t) (s : Finset (L.Mark m)) (g : D.Key) :=
  (tail s g).sup (Mark.item t)

variable (L)

/-- Ledger attaining thickness δ for all positive-key items. -/
structure Ledger (L : Reed X b a N D n) (δ : ℝ) where
  list i (m : Pass N i) : Finset (L.Mark m)
  card : ∃ κ, On N U n fun i m =>
    (list i m).card * X.cent b i ≤ κ * X.buck b i
  tight : On N U n fun i m => ∀ t ∈ D.launches, ∀ p : L.Mark m,
    gap (p.item t) (head t (list i m) p.key) ≤ δ * (v.width i * X.cent b i)

lemma item_stop :
    ∀ᶠ i in U.f, ∀ m : Pass N i, ∀ (p : L.Mark m) (t), Killed (v.width i * D.P) (p.item t).obj := by
  filter_upwards [v.wide D.P] with i hi m p t
  exact killed_genTail (mul_nonneg (v.width_pos i).le D.Ppos.le) hi le_rfl _

end Reed

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
