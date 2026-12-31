module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Scene

/-!
# Landing a scene
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role

open CategoryTheory.Langlands Combinatorics.Langlands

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

open scoped Classical

variable [Serre.Available.{u}] {X : Role U r} {b : Audio f C P v}
  {z : Dance S} {h : Hall N v z} {D : Program}
  {e : Plays X.A k} {pitch : BandPitch N} {T : X.Line b N}

open Plinth Station

variable {w : Scene h} {q : ℝ}

omit [Serre.Available] [GenericKit] [VelocityKit] in
lemma hot_eq (a) {t g q} (e : t+g = q) : hot a t g = Glass.cheap a q := by
  rw [hot, Glass.cheap, Glass.cheap, ← Pi.single_add, e]

lemma Recording.lands (rec' : Recording z e a D h.tier pitch T)
    (d : X.Backer b h a) (lit : w.Lit D a q)
    (hz : z ∈ N.cone) (s : Tint) (hs : ∀ t ∈ D.launches, s ≤ Glass.cheap a t) :
    let x := ((X.aerial b).sound v).sub (w.batch a (replay T h))
    x ≤ (X.mark b N s z D.H).val ∧
      x ≤ (X.mark b N (Glass.cheap a q) z D.P).val := by
  obtain ⟨M, δ, err, g⟩ := rec'.listen
  have m := rec'.voted.matinee d lit
  have er : Tendsto (fun i => |δ i|) U.f (𝓝 0) := by simpa using err.abs
  have pos (i) := (mul_pos (v.width_pos i) (buck_pos X b i)).le
  constructor
  · apply le_trans _ (sub_menu D.launches (fun t => M.pane (Glass.cheap a t) D.H)
      (fun t ht => by
        rw [(M.shows _ _).val]
        exact d.mint.mono (hs t ht) (solo_wing hz) D.H))
    apply m.paid er (fun _ => abs_nonneg _)
    filter_upwards [g, lit.menu] with i gi hi s hs
    obtain ⟨t, c, -⟩ := hi s.1 (Trellis.mem_seats.mp hs).1

    unfold Scene.grad replay
    split
    · next op =>
      refine (gap_anti_right (Finset.le_sup (f := fun t => M.pane (Glass.cheap a t) D.H) t i) _).trans ?_
      exact ((gi s).low _ t _ c (h.stand.rooted ..) (h.real _ _ op)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (pos i))
    · rw [gap_bot_left]
      exact mul_nonneg (abs_nonneg _) (pos i)
  · rw [← (M.shows _ _).val]
    apply m.paid er (fun _ => abs_nonneg _)
    filter_upwards [g, lit.menu] with i gi hi s hs
    obtain ⟨t, c, e⟩ := hi s.1 (Trellis.mem_seats.mp hs).1
    rw [← hot_eq a e]
    unfold Scene.grad replay
    split
    · next op =>
      exact ((gi s).high _ t _ c (h.stand.rooted ..) (h.real _ _ op)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (pos i))
    · rw [gap_bot_left]
      exact mul_nonneg (abs_nonneg _) (pos i)

variable {η B F' : ℝ} {c : Course (Ax S) η B F' D.H D.E} {ratio : ℝ → ℝ}

def Eligible (c : Course (Ax S) η B F' D.H D.E) (ratio : ℝ → ℝ) :=
  ∀ g ∈ D.keys.notes, 0 < g → c.Enough (ratio g) (D.far g)

def Backer.spacing (d : X.Backer b h a) {x : ℝ} (hx : 0 < x) :
    Spacing U v.width (Glass.rush r v.width a) where
  count := teeth r a x
  ratio := x
  size u := by
    refine (d.pace.teeth_limit hx.le u).congr fun i => ?_
    rw [rush_eq, Pi.smul_apply, smul_eq_mul]
    field_simp [(v.width_pos i).ne']

lemma Recording.lit (rec' : Recording z e a D h.tier pitch T)
    (d : X.Backer b h a) (lit : w.Lit D a q)
    (g : w.Playing a ratio) (good : Eligible c ratio) :
    Flares c h.grille (Glass.rush r v.width a) (Glass.cheap a q) (w.batch a (air T h)) := by
  obtain ⟨_, δ, err, p⟩ := rec'.listen
  let J := {g // g ∈ D.keys.notes ∧ 0 < g}
  have : Finite J := (D.keys.notes.finite_toSet.subset
    (show {g | g ∈ D.keys.notes ∧ 0 < g} ⊆ _ from fun _ h => h.1)).to_subtype
  have elig (j : J) := good j.1 j.2.1 j.2.2
  refine floodlight h.stand e d.sub d.pace.fast
    (fun j => d.spacing (elig j).1) (fun j => D.far j.1) err elig ?_
  obtain ⟨_, _, hh⟩ := lit.house

  filter_upwards [p, lit.menu, g, hh] with i pi mi gi hi
  obtain ⟨br, hb⟩ := hi.1
  refine ⟨br, fun j hj => ?_⟩
  have mem := hb.symm ▸ (show j ∈ h.aisle a i br from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  obtain ⟨t, g, e⟩ := mi j mem
  obtain ⟨gp, ok⟩ := gi j mem
  refine ⟨⟨_, g, gp⟩, (w.crowd i).teeth j, ok, fun n hn => ?_⟩
  rw [← hot_eq a e]
  exact Lamp.widen ((pi (j, n)).lamp _ t _ g gp)
    (Finset.le_sup (f := w.grad a (air T h) i)
      ((Trellis.mem_seats (r := w.crowd i) (x := (j, n))).mpr ⟨mem, hn⟩))

variable [U.CI] [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]

open Crystal in
lemma Recording.rises (rec' : Recording z e a D h.tier pitch T)
    (d : X.Backer b h a) (lit : w.Lit D a q) (g : w.Playing a ratio) (good : Eligible c ratio)
    (live : Live f U N v.width z η h.grille) (s : S.OkLie) {x W}
    (ex : ((X.aerial b).sound v).Shows (w.batch a (replay T h)) x)
    (base : X.mark b N (Glass.cheap a q) z B ≤ W)
    (up : ∀ i, X.mark b N (Glass.cheap a q) (rise z η i) (c.above i) ≤ W)
    (lo : X.mark b N (Glass.cheap a q) (dip z η) c.below ≤ W) :
    X.mark b N (Glass.cheap a q) z c.rises ≤ lower (D.H-F') x ⊔ W :=
  (rec'.lit d lit g good).ascend live
    (.of_forall fun i => d.pace.rush_mem (v.width_pos i))
    s d.visit d.mint.rich ((rec'.erase d lit).trans ex) base up lo

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
