module
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Tune
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Clip

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)

variable {p : Nat.Primes} {S : Scene} {α : Type}

open Pane
variable {K : Type} [Field K] [NumberField K]
  {ν : FinEmb K p} {J : ℤ} {P : WPrism ν J}
variable {ι : Type} [Fintype ι]

/-- Rectangles over mesh. -/
structure Scanner (g : Mesh p) (P : WPrism ν J) (S : Scene) where
  E : Frame S
  k : ℕ
  d : g.Tile → ℕ

namespace Scanner
variable {g : Mesh p} (M : Scanner g P S)

abbrev Panel (g : Mesh p) (P : WPrism ν J) (ι : Type) := g.Tile → Subspace P ι

def pane (i : g.Tile) : P.Pane := ⟨M.k,M.d i⟩

def ray (i : g.Tile) : Ray P S := ⟨M.pane i,M.E,g.cell i⟩

def Fits (h : ℝ) : Prop := ∀ i, (M.ray i).Fits h

def floor (ι) : Panel g P ι := fun i => (M.pane i).floor ι

def scan (h : ℝ) (x : α → ι → ℤ) (X : Panel g P ι) : Sheet S p α :=
  ∑ i, (M.ray i).radio h x ((M.pane i).dual (X i))

/-- Semantic state of a world as seen by tone probes. -/
def state (h : ℝ) (w : World S p α) (x : α → ι → ℤ) : Panel g P ι :=
  fun i => (M.pane i).dual ((M.ray i).hears h w x)

/-- All probes annihilating X succeed; i.e. state contained in saturated X. -/
def Reads (h : ℝ) (w : World S p α) (x : α → ι → ℤ) (X : Panel g P ι) :=
  ∀ i, (M.pane i).dual (X i) ≤ (M.ray i).hears h w x


variable {h : ℝ} {X Y : Panel g P ι}

lemma reads_iff (fit : M.Fits h) (hx : M.floor ι ≤ X) {w : World S p α} {x} :
    M.Reads h w x X ↔ M.state h w x ≤ X := by
  constructor
  · intro r i
    exact ((M.pane i).dual_anti (r i)).trans ((M.pane i).dual_dual (hx i)).le
  · intro s i
    exact ((M.pane i).dual_anti (s i)).trans ((M.pane i).dual_dual
      ((M.ray i).hear_floor (fit i) w x)).le

lemma reads_top (fit : M.Fits h) (w : World S p α) (x : α → ι → ℤ) :
    M.Reads h w x ⊤ :=
  (M.reads_iff fit le_top).mpr le_top

lemma scan_pull {β : Type} (h : ℝ) (x : α → ι → ℤ) (X) (f : β → α) :
    (M.scan h x X).pull f = M.scan h (x ∘ f) X := by
  simp only [scan,Test.sum_pull,Ray.radio_pull]

lemma scan_shift (h : ℝ) (x : α → ι → ℤ) (X) (e : ℝ) :
    (M.scan h x X).shift e = M.scan (h+e) x X := by
  simp only [scan,Test.sum_shift,Ray.radio_shift]

lemma scan_additive [AddCommGroup α] (h : ℝ) (x : α →+ (ι → ℤ)) (X) :
    (M.scan h x X).Additive :=
  Test.additive_sum (fun _ _ => Ray.radio_additive ..)

lemma scan_bounded (h : ℝ) (x : α → ι → ℤ) (X) :
    (M.scan h x X).Bounded h :=
  Test.bounded_sum.mpr (fun _ _ => Ray.radio_bounded _ _ _ _)


variable {F : Type} [Field F] [NumberField F] {G : Setup F S}
  {C : Ctx G.flow} {v : FinEmb F p}

variable [Flow.Laws G.flow]

lemma checks (fit : M.Fits h) (x : C.Ω → ι → ℤ) (X) :
    Checks C v (M.scan h x X) (fun w => M.Reads h w x X) :=
  Checks.sum (fun i => (M.ray i).checks (fit i) x _)

variable [Probing G]

lemma tune (fit : M.Fits h) (x : C.Ω → ι → ℤ) (hx : M.floor ι ≤ X) (hy : X ≤ Y) :
    Pays C v (M.scan h x Y) (M.scan h x X)
      (∑ i, (g.cell i).mu * P.len (X i) (Y i)) := by
  refine Pays.sum (fun i => ?_) _
  rw [← (M.pane i).len_dual (hx i) (hy i)]
  exact ((M.ray i).tune (fit i) x ((M.pane i).floor_dual _) ((M.pane i).dual_anti (hy i))).enlarge
    (Test.le_total (fun j => (M.ray j).radio h x ((M.pane j).dual (Y j))) i)

lemma price (fit : M.Fits h) (x : C.Ω → ι → ℤ) (hx : M.floor ι ≤ X) :
    Pays C v 0 (M.scan h x X) (∑ i, (g.cell i).mu * P.len (X i) ⊤) := by
  obtain ⟨w,att⟩ := attest C v 0
  exact ((M.checks fit x ⊤).free att (M.reads_top fit w x)).after_free
    (M.tune fit x hx le_top)

end Scanner
end OAI.NumberTheory.RankCircuits.WPrism
