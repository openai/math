module

public import OAI.NumberTheory.RankCircuits.SPD.Chamber
public import OAI.NumberTheory.RankCircuits.NSA.Near
public import OAI.NumberTheory.RankCircuits.NSA.Analytic

/-!
# Internal panels and chambers

Use `Panel.Diagonal` (`HPanel.Diagonal`) to express diagonality of the last matrix.
`NS p` = near-standard, i.e. bounded distance from 0. `Near p x` expresses
infinitesimal proximity to the standard parameter x.

`std p` has type `Hy (Panel n)`: for dot notation use `p.h` instead.
No operations from `Grid.SPD` needed.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open Real (exp)
open NSA Growth

variable {n : Type*} [Fintype n] [DecidableEq n]


abbrev HChamber (n : Type*) := Hy (Chamber n)
abbrev HPanel (n : Type*) := Hy (Panel n)

@[inline, reducible, internal] def Panel.h (p : Panel n) : HPanel n := std p
@[inline, reducible, internal] def Chamber.h (p : Chamber n) : HChamber n := std p

namespace Panel

def Diagonal (p : Panel n) : Prop := ∃ w : n → ℝ, p.c = SPD.diagE w

def diag (a b : ℝ) (w : n → ℝ) : Panel n := ⟨a,b,SPD.diagE w⟩

def logDiag (p : Panel n) : n → ℝ := p.c.logm.diag

section
omit [Fintype n]
@[simp] theorem a_diag (a b : ℝ) (w : n → ℝ) : (diag a b w).a = a := rfl
@[simp] theorem b_diag (a b : ℝ) (w : n → ℝ) : (diag a b w).b = b := rfl
@[simp] theorem c_diag (a b : ℝ) (w : n → ℝ) : (diag a b w).c = SPD.diagE w := rfl

@[simp] theorem diag_origin : diag 0 0 0 = (0 : Panel n) :=
  Panel.ext rfl rfl SPD.diagE_zero
@[simp] theorem diagonal_diag (a b : ℝ) (w : n → ℝ) : (diag a b w).Diagonal := ⟨w,rfl⟩
@[simp] theorem diagonal_zero : (0 : Panel n).Diagonal := by rw [← diag_origin]; exact diagonal_diag ..
end

@[simp] theorem logDiag_diag (a b : ℝ) (w : n → ℝ) : (diag a b w).logDiag = w := by
  simp [logDiag, SPD.logm_diagE]
@[simp] theorem logDiag_zero : (0 : Panel n).logDiag = 0 := by
  rw [← diag_origin, logDiag_diag]

theorem Diagonal.eq {p : Panel n} (h : p.Diagonal) : diag p.a p.b p.logDiag = p := by
  obtain ⟨w,hw⟩ := h
  refine Panel.ext rfl rfl ?_
  simp [logDiag, hw, SPD.logm_diagE]

theorem chord_diag (a b : ℝ) (w : n → ℝ) (c d : ℝ) (v : n → ℝ) (t : ℝ) :
    (diag a b w).chord (diag c d v) t =
      diag ((1-t)*a+t*c) ((1-t)*b+t*d) ((1-t) • w + t • v) :=
  Panel.ext rfl rfl (SPD.chord_diagE ..)

theorem Diagonal.chord {p q : Panel n} (hp : p.Diagonal) (hq : q.Diagonal) (t : ℝ) :
    (p.chord q t).Diagonal := by rw [← hp.eq, ← hq.eq, chord_diag]; exact diagonal_diag ..

theorem flow_diag (a b : ℝ) (w : n → ℝ) (i : n) (t : ℝ) :
    (diag a b w).flow (Pi.single i 1) t =
      diag a (b+t) (w+Pi.single i (2*t)) :=
  Panel.ext rfl rfl (SPD.arrow_diagE ..)

theorem Diagonal.flow {p : Panel n} (hp : p.Diagonal) (i : n) (t : ℝ) :
    (p.flow (Pi.single i 1) t).Diagonal := by
  rw [← hp.eq, flow_diag]; exact diagonal_diag ..

omit [Fintype n] in
theorem Diagonal.swap {p : Panel n} (hp : p.Diagonal) : p.swap.Diagonal := hp

@[fun_prop] theorem continuous_logDiag : Continuous (logDiag (n := n)) := by
  unfold logDiag; fun_prop

@[fun_prop] theorem continuous_diag {α : Type*} [TopologicalSpace α]
    {a b : α → ℝ} {w : α → n → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hw : Continuous w) : Continuous fun x => diag (a x) (b x) (w x) :=
  continuous_mk ha hb (SPD.continuous_diagE.comp hw)

end Panel

def Chamber.theta (x : Chamber n) : ℝ := x.row.theta

@[fun_prop] theorem Chamber.continuous_theta : Continuous (theta (n := n)) :=
  SPD.continuous_theta.comp continuous_row

theorem Panel.isClosed_diagonal : IsClosed {p : Panel n | p.Diagonal} := by
  have eq : {p : Panel n | p.Diagonal} =
      {p : Panel n | diag p.a p.b p.logDiag = p} := by
    ext p
    exact ⟨Diagonal.eq, fun h => h ▸ diagonal_diag ..⟩
  rw [eq]; exact isClosed_eq (by fun_prop) continuous_id

/-! ## Internal operations -/

set_option linter.unusedSectionVars false

namespace NSA

@[internal] def hmap₃ {A B C D : Type*} (f : A → B → C → D) (x : Hy A) (y : Hy B) (z : Hy C) :
    Hy D := ★(f x y z)

variable {A B C D : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace C] [TopologicalSpace D]

theorem Near.map₃ {x : Hy A} {a : A} {y : Hy B} {b : B} {z : Hy C} {c : C}
    (h : Near x a) (k : Near y b) (l : Near z c) {f : A → B → C → D}
    (hf : ContinuousAt (fun v : A × B × C => f v.1 v.2.1 v.2.2) (a,b,c)) :
    Near (hmap₃ f x y z) (f a b c) :=
  (h.pair (k.pair l)).map' _ hf (by standardize; rfl)

theorem NS.map₃ {x : Hy A} {y : Hy B} {z : Hy C} (h : NS x) (k : NS y) (l : NS z)
    {f : A → B → C → D} (hf : Continuous (fun v : A × B × C => f v.1 v.2.1 v.2.2)) :
    NS (hmap₃ f x y z) :=
  (h.choose_spec.map₃ k.choose_spec l.choose_spec hf.continuousAt).ns

end NSA

namespace HPanel

@[internal] def a (p : HPanel n) : ℝˢ := hmap Panel.a p
@[internal] def b (p : HPanel n) : ℝˢ := hmap Panel.b p
@[internal] def c (p : HPanel n) : Hy (SPD n) := hmap Panel.c p
@[internal] def mk (t : ℝˢ) (s : ℝˢ) (d : Hy (SPD n)) : HPanel n := hmap₃ Panel.mk t s d
@[internal] def dsq (p : HPanel n) (q : HPanel n) : ℝˢ := hmap₂ Panel.dsq p q
@[internal] def chord (p : HPanel n) (q : HPanel n) (t : ℝˢ) : HPanel n := hmap₃ Panel.chord p q t
@[internal] def chamber (p : HPanel n) (t : ℝˢ) : HChamber n := hmap₂ Panel.chamber p t
@[internal] def price (p : HPanel n) (x : Hy (n → ℝ)) : ℝˢ := hmap₂ Panel.price p x
@[internal] def flow (p : HPanel n) (x : Hy (n → ℝ)) (t : ℝˢ) : HPanel n := hmap₃ Panel.flow p x t
@[internal] def swap (p : HPanel n) : HPanel n := hmap Panel.swap p
@[internal] def Diagonal (p : HPanel n) : Prop := ★(Panel.Diagonal p)
@[internal] def logDiag (p : HPanel n) : Hy (n → ℝ) := hmap Panel.logDiag p
@[internal] def diag (t : ℝˢ) (s : ℝˢ) (x : Hy (n → ℝ)) : HPanel n := hmap₃ Panel.diag t s x

@[simp] theorem a_std (p : Panel n) :
    a (std p) = std (Panel.a p) := by
  standardize; rfl

@[simp] theorem b_std (p : Panel n) :
    b (std p) = std (Panel.b p) := by
  standardize; rfl

@[simp] theorem c_std (p : Panel n) :
    c (std p) = std (Panel.c p) := by
  standardize; rfl

@[simp] theorem mk_std (t : ℝ) (s : ℝ) (d : SPD n) :
    mk (std t) (std s) (std d) = std (Panel.mk t s d) := by
  standardize; rfl

@[simp] theorem dsq_std (p : Panel n) (q : Panel n) :
    dsq (std p) (std q) = std (Panel.dsq p q) := by
  standardize; rfl

@[simp] theorem chord_std (p : Panel n) (q : Panel n) (t : ℝ) :
    chord (std p) (std q) (std t) = std (Panel.chord p q t) := by
  standardize; rfl

@[simp] theorem chamber_std (p : Panel n) (t : ℝ) :
    chamber (std p) (std t) = std (Panel.chamber p t) := by
  standardize; rfl

@[simp] theorem price_std (p : Panel n) (x : n → ℝ) :
    price (std p) (std x) = std (Panel.price p x) := by
  standardize; rfl

@[simp] theorem flow_std (p : Panel n) (x : n → ℝ) (t : ℝ) :
    flow (std p) (std x) (std t) = std (Panel.flow p x t) := by
  standardize; rfl

@[simp] theorem swap_std (p : Panel n) :
    swap (std p) = std (Panel.swap p) := by
  standardize; rfl

@[simp] theorem Diagonal_std (p : Panel n) :
    Diagonal (std p) ↔ Panel.Diagonal p := by
  change _ ↔ Transfer.Use (Panel.Diagonal p)
  standardize; rfl

@[simp] theorem logDiag_std (p : Panel n) :
    logDiag (std p) = std (Panel.logDiag p) := by
  standardize; rfl

@[simp] theorem diag_std (t : ℝ) (s : ℝ) (x : n → ℝ) :
    diag (std t) (std s) (std x) = std (Panel.diag t s x) := by
  standardize; rfl

end HPanel

namespace HChamber

@[internal] def row (p : HChamber n) : Hy (SPD (Fin 2)) := hmap Chamber.row p
@[internal] def c (p : HChamber n) : Hy (SPD n) := hmap Chamber.c p
@[internal] def mk (r : Hy (SPD (Fin 2))) (d : Hy (SPD n)) : HChamber n := hmap₂ Chamber.mk r d
@[internal] def dsq (p : HChamber n) (q : HChamber n) : ℝˢ := hmap₂ Chamber.dsq p q
@[internal] def chord (p : HChamber n) (q : HChamber n) (t : ℝˢ) : HChamber n := hmap₃ Chamber.chord p q t
@[internal] def panel (p : HChamber n) : HPanel n := hmap Chamber.panel p
@[internal] def theta (p : HChamber n) : ℝˢ := hmap Chamber.theta p

@[simp] theorem row_std (p : Chamber n) :
    row (std p) = std (Chamber.row p) := by
  standardize; rfl

@[simp] theorem c_std (p : Chamber n) :
    c (std p) = std (Chamber.c p) := by
  standardize; rfl

@[simp] theorem mk_std (r : SPD (Fin 2)) (d : SPD n) :
    mk (std r) (std d) = std (Chamber.mk r d) := by
  standardize; rfl

@[simp] theorem dsq_std (p : Chamber n) (q : Chamber n) :
    dsq (std p) (std q) = std (Chamber.dsq p q) := by
  standardize; rfl

@[simp] theorem chord_std (p : Chamber n) (q : Chamber n) (t : ℝ) :
    chord (std p) (std q) (std t) = std (Chamber.chord p q t) := by
  standardize; rfl

@[simp] theorem panel_std (p : Chamber n) :
    panel (std p) = std (Chamber.panel p) := by
  standardize; rfl

@[simp] theorem theta_std (p : Chamber n) :
    theta (std p) = std (Chamber.theta p) := by
  standardize; rfl

end HChamber

namespace NSA

theorem Near.pan_a {p : HPanel n}
    {p₀ : Panel n}
    (hp : Near p p₀) :
    Near (HPanel.a p) (Panel.a p₀) :=
  Near.map (f := Panel.a) hp (by fun_prop)

theorem NS.pan_a {p : HPanel n}
    (hp : NS p) :
    NS (HPanel.a p) :=
  NS.map (f := Panel.a) hp (by fun_prop)

theorem Near.pan_b {p : HPanel n}
    {p₀ : Panel n}
    (hp : Near p p₀) :
    Near (HPanel.b p) (Panel.b p₀) :=
  Near.map (f := Panel.b) hp (by fun_prop)

theorem NS.pan_b {p : HPanel n}
    (hp : NS p) :
    NS (HPanel.b p) :=
  NS.map (f := Panel.b) hp (by fun_prop)

theorem Near.pan_c {p : HPanel n}
    {p₀ : Panel n}
    (hp : Near p p₀) :
    Near (HPanel.c p) (Panel.c p₀) :=
  Near.map (f := Panel.c) hp (by fun_prop)

theorem NS.pan_c {p : HPanel n}
    (hp : NS p) :
    NS (HPanel.c p) :=
  NS.map (f := Panel.c) hp (by fun_prop)

theorem Near.pan_mk {t : ℝˢ} {s : ℝˢ} {d : Hy (SPD n)}
    {t₀ : ℝ} {s₀ : ℝ} {d₀ : SPD n}
    (ht : Near t t₀) (hs : Near s s₀) (hd : Near d d₀) :
    Near (HPanel.mk t s d) (Panel.mk t₀ s₀ d₀) :=
  Near.map₃ (f := Panel.mk) ht hs hd (by fun_prop)

theorem NS.pan_mk {t : ℝˢ} {s : ℝˢ} {d : Hy (SPD n)}
    (ht : NS t) (hs : NS s) (hd : NS d) :
    NS (HPanel.mk t s d) :=
  NS.map₃ (f := Panel.mk) ht hs hd (by fun_prop)

theorem Near.pan_dsq {p : HPanel n} {q : HPanel n}
    {p₀ : Panel n} {q₀ : Panel n}
    (hp : Near p p₀) (hq : Near q q₀) :
    Near (HPanel.dsq p q) (Panel.dsq p₀ q₀) :=
  Near.map₂ (f := Panel.dsq) hp hq (by fun_prop)

theorem NS.pan_dsq {p : HPanel n} {q : HPanel n}
    (hp : NS p) (hq : NS q) :
    NS (HPanel.dsq p q) :=
  NS.map₂ (f := Panel.dsq) hp hq (by fun_prop)

theorem Near.pan_chord {p : HPanel n} {q : HPanel n} {t : ℝˢ}
    {p₀ : Panel n} {q₀ : Panel n} {t₀ : ℝ}
    (hp : Near p p₀) (hq : Near q q₀) (ht : Near t t₀) :
    Near (HPanel.chord p q t) (Panel.chord p₀ q₀ t₀) :=
  Near.map₃ (f := Panel.chord) hp hq ht (by fun_prop)

theorem NS.pan_chord {p : HPanel n} {q : HPanel n} {t : ℝˢ}
    (hp : NS p) (hq : NS q) (ht : NS t) :
    NS (HPanel.chord p q t) :=
  NS.map₃ (f := Panel.chord) hp hq ht (by fun_prop)

theorem Near.pan_chamber {p : HPanel n} {t : ℝˢ}
    {p₀ : Panel n} {t₀ : ℝ}
    (hp : Near p p₀) (ht : Near t t₀) :
    Near (HPanel.chamber p t) (Panel.chamber p₀ t₀) :=
  Near.map₂ (f := Panel.chamber) hp ht (by fun_prop)

theorem NS.pan_chamber {p : HPanel n} {t : ℝˢ}
    (hp : NS p) (ht : NS t) :
    NS (HPanel.chamber p t) :=
  NS.map₂ (f := Panel.chamber) hp ht (by fun_prop)

theorem Near.pan_price {p : HPanel n} {x : Hy (n → ℝ)}
    {p₀ : Panel n} {x₀ : n → ℝ}
    (hp : Near p p₀) (hx : Near x x₀) :
    Near (HPanel.price p x) (Panel.price p₀ x₀) :=
  Near.map₂ (f := Panel.price) hp hx (by fun_prop)

theorem NS.pan_price {p : HPanel n} {x : Hy (n → ℝ)}
    (hp : NS p) (hx : NS x) :
    NS (HPanel.price p x) :=
  NS.map₂ (f := Panel.price) hp hx (by fun_prop)

theorem Near.pan_swap {p : HPanel n}
    {p₀ : Panel n}
    (hp : Near p p₀) :
    Near (HPanel.swap p) (Panel.swap p₀) :=
  Near.map (f := Panel.swap) hp (by fun_prop)

theorem NS.pan_swap {p : HPanel n}
    (hp : NS p) :
    NS (HPanel.swap p) :=
  NS.map (f := Panel.swap) hp (by fun_prop)

theorem Near.pan_logDiag {p : HPanel n}
    {p₀ : Panel n}
    (hp : Near p p₀) :
    Near (HPanel.logDiag p) (Panel.logDiag p₀) :=
  Near.map (f := Panel.logDiag) hp (by fun_prop)

theorem NS.pan_logDiag {p : HPanel n}
    (hp : NS p) :
    NS (HPanel.logDiag p) :=
  NS.map (f := Panel.logDiag) hp (by fun_prop)

theorem Near.pan_diag {t : ℝˢ} {s : ℝˢ} {x : Hy (n → ℝ)}
    {t₀ : ℝ} {s₀ : ℝ} {x₀ : n → ℝ}
    (ht : Near t t₀) (hs : Near s s₀) (hx : Near x x₀) :
    Near (HPanel.diag t s x) (Panel.diag t₀ s₀ x₀) :=
  Near.map₃ (f := Panel.diag) ht hs hx (by fun_prop)

theorem NS.pan_diag {t : ℝˢ} {s : ℝˢ} {x : Hy (n → ℝ)}
    (ht : NS t) (hs : NS s) (hx : NS x) :
    NS (HPanel.diag t s x) :=
  NS.map₃ (f := Panel.diag) ht hs hx (by fun_prop)

theorem Near.ch_row {p : HChamber n}
    {p₀ : Chamber n}
    (hp : Near p p₀) :
    Near (HChamber.row p) (Chamber.row p₀) :=
  Near.map (f := Chamber.row) hp (by fun_prop)

theorem NS.ch_row {p : HChamber n}
    (hp : NS p) :
    NS (HChamber.row p) :=
  NS.map (f := Chamber.row) hp (by fun_prop)

theorem Near.ch_c {p : HChamber n}
    {p₀ : Chamber n}
    (hp : Near p p₀) :
    Near (HChamber.c p) (Chamber.c p₀) :=
  Near.map (f := Chamber.c) hp (by fun_prop)

theorem NS.ch_c {p : HChamber n}
    (hp : NS p) :
    NS (HChamber.c p) :=
  NS.map (f := Chamber.c) hp (by fun_prop)

theorem Near.ch_mk {r : Hy (SPD (Fin 2))} {d : Hy (SPD n)}
    {r₀ : SPD (Fin 2)} {d₀ : SPD n}
    (hr : Near r r₀) (hd : Near d d₀) :
    Near (HChamber.mk r d) (Chamber.mk r₀ d₀) :=
  Near.map₂ (f := Chamber.mk) hr hd (by fun_prop)

theorem NS.ch_mk {r : Hy (SPD (Fin 2))} {d : Hy (SPD n)}
    (hr : NS r) (hd : NS d) :
    NS (HChamber.mk r d) :=
  NS.map₂ (f := Chamber.mk) hr hd (by fun_prop)

theorem Near.ch_dsq {p : HChamber n} {q : HChamber n}
    {p₀ : Chamber n} {q₀ : Chamber n}
    (hp : Near p p₀) (hq : Near q q₀) :
    Near (HChamber.dsq p q) (Chamber.dsq p₀ q₀) :=
  Near.map₂ (f := Chamber.dsq) hp hq (by fun_prop)

theorem NS.ch_dsq {p : HChamber n} {q : HChamber n}
    (hp : NS p) (hq : NS q) :
    NS (HChamber.dsq p q) :=
  NS.map₂ (f := Chamber.dsq) hp hq (by fun_prop)

theorem Near.ch_chord {p : HChamber n} {q : HChamber n} {t : ℝˢ}
    {p₀ : Chamber n} {q₀ : Chamber n} {t₀ : ℝ}
    (hp : Near p p₀) (hq : Near q q₀) (ht : Near t t₀) :
    Near (HChamber.chord p q t) (Chamber.chord p₀ q₀ t₀) :=
  Near.map₃ (f := Chamber.chord) hp hq ht (by fun_prop)

theorem NS.ch_chord {p : HChamber n} {q : HChamber n} {t : ℝˢ}
    (hp : NS p) (hq : NS q) (ht : NS t) :
    NS (HChamber.chord p q t) :=
  NS.map₃ (f := Chamber.chord) hp hq ht (by fun_prop)

theorem Near.ch_panel {p : HChamber n}
    {p₀ : Chamber n}
    (hp : Near p p₀) :
    Near (HChamber.panel p) (Chamber.panel p₀) :=
  Near.map (f := Chamber.panel) hp (by fun_prop)

theorem NS.ch_panel {p : HChamber n}
    (hp : NS p) :
    NS (HChamber.panel p) :=
  NS.map (f := Chamber.panel) hp (by fun_prop)

theorem Near.ch_theta {p : HChamber n}
    {p₀ : Chamber n}
    (hp : Near p p₀) :
    Near (HChamber.theta p) (Chamber.theta p₀) :=
  Near.map (f := Chamber.theta) hp (by fun_prop)

theorem NS.ch_theta {p : HChamber n}
    (hp : NS p) :
    NS (HChamber.theta p) :=
  NS.map (f := Chamber.theta) hp (by fun_prop)

end NSA

namespace NSA

theorem Near.pan_flow {p : HPanel n} {p₀ : Panel n} {t : ℝˢ} {t₀ : ℝ}
    (hp : Near p p₀) (x : n → ℝ) (ht : Near t t₀) :
    Near (p.flow (std x) t) (p₀.flow x t₀) :=
  (hp.pair ht).map' (fun z => z.1.flow x z.2) (by fun_prop) (by standardize; rfl)

theorem NS.pan_flow {p : HPanel n} {t : ℝˢ} (hp : NS p) (x : Hy (n → ℝ)) (ht : NS t) :
    NS (p.flow x t) := by
  rw [ns_iff_hdist (0 : Panel n)] at hp ⊢
  rw [ns_real] at ht
  have b : NSA.hdist (p.flow x t) p ≤ 2 * |t| := by
    standardize
    apply le_of_sq_le_sq _ (by positivity)
    rw [Panel.dist_sq, mul_pow, sq_abs]
    by_cases hx : x = 0
    · simp [hx, Panel.flow, Panel.dsq]
      linarith [sq_nonneg t]
    · have e := p.dsq_flow hx t 0
      simp only [Panel.flow_zero, zero_sub, even_two.neg_pow] at e
      rw [e]; gcongr; norm_num
  have := hdist_triangle (p.flow x t) p (std 0)
  trop

theorem Near.pan_diagonal {p : HPanel n} {p₀ : Panel n} (hp : Near p p₀)
    (h : p.Diagonal) : p₀.Diagonal :=
  hp.mem_of_closed Panel.isClosed_diagonal (by standardize with h; exact h)

end NSA

namespace HPanel

variable (p q : HPanel n)

theorem ns_zero : NS (0 : HPanel n) := by simpa using ns_std (0 : Panel n)

theorem hdist_sq : hdist p q ^ 2 = p.dsq q := by
  standardize; exact Panel.dist_sq ..

@[trop_trigger dsq] theorem dsq_nonneg : 0 ≤ p.dsq q := by rw [← hdist_sq]; positivity
theorem dsq_comm : p.dsq q = q.dsq p := by rw [← hdist_sq, ← hdist_sq, hdist_comm]
@[simp] theorem dsq_self : p.dsq p = 0 := by simp [← hdist_sq]

@[simp] theorem chord_zero : p.chord q 0 = p := by standardize; simp
@[simp] theorem chord_one : p.chord q 1 = q := by standardize; simp

theorem dsq_chord (s t : ℝˢ) :
    (p.chord q s).dsq (p.chord q t) = (t-s)^2 * p.dsq q := by
  standardize; exact Panel.dsq_chord ..

theorem hdist_chord (s t : ℝˢ) :
    hdist (p.chord q s) (p.chord q t) = |t-s| * hdist p q := by
  standardize; exact Panel.dist_chord ..

end HPanel

namespace HChamber

variable (p q : HChamber n)

theorem ns_zero : NS (0 : HChamber n) := by simpa using ns_std (0 : Chamber n)

theorem hdist_sq : hdist p q ^ 2 = p.dsq q := by
  standardize; exact Chamber.dist_sq ..

@[trop_trigger dsq] theorem dsq_nonneg : 0 ≤ p.dsq q := by rw [← hdist_sq]; positivity
theorem dsq_comm : p.dsq q = q.dsq p := by rw [← hdist_sq, ← hdist_sq, hdist_comm]
@[simp] theorem dsq_self : p.dsq p = 0 := by simp [← hdist_sq]

@[simp] theorem chord_zero : p.chord q 0 = p := by standardize; simp
@[simp] theorem chord_one : p.chord q 1 = q := by standardize; simp

theorem dsq_chord (s t : ℝˢ) :
    (p.chord q s).dsq (p.chord q t) = (t-s)^2 * p.dsq q := by
  standardize; exact Chamber.dsq_chord ..

theorem hdist_chord (s t : ℝˢ) :
    hdist (p.chord q s) (p.chord q t) = |t-s| * hdist p q := by
  standardize; exact Chamber.dist_chord ..

end HChamber

namespace HChamber

@[simp] theorem row_zero : (0 : HChamber n).row = 1 := by standardize; rfl
@[simp] theorem c_zero : (0 : HChamber n).c = 1 := by standardize; rfl
@[simp] theorem chamber_panel (p : HChamber n) : p.panel.chamber p.theta = p := by
  standardize; exact Panel.chamber_panel _

end HChamber

namespace HPanel

variable (p q : HPanel n)

@[simp] theorem a_zero : (0 : HPanel n).a = 0 := by standardize; rfl
@[simp] theorem b_zero : (0 : HPanel n).b = 0 := by standardize; rfl
@[simp] theorem c_zero : (0 : HPanel n).c = 1 := by standardize; rfl
@[simp] theorem chamber_origin : (0 : HPanel n).chamber 0 = 0 := by standardize; simp
@[simp] theorem panel_chamber (θ : ℝˢ) : (p.chamber θ).panel = p := by standardize; simp
@[simp] theorem theta_chamber (θ : ℝˢ) : (p.chamber θ).theta = θ := by
  standardize; simp [Chamber.theta]

theorem dsq_chamber (θ : ℝˢ) : (p.chamber θ).dsq (q.chamber θ) = p.dsq q := by
  standardize; exact Panel.dsq_chamber ..
theorem hdist_chamber (θ : ℝˢ) : hdist (p.chamber θ) (q.chamber θ) = hdist p q := by
  standardize; exact Panel.dist_chamber ..

@[trop_trigger price] theorem price_nonneg (x : Hy (n → ℝ)) : 0 ≤ p.price x := by
  standardize; exact Panel.price_nonneg ..
theorem price_pos {x : Hy (n → ℝ)} (hx : x ≠ 0) : 0 < p.price x := by
  standardize with hx; exact Panel.price_pos _ hx
@[simp] theorem price_zero : p.price 0 = 0 := by standardize; simp
@[simp] theorem flow_zero (x : Hy (n → ℝ)) : p.flow x 0 = p := by standardize; simp
theorem price_flow (x : Hy (n → ℝ)) (t : ℝˢ) :
    (p.flow x t).price x = hexp (3*t) * p.price x := by
  standardize; exact Panel.price_flow ..
theorem dsq_flow {x : Hy (n → ℝ)} (hx : x ≠ 0) (s t : ℝˢ) :
    (p.flow x s).dsq (p.flow x t) = 3 * (t-s)^2 := by
  standardize with hx; exact Panel.dsq_flow _ hx _ _

@[simp] theorem diagonal_zero : (0 : HPanel n).Diagonal := by standardize; simp
theorem Diagonal.eq {p : HPanel n} (h : p.Diagonal) : diag p.a p.b p.logDiag = p := by
  standardize with h; exact h.eq
theorem Diagonal.chord {p q : HPanel n} (hp : p.Diagonal) (hq : q.Diagonal) (t : ℝˢ) :
    (p.chord q t).Diagonal := by
  standardize with hp hq; exact hp.chord hq t
theorem Diagonal.flow {p : HPanel n} (hp : p.Diagonal) (i : n) (t : ℝˢ) :
    (p.flow (std (Pi.single i 1)) t).Diagonal := by standardize with hp; exact hp.flow i t

variable (u v : ℝˢ) (x : Hy (n → ℝ))

@[simp] theorem diag_origin : diag 0 0 0 = (0 : HPanel n) := by standardize; simp
@[simp] theorem diagonal_diag : (diag u v x).Diagonal := by standardize; simp
@[simp] theorem a_diag : (diag u v x).a = u := by standardize; simp
@[simp] theorem b_diag : (diag u v x).b = v := by standardize; simp
@[simp] theorem logDiag_diag : (diag u v x).logDiag = x := by standardize; simp
@[simp] theorem logDiag_zero : (0 : HPanel n).logDiag = 0 := by standardize; simp

end HPanel
end OAI.NumberTheory.RankCircuits
