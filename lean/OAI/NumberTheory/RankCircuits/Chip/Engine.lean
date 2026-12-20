module

public import OAI.NumberTheory.RankCircuits.Chip.Syntax
public import OAI.NumberTheory.RankCircuits.Config.Cost
public import Mathlib.Data.EReal.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Chip

open Set Filter Spectrum MeasureTheory Momentum
open NumberField

variable {S : Scene}

/-- Tap bill: positive excess. -/
def tapBill (F : Frame S) (A : Book F.M) (p : Pair F.M) : ℝ :=
  ∫ k, max 0 (p.profile k - A.profile k) ∂Λ F.M

/-- Split bill: positive excess of the lower envelope. -/
def splitBill (F : Frame S) (A : Book F.M) (s : Split F.M) : ℝ :=
  ∫ k, max 0 (min (s.B.profile k) (s.lo.profile k) - A.profile k) ∂Λ F.M

/-- Siting condition for tap bills. -/
structure TapGood (F : Frame S) (A : Book F.M) (p : Pair F.M) : Prop where
  site : p.site ∈ A.sites
  low : p.score < A.row.score

/-- Siting options for split bills. -/
def SplitSites (F : Frame S) (A : Book F.M) (s : Split F.M) : Prop :=
  s.lo.site ∈ A.sites ∨
    s.B.sites = A.sites ∨
    ∃ a b c : ℝ, a < b ∧ b < c ∧
      A.sites = {Scene.xy b 0} ∧
      s.B.sites = {Scene.xy b 0,Scene.xy a 0} ∧
      s.lo.site = Scene.xy c 0

structure SplitGood (F : Frame S) (A : Book F.M) (s : Split F.M) : Prop where
  fits : A.Fits s.B
  low : s.lo.score < A.row.score
  sites : SplitSites F A s
  bounded : ∃ C : ℝ, ∀ k, min (s.B.profile k) (s.lo.profile k) - A.profile k ≤ C

/-- Bound in the n-limit. -/
def AtMost (x : ℕ → ℝ) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, x n ≤ b + ε

variable {R K α L : Type} [Field K] [NormedField L]

/-- Elementary free-tap rules at pointwise levels. -/
inductive Free (c : Config S K α) (t : Extras S R L α) (n : ℕ) :
    Signal R L α → Pair S.Site → Prop
  | weaken {z p} : Has t n z p → Free c t n z p
  | held {p : Pair S.Site} {f : α → L} :
      c.Holds p.site f → (∀ a, ‖f a‖ ≤ Real.exp (-p.score)) → Free c t n (ofFun f) p
  | sub {z w p} : Has t n z p → Has t n w p → Free c t n (z - w) p
  | mul {z w x a b} :
      Has t n z ⟨x,a⟩ → Has t n w ⟨x,b⟩ → Free c t n (z*w) ⟨x,a+b⟩
  | bridge {z x y a b u d} :
      Has t n z ⟨S.core x,a⟩ → Has t n z ⟨S.core y,b⟩ →
      u ∈ Ioo (0 : ℝ) 1 → d < (1-u)*a+u*b →
      Free c t n z ⟨S.core ((1-u)*x+u*y),d⟩
  | root {z x a b} (k : ℕ) (hk : 0 < k) :
      Has t n z ⟨x,b⟩ → Has t n (z^k) ⟨x,k*a⟩ → Free c t n z ⟨x,a⟩

/-- Single-chip cost system. -/
structure Engine (S : Scene) (R : Type) (v : K →+* L) where
  cost {α : Type} [Finite α] [Nonempty α]
    (c : Config S K α) (t : Extras S R L α) : EReal
  prod {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    {β : Type} [Finite β] [Nonempty β]
    {d : Config S K β} (hd : d.Good) {w}
    (h : Disjoint (used t) (used w))
    (f g : ℝ) (hf : cost c t = f) (hg : cost d w = g) :
    cost (c.prod d) (t.map (Extra.pull Prod.fst) + w.map (Extra.pull Prod.snd)) = ↑(f+g)
  pull {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    {β : Type} [Finite β] [Nonempty β] (e : β ≃ α) :
    cost (Config.pull e c) (t.map (Extra.pull e)) = cost c t
  mono {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    {d} (hd : Config.Good d) :
    cost c t ≤ cost (c+d) t
  mono_tap {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    (z p) : cost c t ≤ cost c (t + {.tap z p})
  mono_split {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    (r z s) (hr : r ∉ used t) (hz : r ∉ vars z) :
    cost c t ≤ cost c (t + {.split r z s})
  free {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    {x : S.Site} {B : Type} {f : α → B} (h : c.Holds x f) :
    cost (c + Config.record x f) t = cost c t
  convex {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    {d e : Config S K α} (hd : d.Good) (he : e.Good) {w u}
    {x : ℝ} (hx : x ∈ Icc 0 1)
    (h : Config.Mix x c d e) (h' : Mix x t w u)
    (f g : ℝ) (hf : cost c t = f) (hg : cost d w = g) :
    cost e u ≤ ↑((1-x)*f+x*g)
  move {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    {x y : S.Site} {d} (h : Scene.Step x y d) {B : Type} (f : α → B) :
    cost (c + Config.record y f) t ≤ cost (c + Config.record x f) t + ↑(d * Config.rangeLog f)
  copy {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    (F : Frame S) {s r : Finset F.M} (hs : s.Nonempty) (hr : s ⊆ r)
    {B : Type} {f : α → B} (h : ∀ x ∈ s, c.Holds (F.site x) f) :
    cost (c + ∑ x ∈ r, Config.record (F.site x) f) t ≤
      cost c t + ↑((gwidth r - gwidth s) * Config.rangeLog f)
  mask_zero {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    (b f x) :
    cost (c + Config.mask b f x 0) t = cost (c + Config.record (S.core x) f) t
  bit {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    (z : α → Bool) (b : Band) (x d : ℝ) (hd : 0 < d) :
    cost (c + Config.record (S.core (x+d)) z) t ≤
      cost (c + Config.mask b (fun i => if z i then 1 else 0) x d) t +
        ↑(2*d * Real.log ((2*b.a+b.b)/(b.a+b.b)))
  sensor {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    {m : Sensor K α} (hm : 0 < m.size) (r : R) (hr : r ∉ used t) :
    cost (c + Config.sensor m) t =
      cost c (t + {.split r (reading v m) (fun _ => sensorSplit S hm)})
  free_sensor {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    {m : Sensor K α} (hm : 0 < m.size)
    (z : Signal R L α)
    (h : ∀ᶠ n in atTop, Has t n z (minus S m) ∧ Has t n (reading v m - z) (plus S m)) :
    cost (c + Config.sensor m) t = cost c t
  free_tap {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    {z} {p : ℕ → Pair S.Site} (h : ∀ᶠ n in atTop, Free c t n z (p n)) :
    cost c (t + {.tap z p}) = cost c t
  tap {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    {z} (F : Frame S) (A : ℕ → Book F.M) (p : ℕ → Pair F.M)
    (h : ∀ᶠ n in atTop, TapGood F (A n) (p n) ∧ HasBook t n z ((A n).map F.site))
    (b : ℝ) (hb : AtMost (fun n => tapBill F (A n) (p n)) b) :
    cost c (t + {.tap z (fun n => (p n).map F.site)}) ≤ cost c t + b
  split {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    (r z) (hr : r ∉ used t) (hz : r ∉ vars z)
    (F : Frame S) (A : ℕ → Book F.M) (s : ℕ → Split F.M)
    (h : ∀ᶠ n in atTop, SplitGood F (A n) (s n) ∧ HasBook t n z ((A n).map F.site))
    (hb : AtMost (fun n => splitBill F (A n) (s n)) 0) :
    cost c (t + {.split r z (fun n => (s n).map F.site)}) = cost c t

end OAI.NumberTheory.RankCircuits.Chip
