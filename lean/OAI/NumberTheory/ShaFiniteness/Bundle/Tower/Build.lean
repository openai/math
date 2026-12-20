module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Bars
import Mathlib.Algebra.Colimit.DirectLimit

/-!
# Constructing towers from a system of finite bars

We realize `B : Tower.Bars M` by forming direct limits at the left
(holding the right endpoint fixed), then an inverse limit towards the right.
The resulting `B.tower` has definitionally the given bar objects.
See also `Bundle.Tower.Lift` for realizing maps.
-/

noncomputable section

open Filter
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj
namespace Tower.Bars
variable {H : Stage} {M : H.Motion}

@[expose] public section

/-- Internal: tower as in `Tower.Core`, with specified bars.
Lets the construction internals stay opaque. -/
structure Witness (B : Bars M) where
  α : Type 1
  [group : AddCommGroup α]
  suf : ℝ → AddSubgroup α
  run : ℝ → α →+ α
  anti : Antitone suf
  cover (x) : ∃ a, x ∈ suf a
  sep (x) : (∀ a, x ∈ suf a) → x = 0
  complete (x : ℕ → α) : (∀ n : ℕ, x (n+1) - x n ∈ suf n) →
    ∃ y, ∀ n : ℕ, y - x n ∈ suf n
  run_zero (x) : run 0 x = x
  run_add (s t x) : run (s+t) x = run t (run s x)
  run_mem (s) {x a} : x ∈ suf a → run s x ∈ suf (a+s)
  see (a b) : suf a →+ B.bar a b
  surj (a b) : Function.Surjective (see a b)
  see_eq_zero {a b} (x) : see a b x = 0 ↔ x.val ∈ suf b
  trim {a b c d} (ha : c ≤ a) (hb : d ≤ b) (x) :
    B.trim ha hb (see a b x) = see c d ⟨_, anti ha x.property⟩
  shift (s) {a b c d} (ha : c ≤ a+s) (hb : d ≤ b+s) (x) :
    B.shift s ha hb (see a b x) = see c d ⟨_, anti ha (run_mem s x.property)⟩

end

variable (B : Bars M) {a b c d e f s t : ℝ}

/-! The cap at b: direct limit of bars ending at b. -/

def trans (b : ℝ) (a c : ℝᵒᵈ) (h : a ≤ c) :
    B.bar a.ofDual b ⟶ₒ B.bar c.ofDual b :=
  B.trim h le_rfl

local instance (b : ℝ) :
    DirectedSystem (fun a : ℝᵒᵈ ↦ (B.bar a.ofDual b).α) (fun _ _ h ↦ B.trans b _ _ h) where
  map_self _ x := B.trim_self x
  map_map _ _ _ _ _ x := B.trim_trim _ _ _ _ x

def Cap (b : ℝ) := DirectLimit (fun a : ℝᵒᵈ ↦ (B.bar a.ofDual b).α) (B.trans b)

local instance (b : ℝ) : AddCommGroup (B.Cap b) := by unfold Cap; infer_instance

def incl (a b : ℝ) : B.bar a b →+ B.Cap b where
  toFun x := ⟦⟨a, x⟩⟧
  map_zero' := (DirectLimit.zero_def _).symm
  map_add' x y := (DirectLimit.add_def
    (f := B.trans b) (G := fun a : ℝᵒᵈ ↦ B.bar a.ofDual b) a x y).symm

theorem rep : ∀ z : B.Cap b, ∃ a x, B.incl a b x = z :=
  DirectLimit.induction _ (fun a x ↦ ⟨a, x, rfl⟩)

theorem incl_inj : Function.Injective (B.incl a b) := by
  intro x y e
  obtain ⟨c, h, _, e⟩ := Quotient.exact e
  exact B.inj h e

theorem incl_trim (h : c ≤ a) (x) :
    B.incl c b (B.trim h le_rfl x) = B.incl a b x :=
  Quotient.sound ⟨c, le_rfl, h, B.trim_self _⟩

def send (s : ℝ) (hb : d ≤ b+s) : B.Cap b →+ B.Cap d :=
  let g (a : ℝᵒᵈ) : B.bar a.ofDual b →+ B.Cap d :=
    (B.incl _ _).comp {
      toFun := B.shift s le_rfl hb
      map_zero' := by
        have h := B.shift_add s (le_refl (a.ofDual+s)) hb 0 0
        simpa using h
      map_add' := B.shift_add _ _ _
    }
  have conn (a c : ℝᵒᵈ) (h : a ≤ c) (x) :
      g a x = g c (B.trans b a c h x) := by
    change B.incl _ _ (B.shift _ _ _ _) =
      B.incl _ _ (B.shift _ _ _ (B.trim _ _ x))
    have k : c.ofDual + s ≤ a.ofDual + s := by gcongr; exact h
    erw [← B.incl_trim k, trim_shift, shift_trim]
  { toFun := DirectLimit.lift (B.trans b) (fun i ↦ g i) conn
    map_zero' := DirectLimit.lift_zero g conn
    map_add' := DirectLimit.lift_add g conn }

theorem send_incl (s : ℝ) (ha : c ≤ a+s) (hb : d ≤ b+s) (x) :
    B.send s hb (B.incl a b x) = B.incl c d (B.shift s ha hb x) := by
  change B.incl _ _ (B.shift s le_rfl hb x) = _
  rw [← B.incl_trim ha, trim_shift]

theorem send_congr (hb : d ≤ b+s) (h : s = t) :
    B.send s hb = B.send t (h ▸ hb) := by subst t; rfl

theorem send_send (s t : ℝ) (hb : d ≤ b+s) (hd : f ≤ d+t) (z) :
    B.send t hd (B.send s hb z) = B.send (s+t) (by linarith) z := by
  obtain ⟨a, x, rfl⟩ := B.rep z
  rw [B.send_incl s le_rfl, B.send_incl t le_rfl, shift_shift, ← send_incl]

def proj (h : d ≤ b) : B.Cap b →+ B.Cap d :=
  B.send 0 (by simpa using h)

theorem proj_send (s : ℝ) (hb : d ≤ b+s) (hd : f ≤ d) (z) :
    B.proj hd (B.send s hb z) = B.send s (hd.trans hb) z := by
  rw [proj, send_send, B.send_congr _ (add_zero _)]

theorem send_proj (s : ℝ) (hb : d ≤ b) (hd : f ≤ d+s) (z) :
    B.send s hd (B.proj hb z) = B.send s (by linarith) z := by
  rw [proj, send_send, B.send_congr _ (zero_add _)]

theorem proj_proj (hb : d ≤ b) (hd : f ≤ d) (z) :
    B.proj hd (B.proj hb z) = B.proj (hd.trans hb) z :=
  B.proj_send _ _ _ _

theorem proj_incl (ha : c ≤ a) (hb : d ≤ b) (x) :
    B.proj hb (B.incl a b x) = B.incl c d (B.trim ha hb x) := by
  rw [proj, B.send_incl 0 (show c ≤ a+0 by simpa using ha), shift_zero]

theorem proj_self (z : B.Cap b) : B.proj le_rfl z = z := by
  obtain ⟨a, x, rfl⟩ := B.rep z
  rw [B.proj_incl le_rfl, trim_self]

theorem proj_surj (h : d ≤ b) : Function.Surjective (B.proj h) := by
  intro z
  obtain ⟨a, x, rfl⟩ := B.rep z
  obtain ⟨y, rfl⟩ := B.surj h x
  exact ⟨_, B.proj_incl le_rfl h y⟩

theorem proj_zero (h : d ≤ b) (z) :
    B.proj h z = 0 ↔ ∃ x, B.incl d b x = z := by
  constructor
  · obtain ⟨a, x, rfl⟩ := B.rep z
    rcases le_total d a with k | k
    · exact fun _ ↦ ⟨_, B.incl_trim k x⟩
    · rw [B.proj_incl le_rfl, ← map_zero (B.incl a d), B.incl_inj.eq_iff,
        ← Obj.Hom.mem_ker, ← B.exact k h, Obj.Hom.mem_range]
      rintro ⟨y, rfl⟩
      exact ⟨y, (B.incl_trim k y).symm⟩
  · rintro ⟨x, rfl⟩
    rw [B.proj_incl le_rfl, B.zero le_rfl (B.trim le_rfl h x), map_zero]

/-! Inverse limit of caps. -/

def whole : AddSubgroup (∀ b, B.Cap b) where
  carrier := {x | ∀ ⦃b d⦄ (h : d ≤ b), B.proj h (x b) = x d}
  zero_mem' := fun _ _ _ ↦ map_zero _
  add_mem' := by intro x y hx hy b d h; simp [hx h, hy h]
  neg_mem' := by intro x hx b d h; simp [hx h]

def get (b) : B.whole →+ B.Cap b where
  toFun x := x.val b
  map_zero' := rfl
  map_add' _ _ := rfl

theorem proj_get (h : d ≤ b) (x) : B.proj h (B.get b x) = B.get d x := x.property h

theorem ext {x y : B.whole} (h : ∀ b, B.get b x = B.get b y) : x = y :=
  Subtype.ext (funext h)

theorem of_seq {r : ℕ → ℝ} (hr : Monotone r) (cof : ∀ b, ∃ n, b ≤ r n)
    (z : ∀ n, B.Cap (r n)) (step : ∀ n, B.proj (hr (Nat.le_succ n)) (z (n+1)) = z n) :
    ∃ x, ∀ n, B.get (r n) x = z n := by
  have agree {i j} (h : i ≤ j) {b} (hb : b ≤ r i) :
      B.proj hb (z i) = B.proj (hb.trans (hr h)) (z j) := by
    induction j, h using Nat.le_induction with
    | base => rfl
    | succ j h ih => exact ih.trans (by rw [← step j, proj_proj])
  choose m hm using cof
  let x b := B.proj (hm b) (z _)
  have ex {b} {i} (h : b ≤ r i) : x b = B.proj h (z i) := by
    rcases le_total (m b) i with k | k
    · exact agree k (hm b)
    · exact (agree k h).symm
  have hx : x ∈ B.whole := by
    intro b d h
    rw [ex (hm b), proj_proj, ex (h.trans (hm b))]
  exact ⟨⟨x, hx⟩, fun _ ↦ (ex le_rfl).trans (B.proj_self _)⟩

theorem get_surj (b : ℝ) : Function.Surjective (B.get b) := by
  intro v
  let r (n : ℕ) := b+n
  have hr : Monotone r := by intro i j h; dsimp [r]; gcongr
  have cof (a) : ∃ n, a ≤ r n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (a-b)
    exact ⟨n, by dsimp [r]; linarith⟩
  obtain ⟨w, hw⟩ := B.proj_surj (show b ≤ r 0 by simp [r]) v
  choose f hf using fun n z ↦ B.proj_surj (hr (Nat.le_succ n)) z
  let z : ∀ n, B.Cap (r n) := Nat.rec w f
  obtain ⟨x, hx⟩ := B.of_seq hr cof z (fun n ↦ hf n (z n))
  refine ⟨x, ?_⟩
  rw [← hw, show w = z 0 from rfl, ← hx, proj_get]

def run (s : ℝ) : B.whole →+ B.whole where
  toFun x := ⟨fun b ↦ B.send s (sub_add_cancel b s).ge (B.get (b-s) x), by
    intro b d h
    dsimp only
    rw [proj_send, ← B.proj_get (show d-s ≤ b-s by gcongr), send_proj]⟩
  map_zero' := Subtype.ext (funext fun b ↦ by simp)
  map_add' x y := Subtype.ext (funext fun b ↦ by simp)

theorem send_get (s : ℝ) (h : d ≤ b+s) (x) :
    B.send s h (B.get b x) = B.get d (B.run s x) := by
  change _ = B.send s _ (B.get (d-s) x)
  rw [← B.proj_get (show d-s ≤ b by linarith), send_proj]

def suf (a : ℝ) : AddSubgroup B.whole := (B.get a).ker

theorem mem_suf {x} : x ∈ B.suf a ↔ B.get a x = 0 := .rfl

theorem anti : Antitone B.suf := by
  intro a b h x hx
  rw [mem_suf, ← B.proj_get h, B.mem_suf.mp hx, map_zero]

theorem range_incl {x} (hx : x ∈ B.suf a) : ∃ z, B.incl a b z = B.get b x := by
  rcases le_total a b with h | h
  · rw [← B.proj_zero h, proj_get]
    exact hx
  · exact ⟨0, by rw [map_zero, B.mem_suf.mp (B.anti h hx)]⟩

theorem see_ex (a b) : ∃ g : B.suf a →+ B.bar a b, ∀ x, B.incl a b (g x) = B.get b x := by
  choose g hg using fun x : B.suf a ↦ B.range_incl (b := b) x.property
  exact ⟨⟨⟨g, B.incl_inj (by simp [hg])⟩, fun _ _ ↦ B.incl_inj (by simp [hg])⟩, hg⟩

public theorem hasWitness : Nonempty B.Witness := by
  choose see he using B.see_ex
  refine ⟨⟨B.whole, B.suf, B.run, B.anti, ?_, ?_, ?_, ?_, ?_, ?_, see, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    obtain ⟨a, z, e⟩ := B.rep (B.get 0 x)
    refine ⟨min a 0, ?_⟩
    rw [mem_suf, ← B.proj_get (min_le_right a 0), ← e, proj_zero]
    exact ⟨_, B.incl_trim (min_le_left ..) z⟩
  · intro x hx
    exact B.ext (fun b ↦ by rw [map_zero]; exact hx b)
  · intro x hx
    simp only [mem_suf, map_sub, sub_eq_zero] at hx ⊢
    apply B.of_seq (r := fun n ↦ n) (fun _ _ h ↦ Nat.cast_le.mpr h)
      (fun b ↦ ⟨_, Nat.le_ceil b⟩) (fun n ↦ B.get n (x n))
    intro n
    rw [proj_get, hx]
  · intro x
    apply B.ext
    intro b
    rw [← B.send_get 0 (add_zero b).ge]
    exact B.proj_self _
  · intro s t x
    apply B.ext
    intro b
    rw [← B.send_get t (sub_add_cancel b t).ge,
      ← B.send_get s (sub_add_cancel _ s).ge, send_send, send_get]
  · intro s x a hx
    rw [mem_suf, ← B.send_get s le_rfl, B.mem_suf.mp hx, map_zero]
  · intro a b z
    rcases le_total a b with h | h
    · obtain ⟨x, hx⟩ := B.get_surj b (B.incl a b z)
      have hy : x ∈ B.suf a := by
        rw [mem_suf, ← B.proj_get h, hx, proj_zero]
        exact ⟨_, rfl⟩
      exact ⟨⟨x, hy⟩, B.incl_inj ((he ..).trans hx)⟩
    · exact ⟨0, by rw [map_zero, B.zero h z]⟩
  · intro a b x
    rw [← B.incl_inj.eq_iff, he, map_zero, mem_suf]
  · intro a b c d ha hb x
    apply B.incl_inj
    rw [← proj_incl, he, he, proj_get]
  · intro s a b c d ha hb x
    apply B.incl_inj
    rw [← send_incl, he, he, send_get]

@[expose] public section

def witness : B.Witness := Classical.choice B.hasWitness

/-- Reconstructed complete two-sided tower. -/
@[implicit_reducible]
def tower : Tower M where
  __ := B.witness
  bar := B.bar
  trim_ex ha hb := ⟨_, B.witness.trim ha hb⟩
  slide_ex s _ _ := ⟨_, B.semi_shift .., B.witness.shift s le_rfl le_rfl⟩

@[simp] theorem tower_trim (ha : c ≤ a) (hb : d ≤ b) :
    B.tower.trim ha hb = B.trim ha hb := by
  ext x
  obtain ⟨x, rfl⟩ := B.tower.surj a b x
  exact (B.tower.trim_see ha hb x).trans (B.witness.trim ha hb x).symm

@[simp] theorem tower_shift (s : ℝ) (ha : c ≤ a+s) (hb : d ≤ b+s) :
    B.tower.bars.shift s ha hb = B.shift s ha hb := by
  funext x
  obtain ⟨x, rfl⟩ := B.tower.surj a b x
  exact (B.tower.bars_shift_see s ha hb x).trans (B.witness.shift s ha hb x).symm

@[simp] theorem tower_slide (s a b : ℝ) :
    B.tower.slide s a b = B.shift s le_rfl le_rfl := by
  funext x
  obtain ⟨x, rfl⟩ := B.tower.surj a b x
  exact (B.tower.slide_see s x).trans (B.witness.shift s le_rfl le_rfl x).symm

end

end OAI.NumberTheory.ShaFiniteness.Tower.Bars
