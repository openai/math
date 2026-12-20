module

public import OAI.NumberTheory.ShaFiniteness.Flags.Convex
public import OAI.NumberTheory.ShaFiniteness.Flags.ProductFlag

/-!
# Two-copy test for switching

We notice that both the convexity step *and* the short pairing estimate of
the switching proof can be based simply on the final cut cost being submodular
on the product lattice and dominating the absolute length difference. The
cost construction for actual reductions is separate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Terminal
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Set
open scoped unitInterval
universe u

variable {L : Type u} [RankLat L]

/-- Test cost axioms. The domain (finite-height cuts) is a sublattice. -/
structure Link (dom : Set L) where
  lattice : IsSublattice dom
  top_mem : ⊤ ∈ dom
  bot_mem : ⊥ ∈ dom
  fee : L → L → ℝ
  bot : fee ⊥ ⊥ = 0
  top : fee ⊤ ⊤ = 0
  bound {a b} : a ∈ dom → b ∈ dom → |len a - len b| ≤ fee a b
  submod {a b c d} : a ∈ dom → b ∈ dom → c ∈ dom → d ∈ dom →
    fee (a ⊓ c) (b ⊓ d) + fee (a ⊔ c) (b ⊔ d) ≤ fee a b + fee c d

namespace Link

variable {D : Set L} (p : Link D)

theorem nonneg {a b} (ha : a ∈ D) (hb : b ∈ D) : 0 ≤ p.fee a b :=
  (abs_nonneg _).trans (p.bound ha hb)

structure Free (a b : L) : Prop where
  left : a ∈ D
  right : b ∈ D
  zero : p.fee a b = 0


theorem free_top : p.Free ⊤ ⊤ := ⟨p.top_mem, p.top_mem, p.top⟩

theorem free_bot : p.Free ⊥ ⊥ := ⟨p.bot_mem, p.bot_mem, p.bot⟩

variable {p} {a b c d : L}

theorem Free.len_eq (h : p.Free a b) : len a = len b :=
  sub_eq_zero.mp (abs_nonpos_iff.mp ((p.bound h.left h.right).trans h.zero.le))

theorem Free.lattice (h : p.Free a b) (k : p.Free c d) :
    p.Free (a ⊓ c) (b ⊓ d) ∧ p.Free (a ⊔ c) (b ⊔ d) := by
  have i := p.lattice.infClosed h.left k.left
  have i' := p.lattice.infClosed h.right k.right
  have j := p.lattice.supClosed h.left k.left
  have j' := p.lattice.supClosed h.right k.right
  have l := p.submod h.left h.right k.left k.right
  rw [h.zero, k.zero] at l
  exact ⟨⟨i, i', by linarith [p.nonneg i i', p.nonneg j j']⟩,
    ⟨j, j', by linarith [p.nonneg i i', p.nonneg j j']⟩⟩

variable [FlagTheory.{u}] (p)

/-- Cost-free match on all levels. -/
def Match (x y : F L) : Prop := ∀ t, p.Free (cut x t) (cut y t)

/-- Cost on a pair of (typically simple) flags. -/
def cost (x y : F L) : ℝ := ∫ t, p.fee (cut x t) (cut y t)

variable {x y z w : F L} {p}


theorem Match.len_eq (h : p.Match x y) : len x = len y := by
  rw [len_eq_cut, len_eq_cut]
  simp_rw [tailLen, fun t => (h t).len_eq]

theorem Match.cost (h : p.Match x y) : p.cost x y = 0 := by
  simp [Link.cost, fun t => (h t).zero]

theorem Match.shift (h : p.Match x y) (r : ℝ) : p.Match (shift x r) (shift y r) :=
  fun t => by rw [cut_shift, cut_shift]; exact h _

theorem Match.inf (h : p.Match x y) (k : p.Match z w) : p.Match (x ⊓ z) (y ⊓ w) :=
  fun t => by rw [cut_inf, cut_inf]; exact ((h t).lattice (k t)).1

theorem Match.sup (h : p.Match x y) (k : p.Match z w) : p.Match (x ⊔ z) (y ⊔ w) :=
  fun t => by rw [cut_sup, cut_sup]; exact ((h t).lattice (k t)).2

variable (p)

theorem cost_shift (r : ℝ) (x y : F L) : p.cost (shift x r) (shift y r) = p.cost x y := by
  simp_rw [cost, cut_shift]
  exact integral_sub_right_eq_self (fun t => p.fee (cut x t) (cut y t)) _

theorem cost_dil {r : ℝ} (hr : 0 < r) (x y : F L) :
    p.cost (dil r x) (dil r y) = r * p.cost x y := by
  simp_rw [cost, cut_dil hr]
  simpa only [abs_of_pos hr, smul_eq_mul] using
    Measure.integral_comp_div (fun t => p.fee (cut x t) (cut y t)) r


private abbrev Duo (L : Type u) := WProd (fun _ : Bool => L) (fun _ => ⟨1, one_pos⟩)

private def bothCut (a b : L) : Duo L := WProd.mk (fun i => if i then b else a)

private def both (x y : F L) : F (Duo L) := WProd.join (fun i => if i then y else x)

private theorem both_cut (x y : F L) (t : ℝ) :
    cut (both x y) t = bothCut (cut x t) (cut y t) := by
  rw [both, WProd.cut_join]
  exact WProd.ext (by rintro (_|_) <;> rfl)

private theorem both_chord (x y z w : F L) (t : I) :
    both (chord x z t) (chord y w t) = chord (both x y) (both z w) t := by
  apply WProd.get_ext
  rintro (_|_) <;> rw [both, WProd.get_join, WProd.get_chord,
    both, both, WProd.get_join, WProd.get_join] <;> rfl


/-- Joint convexity. -/
theorem cost_chord (hx : SimpleOn D x) (hy : SimpleOn D y)
    (hz : SimpleOn D z) (hw : SimpleOn D w) (t : I) :
    p.cost (chord x z t) (chord y w t) ≤
      (1 - (t : ℝ)) * p.cost x y + t * p.cost z w := by
  let U : Set (Duo L) := {a | ∀ i, a i ∈ D}
  have hU : IsSublattice U :=
    ⟨fun _ ha _ hb i => p.lattice.supClosed (ha i) (hb i),
     fun _ ha _ hb i => p.lattice.infClosed (ha i) (hb i)⟩
  have s {x y} (hx : SimpleOn D x) (hy : SimpleOn D y) : SimpleOn U (both x y) := by
    constructor
    · apply (hx.simple.finite.image2 bothCut hy.simple.finite).subset
      rintro _ ⟨r,rfl⟩
      rw [both_cut]
      exact mem_image2_of_mem (mem_range_self _) (mem_range_self _)
    · intro r
      rw [both_cut]
      rintro (_|_)
      · exact hx.mem r
      · exact hy.mem r
  let f (a : Duo L) := p.fee (a false) (a true)
  have e (x y) : p.cost x y = spread f (both x y) := by
    rw [spread_eq_integral (show f ⊤ = 0 from p.top)]
    simp_rw [both_cut]
    rfl
  rw [e, e, e, both_chord]
  exact (s hx hy).spread_chord_le (s hz hw) hU p.bot
    (fun _ ha _ hb => p.submod (ha _) (ha _) (hb _) (hb _)) t

end Link
end Terminal
end OAI.NumberTheory.ShaFiniteness
