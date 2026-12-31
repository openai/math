module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Keystone
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastPrice
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
# Infinitesimal clearance by a ray

The unary criterion uses a sequence of positive live widths tending
to zero with yaw zero and high ticket full at that width. Clearance
trials for a term use those widths offset against the term's limiting
width, and minus the term yaw.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Topology

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}

structure Rill (e : Edict M D ι) (o : Office M D) where
  width : ℕ → Qty
  white (n) : e.st.F.White (width n)
  live (n) : e.head.live (width n) 0
  small : Tendsto width atTop (𝓝 0)
  low : Tendsto (fun n => Lab.qr (e.head.label (width n) 0)) atTop (𝓝 0)
  tall (n) : OrdLE e.st (width n) ⊤ (o.duo.hi 0)

theorem Heading.Valid.label_smul_zero {F} {h : Heading D ι} (k : h.Valid F)
    (x : Qty) (t : ℚ) : h.label (t • x) 0 = t • h.label x 0 :=
  let f : Qty →+ (ι → ℚ) := {
    toFun x := h.label x 0
    map_zero' := by simpa using k.label_add 0 0 0 0
    map_add' x y := by simpa using k.label_add x y 0 0 }
  map_rat_smul f t x

variable {e : Edict M D ι} {o : Office M D}

theorem Keystone.rill (k : Keystone e o) : Nonempty (Rill e o) := by
  obtain ⟨x,h⟩ := k.ray
  obtain ⟨t,_,p,q⟩ := exists_seq_strictAnti_tendsto (0:ℚ)
  refine ⟨⟨fun n => (t n) • x,
    fun n => (k.basic.heading.bright (h _ (p n)).1).1,
    fun n => (h _ (p n)).1, ?_, ?_, fun n => (h _ (p n)).2⟩⟩
  · simpa using q.smul_const x
  · simp_rw [k.basic.heading.label_smul_zero,map_smul]
    simpa using q.smul_const (Lab.qr (e.head.label x 0))

namespace Rill

variable (p : Rill e o)

def d : Shifts I D :=
  fun t n => stillEntry (p.width n - t.width) (-t.yaw)

def dx (t : Entry I D) (k : I → ℕ) : Entry I D :=
  ⟨-t.width, fun i => p.width (k i) - t.width, -t.yaw⟩

theorem width_d (t n) : (p.d t n+t).width = p.width n := sub_add_cancel _ _

theorem yaw_d (t n) : (p.d t n+t).yaw = 0 := neg_add_cancel _

theorem d_live (t n) : e.head.Live (p.d t n+t) := by
  rw [Heading.Live,p.width_d,p.yaw_d]
  exact p.live n

theorem near : NearZero e p.d where
  displace t _ := by simp only [Heading.lab,p.width_d,p.yaw_d]; exact p.low
  live t _ := .of_forall (p.d_live t)

theorem dx_blank (t k) : (p.dx t k + t).WhiteBlank :=
  ⟨neg_add_cancel _, neg_add_cancel _⟩

variable {a : Stair M} {A : I → Tokens} {t : Entry I D}

theorem cash (r : a.Ready e.st e.roles A) (h : e.st.F.supports t.width) (n) :
    a.Cash e.st (p.d t n) :=
  r.cash_still ((p.white n).supports.sub h) _

theorem drift (r : a.Ready e.st e.roles A) (h : e.st.F.supports t.width) :
    Sluggish e.st.U (fun k => a.Cash e.st (p.dx t k)) :=
  r.cash_slow (y := fun n => p.width n - t.width) h.neg
    (.of_forall fun n => (p.white n).supports.sub h)
    (.of_forall fun n => by simpa using sub_le_sub_right (p.white n).nonneg t.width)
    (by simpa using p.small.sub_const t.width)
    _

end Rill

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
