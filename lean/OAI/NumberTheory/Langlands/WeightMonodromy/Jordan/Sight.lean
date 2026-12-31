module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Cargo
public import OAI.NumberTheory.Langlands.Stripe
public import OAI.NumberTheory.Langlands.Tile.Lines
public import OAI.NumberTheory.Langlands.Tile.Peek
public import OAI.ArithmeticGeometry.Langlands.Codec.Carries
import OAI.SetTheory.Langlands.QuasiFew

/-!
# Stripes used for recovery

Outer stripe on the passive suffix. Inner stripe in each matched orbit: one active suffix
variable with passive offset, joined with d coordinates on the passive suffix.

-/

open OAI.LinearAlgebra.Langlands

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

section
variable {W V U : Type} [AddCommGroup W] [AddCommGroup V] [AddCommGroup U]
variable {H : AddSubgroup W} {f : W → V}

lemma Along.comp (hf : Along H f) (g : V →+ U) : Along H (fun x => g (f x)) :=
  fun x y hy => by dsimp only; rw [hf x y hy, map_add]

def Along.kernel (hf : Along H f) : AddSubgroup W where
  carrier := {x | x ∈ H ∧ f x = 0}
  zero_mem' := ⟨H.zero_mem, hf.zero⟩
  add_mem' := by
    rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
    exact ⟨H.add_mem hx hy, by rw [hf x y hy, ex, ey, zero_add]⟩
  neg_mem' := by
    rintro x ⟨hx,ex⟩
    exact ⟨H.neg_mem hx, by rw [hf.neg hx, ex, neg_zero]⟩

lemma Along.sub_mem_kernel (hf : Along H f) (x y) :
    x-y ∈ hf.kernel ↔ x-y ∈ H ∧ f x = f y :=
  and_congr_right fun h => by rw [← hf.cong x y h, sub_eq_zero]

variable [Finite W] [Finite V]

lemma equip_pair {I : Type} (p : W → I) (hp : Equip p)
    (h : ∀ y, ∃ z, ∀ x, p (x + z) = p x ∧ f (x + z) = f x + y) :
    Equip (fun x => (p x, f x)) := by
  choose g hg using h
  let e : W × V ≃ W × V := {
    toFun t := (t.1 + g t.2, t.2)
    invFun t := (t.1 - g t.2, t.2)
    left_inv t := Prod.ext (add_sub_cancel_right ..) rfl
    right_inv t := Prod.ext (sub_add_cancel ..) rfl
  }
  let e' : W × V ≃ W × V := {
    toFun t := (t.1, f t.1 + t.2)
    invFun t := (t.1, -f t.1 + t.2)
    left_inv t := Prod.ext rfl (neg_add_cancel_left ..)
    right_inv t := Prod.ext rfl (add_neg_cancel_left ..)
  }
  refine (Equip.prod_fst.comp (Equip.equiv e)).cancel ?_
  have he : (fun x => (p x, f x)) ∘ (Prod.fst ∘ e) = Prod.map p id ∘ e' :=
    funext fun t => Prod.ext (hg t.2 t.1).1 (hg t.2 t.1).2
  rw [he]
  exact (hp.prodMap Equip.id).comp (Equip.equiv e')

variable (κ : Type) [Finite κ]

def readKernel (H : AddSubgroup W) : Reading (κ → W) :=
  Reading.coset {
    carrier := {x | ∀ k, x k ∈ H}
    zero_mem' _ := H.zero_mem
    add_mem' hx hy k := H.add_mem (hx k) (hy k)
    neg_mem' hx k := H.neg_mem (hx k)
  }

omit [Finite W] [Finite κ] in
lemma readKernel_same (H : AddSubgroup W) (x y) :
    (readKernel κ H).part.same x y ↔ ∀ k, x k - y k ∈ H := by
  rw [readKernel, Reading.coset_same]
  rfl

def strip (H : AddSubgroup W) (f : W → V)
    (h : ∀ y, ∃ z ∈ H, ∀ x, f (x+z) = f x + y) : Stripe (κ → W) (κ → V) where
  base := readKernel κ H
  x w k := f (w k)
  equip := by
    refine equip_pair _ (Reading.equip _) (fun y => ?_)
    choose z hz hz' using fun k => h (y k)
    refine ⟨z, fun x => ⟨?_, funext fun k => hz' k (x k)⟩⟩
    rw [Partn.label_eq, readKernel_same]
    intro k
    rw [Pi.add_apply, add_sub_cancel_left]
    exact hz k

end

namespace Reel
variable {S : Spindle} (e : Reel S)
variable (κ : Type) [Finite κ]

def outer : Stripe (κ → e.W) (κ → S.v → e.tail) :=
  strip κ e.base e.wheels (by
    intro y
    obtain ⟨z,hz,hz'⟩ := e.wheels_onto y
    exact ⟨z,hz,fun x => by rw [e.wheels_along x z hz, hz']⟩)

lemma outer_base : (e.outer κ).base = readKernel κ e.base := rfl

lemma wheels_kernel : e.wheels_along.kernel = e.inner := by
  ext x
  exact (e.inner_iff x).symm

lemma outer_full : (e.outer κ).full = readKernel κ e.inner := by
  ext x y
  rw [Stripe.full_same, outer_base, readKernel_same, readKernel_same,
    ← wheels_kernel, funext_iff, ← forall_and]
  exact forall_congr' fun _ => (e.wheels_along.sub_mem_kernel ..).symm

def lane (u : S.v → e.tail) : AddSubgroup e.W :=
  (e.wheels_along.comp (rowDot u)).kernel

lemma lane_base (u) : e.lane u ≤ e.base := fun _ h => h.1

lemma outer_line (u) : (e.outer κ).line u = readKernel κ (e.lane u) := by
  ext x y
  rw [Stripe.line_same, outer_base, readKernel_same, readKernel_same, ← forall_and]
  exact forall_congr' fun _ => ((e.wheels_along.comp (rowDot u)).sub_mem_kernel ..).symm

/-- Data for an inner stripe (one matched orbit). -/
structure Cog (h : ℕ) where
  a : e.W
  prim : PrimitiveVec a
  active : e.Active a
  offset : S.v → e.tail
  D : (S.v → e.tail) →ₗ[e.tail] (Fin h → e.tail)
  surj : Function.Surjective D

namespace Cog
variable {e} {h : ℕ} (c : e.Cog h)

def f (y : Fin h → e.tail) (x : e.W) : e.R :=
  c.a ⬝ᵥ x + e.hi.inj (c.offset ⬝ᵥ e.wheels x + y ⬝ᵥ c.D (e.wheels x))

def teeth (x : e.W) : Lines h → e.tail
  | none => e.hi.suf (c.f 0 x)
  | some i => c.D (e.wheels x) i

lemma along (y : Fin h → e.tail) : Along e.base (c.f y) := by
  intro x z hz
  simp only [f, e.wheels_along x z hz, dotProduct_add, map_add]
  abel

lemma shift (u : Lines h → e.tail) :
    ∃ z ∈ e.base, ∀ x, c.teeth (x + z) = c.teeth x + u := by
  obtain ⟨w,hw⟩ := c.surj (u ∘ some)
  have hp : PrimitiveVec (e.cut c.a) := ((e.active_iff _).mp c.active).symm ▸ c.prim
  obtain ⟨z,hz,hza,hzw⟩ := e.onto₂ hp (e.hi.inj (u none - c.offset ⬝ᵥ w)) w
  have he : c.f 0 z = e.hi.inj (u none) := by
    rw [f, zero_dotProduct, hza, hzw, add_zero, ← map_add, sub_add_cancel]
  refine ⟨z,hz,fun x => ?_⟩
  funext i
  cases i with
  | none => rw [Pi.add_apply, teeth, teeth, c.along 0 x z hz, he, e.hi.suf_add_inj]
  | some i =>
    rw [Pi.add_apply, teeth, teeth, e.wheels_along x z hz, hzw, map_add, hw]
    rfl

def stripe : Stripe (κ → e.W) (κ → Lines h → e.tail) :=
  strip κ e.base c.teeth c.shift

lemma stripe_base : (c.stripe κ).base = readKernel κ e.base := rfl

def core : AddSubgroup e.W := (e.wheels_along.comp c.D.toAddMonoidHom).kernel

lemma core_base : c.core ≤ e.base := fun _ h => h.1

lemma core_lane {u} (hu : ∃ b, ∀ w, u ⬝ᵥ w = b ⬝ᵥ c.D w) : c.core ≤ e.lane u := by
  obtain ⟨b,hb⟩ := hu
  intro x hx
  refine ⟨hx.1,?_⟩
  show u ⬝ᵥ e.wheels x = 0
  rw [hb, show c.D (e.wheels x) = 0 from hx.2, dotProduct_zero]

lemma teeth_eq (x y) :
    (x-y ∈ e.base ∧ c.teeth x = c.teeth y) ↔
    x-y ∈ c.core ∧ e.hi.suf (c.f 0 x) = e.hi.suf (c.f 0 y) := by
  rw [core, Along.sub_mem_kernel]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨⟨h₁,funext fun i => congrFun h₂ (some i)⟩, congrFun h₂ none⟩
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    refine ⟨h₁,?_⟩
    funext i; cases i
    · exact h₃
    · exact congrFun h₂ _

lemma full_same (x y) :
    (c.stripe κ).full.part.same x y ↔
    ∀ k, x k - y k ∈ c.core ∧ e.hi.suf (c.f 0 (x k)) = e.hi.suf (c.f 0 (y k)) := by
  rw [Stripe.full_same, stripe_base, readKernel_same, funext_iff, ← forall_and]
  exact forall_congr' fun k => c.teeth_eq ..

lemma teeth_dot (b : Fin h → e.tail) (x) :
    withOne b ⬝ᵥ c.teeth x = e.hi.suf (c.f b x) := by
  have hf : c.f b x = c.f 0 x + e.hi.inj (b ⬝ᵥ c.D (e.wheels x)) := by
    rw [f, f, zero_dotProduct, add_zero, map_add, add_assoc]
  rw [hf, e.hi.suf_add_inj, dotProduct, Fintype.sum_option, withOne, one_mul]
  rfl

lemma line_same (b) (x y) :
    ((c.stripe κ).line (withOne b)).part.same x y ↔
    ∀ k, x k - y k ∈ e.base ∧ e.hi.suf (c.f b (x k)) = e.hi.suf (c.f b (y k)) := by
  rw [Stripe.line_same, stripe_base, readKernel_same, ← forall_and]
  refine forall_congr' fun k => and_congr_right fun _ => ?_
  rw [← teeth_dot, ← teeth_dot]
  rfl

/-- A side's row matches this cog and on the suffix coordinates is represented
by (1,b). -/
def Match (r : e.W) (b : Fin h → e.tail) : Prop :=
  e.cut r = c.a ∧
    ∀ w, (fun i : S.v => e.hi.tail (r i)) ⬝ᵥ w = c.offset ⬝ᵥ w + b ⬝ᵥ c.D w

lemma hit {r b} (hr : c.Match r b) {x} (hx : x ∈ e.base) :
    r ⬝ᵥ x = c.f b x := by
  rw [← e.row_dot hx, hr.1, hr.2, f]

end Cog
end Reel

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

end
end

/-!
# Applying the box estimates

* Low column body drift into a connected row box.
* Sharp suffix boxes for ordinary rows.
* Sharp suffix boxes relative to the first passive coordinate reading.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open NumberField

variable {S : Spindle}

namespace Reel
variable (e : Reel S)

lemma lo_loss : e.lo.loss ≤ Real.log S.c.carry := by
  unfold Tile.loss
  rw [funext e.lo_ok.sec]
  exact ((S.c.fewAdd_τ e.o).postcomp e.red).quasiLoss_le

def LinkTest (n : ℕ) (col row : e.W) (r : ℝ) : Prop :=
  ∃ t, e.red t = row ⬝ᵥ col ∧ house (t : S.E) * S.c.base ^ e.o ≤ r * Calls.slack n

lemma LinkTest.mono {e : Reel S} {n col row r r'}
    (h : e.LinkTest n col row r) (hr : r ≤ r') : e.LinkTest n col row r' := by
  obtain ⟨t, ht, ht'⟩ := h
  exact ⟨t, ht, ht'.trans <| mul_le_mul_of_nonneg_right hr
    (zero_le_one.trans (slack_one _))⟩

lemma dot_lift {n col row r} (h : e.LinkTest n col row r) (x) :
    InBox e.red (S.c.C * Calls.slack n * r) (e.lo.sec x * (row ⬝ᵥ col)) := by
  obtain ⟨t, ht, ht'⟩ := h
  have box : InBox e.red (house (t : S.E)) (row ⬝ᵥ col) := ⟨t, ht, le_rfl⟩
  refine ((e.lo_ok.inBox x).mul box).mono ?_
  have := S.c.C_pos
  linear_combination S.c.C * ht'

lemma drift_col_box {n col row r} (h : e.LinkTest n col row r) (hr : 0 ≤ r) :
    (e.lo.col col).drift (box e.red r (rowDot row)) ≤
      Module.finrank ℚ S.E * Real.log (8*S.c.C * Calls.slack n + 5) := by
  have hc : 0 ≤ 2*S.c.C * Calls.slack n :=
    mul_nonneg (mul_nonneg (by norm_num) S.c.C_pos.le) (zero_le_one.trans (slack_one _))
  rw [show 8*S.c.C * Calls.slack n + 5 = 1 + 4 * (2*S.c.C * Calls.slack n + 1) by ring]
  apply drift_box hr hc
  apply Body.push_le.mpr
  rintro _ ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩
  apply (mem_box (mul_nonneg hc hr) _).mpr
  show InBox _ _ (row ⬝ᵥ ((e.lo.sec a - e.lo.sec b) • col))
  rw [dotProduct_smul, smul_eq_mul, sub_mul]
  exact ((e.dot_lift h a).sub (e.dot_lift h b)).mono (le_of_eq (by ring))

lemma peek_seen (n : ℕ) {r : e.W} (hr : PrimitiveVec r) (κ : Type) [Finite κ] :
    e.Seen n (e.hi.peek κ r) (box e.red (e.wide n) (rowDot r)) := by
  refine ⟨⊤, rowDot r, (fun x y _ => map_add ..), ?_,?_⟩
  · intro x
    rw [mem_box (wide_nonneg ..)]
    simp
  · intro x y
    rw [e.hi.peek_part κ (hr.map e.hi.tail)]
    change e.hi.peeks r x = e.hi.peeks r y ↔ _
    rw [funext_iff]
    simp [Tile.peeks, rowDot]

namespace Cog
variable {e} {h : ℕ} (c : e.Cog h) (n : ℕ) (κ : Type) [Finite κ]

lemma line_seen {r b} (hr : c.Match r b) :
    e.Seen n ((c.stripe κ).line (withOne b))
      (box e.red (e.wide n) (rowDot r) ⊓ Body.subgroup e.base) := by
  refine ⟨e.base, c.f b, c.along b, ?_, c.line_same κ b⟩
  intro x
  change x ∈ box _ _ _ ∧ x ∈ e.base ↔ _
  rw [and_comm, mem_box (wide_nonneg ..)]
  refine and_congr_right fun hx => ?_
  rw [← c.hit hr hx]
  rfl

lemma full_seen :
    ∃ A, A ≤ Body.subgroup c.core ∧ e.Seen n (c.stripe κ).full A := by
  have hcf : Along c.core (c.f 0) :=
    fun x y hy => c.along _ _ _ (c.core_base hy)
  obtain ⟨A,hA⟩ := hcf.exists_box e.red (wide_nonneg e n)
  exact ⟨A,fun x hx => ((hA x).mp hx).1,
    c.core, c.f 0, hcf, hA, c.full_same κ⟩

end Cog
end Reel

lemma Tape.drift {d : Dial} (t : Tape S d) {I : Tags}
    (col row : ∀ j, I j → (t j).W) (r : ∀ j, I j → ℝ)
    (h : ∀ j i, (t j).LinkTest (d.n j) (col j i) (row j i) (r j i)) (hr : ∀ j i, 0 ≤ r j i) :
    Cheap d.unit (fun j i => ((t j).lo.col (col j i)).drift
      (box (t j).red (r j i) (rowDot (row j i)))) := by
  have := S.c.C_pos
  exact ((cheap_log d (8*S.c.C) 5 (by positivity) (by norm_num)).mul
    (Module.finrank ℚ S.E)).of_le (fun j i => (t j).drift_col_box (h j i) (hr j i))


end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
