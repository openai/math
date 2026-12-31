module

public import OAI.NumberTheory.Langlands.LatticeModifications.SaleBook
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesSnapshot
public import OAI.NumberTheory.Langlands.ULPlan.Complete
public import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Running arrays on a physical window

Use the Huge plan of the measured Serre ultralimit to permit both tight finite-rank
and loose infinite-rank parts of the window in a single category. Prefix
arrays themselves induce calculations with finite snapshots.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sound


open Filter
open scoped ENNReal Ac Topology

universe u v
variable {I : Type u} {U : UFrame I} (S : Sound U)
  {C : I → Ac.{v}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{max u v}]
  {X Y : ∀ i, C i}

omit [Serre.Available] in
def length (i : I) : Length (C i) ℝ where
  toFun X := len _ X / S.scale i
  zero := by simp
  add h := by rw [Length.add _ h, add_div]
  nonneg _ := div_nonneg (Length.nonneg ..) (S.scale_pos _).le

/-- Weighting at the given units. -/
def plan (C : I → Ac) [∀ i, Abel (C i)] [∀ i, Measured (C i)] : ULPlan U C :=
  U.huge (fun i => (S.length i).en)

/-- Window. -/
@[instance_reducible]
def base (X : ∀ i, C i) : (S.plan C).cat := (S.plan C).obj X trivial

def map (f : ∀ i, Mor (X i) (Y i)) : Mor (S.base X) (S.base Y) :=
  (S.plan C).map _ _ f

def sub (x : ∀ i, Sb (X i)) : Sb (S.base X) := (S.plan C).sub _ x

lemma sub_surjective : Function.Surjective (S.sub (X := X)) :=
  (S.plan C).sub_surjective (S.base X)

@[simp]
lemma sub_sup (x y : ∀ i, Sb (X i)) : S.sub (x ⊔ y) = S.sub x ⊔ S.sub y :=
  (S.plan C).sub_sup (S.base X) x y

@[simp]
lemma sub_inf (x y : ∀ i, Sb (X i)) : S.sub (x ⊓ y) = S.sub x ⊓ S.sub y :=
  (S.plan C).sub_inf (S.base X) x y

@[simp]
lemma sub_bot : S.sub (X := X) ⊥ = ⊥ := (S.plan C).sub_bot (S.base X)

@[simp]
lemma sub_top : S.sub (X := X) ⊤ = ⊤ := (S.plan C).sub_top (S.base X)

lemma sub_push (f : ∀ i, Mor (X i) (Y i)) (x : ∀ i, Sb (X i)) :
    S.sub (fun i => (f i).push (x i)) = (S.map f).push (S.sub x) :=
  (S.plan C).sub_push (S.base X) (S.base Y) f x

lemma sub_pull (f : ∀ i, Mor (X i) (Y i)) (y : ∀ i, Sb (Y i)) :
    S.sub (fun i => (f i).pull (y i)) = (S.map f).pull (S.sub y) :=
  (S.plan C).sub_pull (S.base X) (S.base Y) f y

variable {x y : ∀ i, Sb (X i)}

lemma sub_mono (h : ∀ᶠ i in U.f, x i ≤ y i) : S.sub x ≤ S.sub y :=
  (S.plan C).sub_mono_ae (S.base X) h

lemma sub_congr (h : ∀ᶠ i in U.f, x i = y i) : S.sub x = S.sub y :=
  (S.plan C).sub_congr_ae (S.base X) h

omit [Serre.Available] in
lemma weight_eGap (i : I) {Z : C i} (a b : Sb Z) :
    ((S.plan C).weight i).eGap a b = ENNReal.ofReal (gap a b / S.scale i) := by
  rw [Sb.gap_eq_rk]
  rfl

variable (x y)

lemma tendsto_sb :
    Tendsto (fun i => ENNReal.ofReal (rk (x i) / S.scale i)) U.f
      (𝓝 ((elen _).sb (S.sub x))) :=
  (S.plan C).transfers.sb (S.base X) x

lemma tendsto_eGap :
    Tendsto (fun i => ENNReal.ofReal (gap (x i) (y i) / S.scale i)) U.f
      (𝓝 ((elen _).eGap (S.sub x) (S.sub y))) := by
  simp_rw [← S.weight_eGap]
  exact (S.plan C).transfers.eGap (S.base X) x y

omit [Serre.Available] in
lemma recover {I : Type*} {f : I → ℝ} {l : Filter I} {a : ℝ≥0∞}
    (hn : ∀ i, 0 ≤ f i) (ht : Tendsto (fun i => ENNReal.ofReal (f i)) l (𝓝 a))
    (ha : a ≠ ⊤) : Tendsto f l (𝓝 a.toReal) :=
  ((ENNReal.tendsto_toReal ha).comp ht).congr fun _ => ENNReal.toReal_ofReal (hn _)

lemma sub_le_tendsto :
    S.sub x ≤ S.sub y ↔ Tendsto (fun i => gap (x i) (y i) / S.scale i) U.f (𝓝 0) := by
  rw [sub, sub, ULPlan.sub_le_iff]
  simp_rw [S.weight_eGap]
  constructor
  · intro h
    simpa using recover (fun i => div_nonneg (gap_nonneg ..) (S.scale_pos i).le) h ENNReal.zero_ne_top
  · intro h
    simpa using ENNReal.tendsto_ofReal h

lemma sub_le_iff :
    S.sub x ≤ S.sub y ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, gap (x i) (y i) ≤ ε * S.scale i := by
  rw [sub_le_tendsto, tendsto_order]
  constructor
  · intro h ε hε
    exact (h.2 ε hε).mono fun i hi => (div_le_iff₀ (S.scale_pos i)).mp hi.le
  · intro h
    refine ⟨fun _ hr => .of_forall fun i => hr.trans_le
      (div_nonneg (gap_nonneg ..) (S.scale_pos i).le), fun ε hε => ?_⟩
    exact (h _ (half_pos hε)).mono fun i hi =>
      ((div_le_iff₀ (S.scale_pos i)).mpr hi).trans_lt (half_lt_self hε)

lemma sub_lt_top_iff :
    (elen _).sb (S.sub x) < ⊤ ↔ ∃ c, ∀ᶠ i in U.f, rk (x i) ≤ c * S.scale i := by
  constructor
  · intro h
    obtain ⟨c, hc, hc'⟩ := exists_between h
    use c.toReal
    exact ((S.tendsto_sb x).eventually (ge_mem_nhds hc)).mono fun i hi =>
      (div_le_iff₀ (S.scale_pos i)).mp ((ENNReal.ofReal_le_iff_le_toReal hc'.ne).mp hi)
  · rintro ⟨c, hc⟩
    exact lt_of_le_of_lt (le_of_tendsto (S.tendsto_sb x)
      (hc.mono fun i hi => ENNReal.ofReal_le_ofReal ((div_le_iff₀ (S.scale_pos i)).mpr hi)))
      ENNReal.ofReal_lt_top

variable [∀ i, Tau (C i)]

def shutter (X : ∀ i, C i) : Shutter (S.base X) where
  op t := S.map (fun i => tau (S.width i * t) (X i))
  push_le t a := by
    obtain ⟨x, rfl⟩ := S.sub_surjective a
    rw [← sub_push]
    exact S.sub_mono (.of_forall fun _ => push_tau_le ..)
  nonpos ht := by
    rw [map, ← (S.plan C).map_aid]
    apply ULPlan.map_congr
    exact fun i => tau_nonpos (mul_nonpos_of_nonneg_of_nonpos (S.width_pos i).le ht) _
  add {s t} hs ht := by
    rw [map, map, map, ← ULPlan.map_seq]
    apply ULPlan.map_congr
    intro i
    rw [add_comm s t, mul_add, tau_add (mul_nonneg (S.width_pos i).le ht) (mul_nonneg (S.width_pos i).le hs)]

abbrev Pic (X : ∀ i, C i) := Snapshot (S.shutter X)

def Shows (x : ∀ i, Sb (X i)) (a : S.Pic X) : Prop := S.sub x = a.val

lemma exists_shows (a : S.Pic X) : ∃ x, S.Shows x a := S.sub_surjective a.val

open Classical in
def capture : S.Pic X :=
  if h : (elen _).sb (S.sub x) < ⊤ then ⟨_, h⟩ else ⊥

lemma shows_capture (h : ∃ c, ∀ᶠ i in U.f, rk (x i) ≤ c * S.scale i) :
    S.Shows x (S.capture x) := by
  rw [capture, dite_eq_left ((S.sub_lt_top_iff x).mpr h)]
  rfl

lemma shows_bot : S.Shows (X := X) ⊥ ⊥ := S.sub_bot

variable {S x y} {a b : S.Pic X}

namespace Shows

lemma val (hx : S.Shows x a) : S.sub x = a.val := hx

lemma congr (hx : S.Shows x a) (e : ∀ᶠ i in U.f, x i = y i) : S.Shows y a :=
  (S.sub_congr e).symm.trans hx

lemma tendsto (hx : S.Shows x a) :
    Tendsto (fun i => rk (x i) / S.scale i) U.f (𝓝 (rk a)) :=
  recover (fun i => div_nonneg ((len _).sb_nonneg _) (S.scale_pos i).le)
    (hx.val ▸ S.tendsto_sb x) a.lt.ne

lemma gap (hx : S.Shows x a) (hy : S.Shows y b) :
    Tendsto (fun i => gap (x i) (y i) / S.scale i) U.f (𝓝 (gap a b)) := by
  rw [Snapshot.gap_val]
  apply recover (fun i => div_nonneg (gap_nonneg ..) (S.scale_pos i).le) _ (a.eGap_lt b).ne
  rw [← hx.val, ← hy.val]
  exact S.tendsto_eGap x y

lemma le_iff (hx : S.Shows x a) (hy : S.Shows y b) :
    a ≤ b ↔ S.sub x ≤ S.sub y := by rw [hx.val, hy.val, Snapshot.val_le]

lemma mono (hx : S.Shows x a) (hy : S.Shows y b) (e : ∀ᶠ i in U.f, x i ≤ y i) :
    a ≤ b := (hx.le_iff hy).mpr (S.sub_mono e)

lemma eq (hx : S.Shows x a) (hy : S.Shows y b) (e : ∀ᶠ i in U.f, x i = y i) :
    a = b := Snapshot.val_injective (hx.val.symm.trans ((S.sub_congr e).trans hy.val))

lemma sup (hx : S.Shows x a) (hy : S.Shows y b) : S.Shows (x ⊔ y) (a ⊔ b) := by
  rw [Shows, sub_sup, hx.val, hy.val, Snapshot.val_sup]

lemma inf (hx : S.Shows x a) (hy : S.Shows y b) : S.Shows (x ⊓ y) (a ⊓ b) := by
  rw [Shows, sub_inf, hx.val, hy.val, Snapshot.val_inf]

lemma push (hx : S.Shows x a) (f : ∀ i, Mor (X i) (Y i)) :
    S.Shows (fun i => (f i).push (x i)) (a.push (S.shutter Y) (S.map f)) := by
  rw [Shows, sub_push, hx.val, Snapshot.val_push]

lemma lower (hx : S.Shows x a) (t : ℝ) :
    S.Shows (fun i => (tau (S.width i * t) _).push (x i)) (lower t a) :=
  hx.push _

lemma film (hx : S.Shows x a) (t : ℝ) :
    S.Shows (x ⊓ fun i => (tau (S.width i * t) _).ker) (a.film t) := by
  rw [Shows, sub_inf, hx.val, Snapshot.val_film]
  congr 1
  exact (S.plan C).sub_ker (S.base X) (S.base X) _

end Shows

end OAI.NumberTheory.Langlands.LatticeModifications.Sound

