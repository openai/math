module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Clock
public import OAI.NumberTheory.Langlands.PagesBasic
public import OAI.NumberTheory.Langlands.Equip
import OAI.NumberTheory.Langlands.Equip.EquipPlus
import OAI.ArithmeticGeometry.Langlands.Word.More

/-!
# Readings for period arithmetic

On the source coordinates, a raw probe reads `Y(g)` on each sheet,
combining these via the codec (or taking the high digits if powers).
Padded via tag coordinates. In addition we use masks: read a row
reducing modulo ℓ to a given standard row.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Challenge

open ArithmeticGeometry.Langlands

variable (c : Challenge)

/-- Source axes used by raw probes. All other axes are fresh. -/
def bank : Set c.C.I := {i | match i with
  | .src o => (o.1 = false ∨ c.rank = true)
  | _ => False}

@[simp]
theorem src_mem_bank (o : c.C.Out) :
    .src o ∈ c.bank ↔ o.1 = false ∨ c.rank = true :=
  Iff.rfl

theorem bank_subset : c.bank ⊆ Set.range c.C.src := by
  rintro (_|_|_|_|_|_|_|_) hi
  · exact ⟨_, rfl⟩
  all_goals exact False.elim hi

variable (t : ℕ)

/-- The tautological Page. -/
def grid : Langlands.Page (c.Page t) c.C.I where
  Letter i := c.Chip t (c.C.side i)
  enc := Equiv.refl _

/-- Read a set of coordinates. -/
def coords (s : Set c.C.I) : Reading (c.Page t) :=
  (c.grid t).read s

theorem coords_same (s : Set c.C.I) (x y : c.Page t) :
    (c.coords t s).part.same x y ↔ ∀ i ∈ s, x i = y i :=
  ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i i.property⟩

def Fresh (r : Reading (c.Page t)) : Prop :=
  ∀ x y, (∀ i ∉ c.bank, x i = y i) → r.part.same x y

theorem fresh_coords {s : Set c.C.I} (h : s ⊆ c.bankᶜ) : c.Fresh t (c.coords t s) :=
  fun x y hxy => (c.coords_same _ _ x y).mpr (fun i hi => hxy i (h hi))

/-! ## Mask probes -/

variable (j : Fin c.C.amp) (s : Bool) (a : c.C.Ax → (c.P.sheet s).O)

/-- Read one masked coordinate. -/
def mask (x : c.Page t) : c.Chip t s :=
  ∑ k, Word.mk _ (a k) * x (.mask j (s, k))

theorem mask_add_single (x : c.Page t) (k : c.C.Ax) (d : c.Chip t s) :
    c.mask t j s a (x + Pi.single (.mask j (s,k)) d) =
    c.mask t j s a x + Word.mk _ (a k) * d := by
  simp only [mask, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single k]
  · rw [Pi.single_eq_same]
  · intro l _ hl
    rw [Pi.single_eq_of_ne (by simpa using hl), mul_zero]
  · simp

/-- The row reduces to the k-th standard vector. -/
def Prim (k : c.C.Ax) : Prop :=
  ∀ l, Word.mk 1 (a l) = if l = k then 1 else 0

variable {c s a} {k : c.C.Ax}

theorem Prim.unit (h : c.Prim s a k) : IsUnit (a k) :=
  (isUnit_map_iff (Word.mk 1) _).mp (by simp [h k])

theorem Prim.equip (h : c.Prim s a k) : Equip (c.mask t j s a) := by
  refine Equip.of_translation (fun d => ?_)
  obtain ⟨d', hd'⟩ := (h.unit.map (Word.mk (c.height t s))).dvd (a := d)
  exact ⟨Pi.single (.mask j (s,k)) d', fun x => by rw [mask_add_single, ← hd']⟩

def Prim.read (h : c.Prim s a k) : Reading (c.Page t) := (h.equip t j).read

/-! ## Raw probes -/

variable (c) (g : AbsGal c.P.F) (l : c.C.Tags)

/-- Contribution from first sheet; high digits (cutoff zero for rank). -/
def rawFirst (k : c.C.Ax) (x : c.First t) : c.First t :=
  c.P.first.codec.high (c.cut_le t l) (Word.mk _ (c.P.first.Y g k) * x)

/-- Contribution from second sheet (rank only). -/
def rawSecond (k : c.C.Ax) (x : c.Second t) : c.First t :=
  cond c.rank
    (-c.P.second.codec.move c.P.first.codec _ (Word.mk _ (c.P.second.Y g k) * x))
    0

/-- Unpadded high reading. The codec is applied axis by axis (rather than
after summing within each sheet, which changes the result only by carries). -/
def rawBase (x : c.Page t) : c.First t :=
  (∑ k, c.rawFirst t g l k (x (.src (false,k)))) +
    (∑ k, c.rawSecond t g k (x (.src (true,k))))

/-- Padded high reading. -/
def raw (tag : c.C.Tags → c.First t) (x : c.Page t) : c.First t :=
  c.rawBase t g l x + ∑ k, tag k * x (.tag k)

theorem rawBase_eq (x y : c.Page t) (h : ∀ i ∈ c.bank, x i = y i) :
    c.rawBase t g l x = c.rawBase t g l y := by
  unfold rawBase
  refine congrArg₂ (·+·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_)
  · intro k _
    rw [h _ (by simp)]
  · intro k _
    cases hr : c.rank
    · simp [rawSecond, hr]
    · rw [h _ (by simp [hr])]

theorem raw_add_single (tag : c.C.Tags → c.First t) (x : c.Page t)
    (k : c.C.Tags) (d : c.First t) :
    c.raw t g l tag (x + Pi.single (.tag k) d) = c.raw t g l tag x + tag k * d := by
  simp only [raw, Pi.add_apply, mul_add, Finset.sum_add_distrib, ← add_assoc]
  rw [rawBase_eq _ _ _ _ _ x]
  · congr 1
    rw [Finset.sum_eq_single k]
    · rw [Pi.single_eq_same]
    · intro j _ hj
      rw [Pi.single_eq_of_ne (by simpa using hj), mul_zero]
    · simp
  · intro i hi
    rcases c.bank_subset hi with ⟨_, rfl⟩
    simp

theorem raw_equip {tag : c.C.Tags → c.First t} (h : ∃ k, tag k = 1) :
    Equip (c.raw t g l tag) := by
  rcases h with ⟨k,hk⟩
  refine Equip.of_translation (fun d => ⟨Pi.single (.tag k) d, fun x => ?_⟩)
  rw [raw_add_single, hk, one_mul]

def rawRead (tag : c.C.Tags → c.First t) (h : ∃ k, tag k = 1) : Reading (c.Page t) :=
  (c.raw_equip t g l h).read

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Challenge
