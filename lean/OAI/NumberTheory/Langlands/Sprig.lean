module

public import OAI.NumberTheory.Langlands.LatticeModifications.CoatMat
public import OAI.NumberTheory.Langlands.CoatFold

/-!
# Plucking entries

An arrow landing high in an ambient packet can be plucked to give
a whole row of carriers. If the arrow is in ink the row is legal,
and plucking never increases support.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat

open scoped Ac

variable {b : Bench} {G : Type} [AddCommGroup G]
variable {R : Graded b.N G}

def pin (R : Graded b.N G) (X : b.N) :
    Mor X ((Pkt.atom 0 X).val R) :=
  (R.eta X).hom ≫ₐ (Pkt.atom 0 X).incl R ()

variable {X : b.N} {p : Pkt b.N G}

abbrev row (r : ∀ j, Car R b.A (p.term j).g X (p.term j).aux) :
    Mat R b.A (Pkt.atom 0 X) p :=
  fun _ j => (r j).regrade (sub_zero _).symm

def emit (z : Mat R b.A (Pkt.atom 0 X) p) :
    b.Arr X (p.val R) :=
  b.F.map (pin R X) ≫ₐ z.eval

theorem emit_proj (r : ∀ j, Car R b.A (p.term j).g X (p.term j).aux) (j) :
    emit (row r) ≫ₐ b.F.map (p.proj R j) = (r j).arr := by
  rw [emit, pin, AF.map_seq, Mor.seq_assoc, Mor.seq_assoc, Mat.eval_cell, Ent.eval]
  unfold row Mat.at
  rw [Car.act_regrade]
  exact Car.eta_act _

theorem supports_regrade {g h : G} {Y} {f : Car R b.A g X Y} (e : g = h)
    {r} (hf : b.s.Supports r f.arr) : b.s.Supports r (f.regrade e).arr := by
  subst h; exact hf

variable {H : Heart} {e : b.Eye H}
variable {c : Coat R} {d : c.Ink b.A} (v : d.Adder)

namespace Ink.Adder

@[instance_reducible]
def housing (p : Pkt b.N G) : BiproData (fun j => (p.term j).aux ⊗ₒ c.B.v (p.term j).g) :=
  v.sum p.idx _

theorem packet_proj (j : p.idx) :
    (v.packet e p).q.Square
      (c.plate e (p.term j).aux (p.term j).g).q
      (e.map (b.F.map ((v.housing p).proj j)))
      (e.map (b.F.map (p.proj R j))) :=
  bundle_proj (e.eval.mapBipro (v.housing p)) (p.sum R e.eval)
    (fun _ => (c.plate e _ _).q) j

def chord (a : b.Arr X (v.housing p).obj) (j) :
    Car c.B b.A (p.term j).g X (p.term j).aux :=
  .mk (a ≫ₐ b.F.map ((v.housing p).proj j))

def pluck (a : b.Arr X (v.housing p).obj) :
    Mat R b.A (Pkt.atom 0 X) p :=
  row fun j => descend (v.chord a j)

variable {a : b.Arr X (v.housing p).obj}

theorem pluck_supports {r} (ha : b.s.Supports r a) (i j) :
    b.s.Supports r ((v.pluck a).at i j).arr :=
  supports_regrade _
    ((ha.seq (b.s.supports_passive ..)).seq (b.s.supports_passive ..))

theorem pluck_eq {x y} (h : (v.packet e p).q.has (e.map a x) y) :
    e.map (emit (v.pluck a)) x = y := by
  apply bundle_ext (p.sum R e.eval)
  intro j

  change (e.map (b.F.map (p.proj R j))) (e.map (emit (v.pluck a)) x) =
      e.map (b.F.map (p.proj R j)) y
  rw [← Mor.seq_apply, ← e.map_seq, pluck, emit_proj]
  apply negative_descend_eq
  rw [chord, Car.arr_mk, e.map_seq, Mor.seq_apply]
  exact v.packet_proj j h

theorem pluck_has (ha : (e.map a).range ≤ (v.packet e p).q.hi) (x) :
    (v.packet e p).q.has (e.map a x) (e.map (emit (v.pluck a)) x) := by
  obtain ⟨y,h⟩ := (Sq.mem_hi _).mp (ha ⟨x, rfl⟩)
  rwa [v.pluck_eq h]

theorem pluck_legal (s : d.Deep e) (oa : d.ok a)
    (ha : (e.map a).range ≤ (v.packet e p).q.hi) (i j) :
    d.Legal ((v.pluck a).at i j) := by
  unfold pluck row Mat.at
  apply Legal.regrade
  apply s.descend (u := v.chord a j) (d.seq oa (v.proj ..))
  rintro _ ⟨x,rfl⟩
  rw [chord, Car.arr_mk, e.map_seq, Mor.seq_apply]
  exact (Sq.mem_hi _).mpr ⟨_, v.packet_proj j (v.pluck_has ha x)⟩

end Ink.Adder


def pinIso (R : Graded b.N G) (X : b.N) :
    IsoA X ((Pkt.atom 0 X).val R) where
  hom := pin R X
  inv := (Pkt.atom 0 X).proj R () ≫ₐ (R.eta X).inv
  hom_inv := by
    rw [pin, Mor.seq_assoc, ← Mor.seq_assoc ((Pkt.atom 0 X).incl R ()),
      Pkt.diag, Mor.aid_seq, (R.eta X).hom_inv]
  inv_hom := by
    rw [pin, Mor.seq_assoc, ← Mor.seq_assoc (R.eta X).inv, IsoA.inv_hom, Mor.aid_seq]
    rw [← Pkt.total]
    exact Eq.symm (sum_only () rfl fun | (),h => (h rfl).elim)

theorem map_emit_range (e : b.Eye H) (z : Mat R b.A (Pkt.atom 0 X) p) :
    (e.map (emit z)).range = (e.map z.eval).range := by
  have h : (e.eval.map (pin R X)).Epic := (e.eval.iso (pinIso R X)).hom_epic
  rw [emit, e.map_seq, Mor.range_seq, e.map_passive, h.range, Mor.push_top]

@[simp] theorem emit_seq {q} (z : Mat R b.A (Pkt.atom 0 X) p) (f : Mat R b.A p q) :
    emit (z.seq f) = emit z ≫ₐ f.eval := by
  rw [emit, emit, Mat.eval_seq, Mor.seq_assoc]

theorem emit_add (z w : Mat R b.A (Pkt.atom 0 X) p) :
    emit (z + w) = emit z + emit w := by
  rw [emit, Mat.eval_add, Mor.seq_add]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Coat

end
end

/-!
# Matrix cuts and literal solutions

Raw (single-year) calculation for joint kernel invoicing. Any ambient
column through the raw solver cut of the system gives a *literal*
solution after plucking into packet coefficients. More precisely
the plucked row

* lands in each designated high part,
* followed by the equation matrix lands in each designated low part,

all at the eye. This calculation does not require the equation matrix
to preserve either part.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat

open CategoryTheory.Langlands

open scoped Ac

section

variable {b : Bench} {G : Type} [AddCommGroup G]
variable {R : Graded b.N G}
variable {H : Heart} {e : b.Eye H}
variable {c : Coat R} {d : c.Ink b.A}

/-- A packet and raw value window. -/
structure Leaf (R : Graded b.N G) (e : b.Eye H) where
  packet : Pkt b.N G
  obj : H.C
  clip : Sq (e.eval (packet.val R)) obj

namespace Leaf

variable (x : Leaf R e) (v : d.Adder)

@[instance_reducible]
def base : Mount e :=
  v.packet e x.packet

end Leaf

/-- A finite sprig of packets with windows. -/
def Sprig (J : Fidx) (R : Graded b.N G) (e : b.Eye H) :=
  J → Leaf R e


namespace Sprig

variable {J K : Fidx} (v : d.Adder)
variable (x : Sprig J R e) (y : Sprig K R e)

@[instance_reducible]
def hull := biproData (fun j => e.eval ((x j).packet.val R))

@[instance_reducible]
def base : Mount e :=
  v.gather J (fun j => (x j).base v) x.hull

def clip : Sq x.hull.obj (bipro fun j => (x j).obj) :=
  bundle x.hull (biproData _) (fun j => (x j).clip)

abbrev Eqs :=
  ∀ k j, Mat R b.A (x j).packet (y k).packet

def mat (f : x.Eqs y) :=
  x.hull.blockMap y.hull (fun k j => e.map (f k j).eval)

def kernel (f : x.Eqs y) :=
  (x.base v).q.pull (x.clip.hi ⊓ (x.mat y f).pull y.clip.lo)

abbrev Row (z : Pkt b.N G) := ∀ j, Mat R b.A z (x j).packet

def Clears {z} (f : x.Eqs y) (u : x.Row z) :=
  (∀ j, (e.map (u j).eval).range ≤ (x j).clip.hi) ∧
  (∀ k, (e.map (∑ j, (u j).seq (f k j)).eval).range ≤ (y k).clip.lo)

def proj (j : J) :
    b.Arr (x.base v).wire ((x j).base v).wire :=
  b.F.map ((v.sum J (fun j => ((x j).base v).wire)).proj j)

theorem proj_ok (j) : d.ok (x.proj v j) := v.proj J _ j

theorem proj_fits (j) :
    (x.base v).Fits ((x j).base v) (x.proj v j) (x.hull.proj j) :=

  bundle_proj (e.eval.mapBipro (v.sum J (fun j => ((x j).base v).wire)))
    x.hull (fun j => ((x j).base v).q) j

variable {X : b.N}

def pluck (a : b.Arr X (x.base v).wire) : x.Row (Pkt.atom 0 X) :=
  fun j => v.pluck (a ≫ₐ x.proj v j)

variable {x y v} {a : b.Arr X (x.base v).wire} {f : x.Eqs y}

theorem pluck_supports {r} (ha : b.s.Supports r a) (j i k) :
    b.s.Supports r ((x.pluck v a j).at i k).arr :=
  v.pluck_supports (ha.seq (b.s.supports_passive ..)) _ _

theorem proj_has {w z} (j) (h : (x.base v).q.has (e.map a w) z) :
    ((x j).base v).q.has (e.map (a ≫ₐ x.proj v j) w) (x.hull.proj j z) := by
  rw [e.map_seq, Mor.seq_apply]
  exact x.proj_fits v j h

theorem pluck_legal (s : d.Deep e) (oa : d.ok a)
    (ha : (e.map a).range ≤ x.kernel v y f) (j i k) :
    d.Legal ((x.pluck v a j).at i k) := by
  apply v.pluck_legal s (d.seq oa (x.proj_ok v j))
  rintro _ ⟨w,rfl⟩
  obtain ⟨_,_,h⟩ := (Sq.mem_pull _).mp (ha ⟨w,rfl⟩)
  exact (Sq.mem_hi _).mpr ⟨_,proj_has j h⟩


theorem pluck_eq {w z} (h : (x.base v).q.has (e.map a w) z) (j) :
    e.map (emit (x.pluck v a j)) w = x.hull.proj j z :=
  v.pluck_eq (proj_has j h)

theorem pluck_mat {w z} (h : (x.base v).q.has (e.map a w) z) (f : x.Eqs y) (k) :
    e.map (emit (∑ j, (x.pluck v a j).seq (f k j))) w =
      y.hull.proj k (x.mat y f z) := by
  rw [apply_sum_additive _ emit_add, apply_sum_additive _ e.map_add, Mor.sum_apply,
    ← Mor.seq_apply, mat, BiproData.blockMap_proj, Mor.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [emit_seq, e.map_seq, Mor.seq_apply, pluck_eq h, Mor.seq_apply]

theorem proj_clip (x : Sprig J R e) (j) :
    x.clip.Square (x j).clip (x.hull.proj j) (bipro.proj _ j) :=
  bundle_proj x.hull (biproData _) (fun j => (x j).clip) j

theorem pluck_clears (ha : (e.map a).range ≤ x.kernel v y f) :
    x.Clears y f (x.pluck v a) := by
  constructor
  · intro j
    rw [← map_emit_range]
    rintro _ ⟨w,rfl⟩
    obtain ⟨_,⟨hi,-⟩,h⟩ := (Sq.mem_pull _).mp (ha ⟨w,rfl⟩)
    obtain ⟨_,h'⟩ := (Sq.mem_hi _).mp hi
    rw [pluck_eq h]
    exact (Sq.mem_hi _).mpr ⟨_,x.proj_clip j h'⟩

  · intro k
    rw [← map_emit_range]
    rintro _ ⟨w,rfl⟩
    obtain ⟨_,⟨-,lo⟩,h⟩ := (Sq.mem_pull _).mp (ha ⟨w,rfl⟩)
    rw [Mor.mem_pull, Sq.mem_lo] at lo
    rw [pluck_mat h, Sq.mem_lo]
    simpa using y.proj_clip k lo

end Sprig

end

section

open Filter

variable {I : Type} {U : UFrame I}
variable {b : I → Bench} {H D : I → Heart}
variable {e : ∀ i, (b i).Eye (H i)}
variable {G : Type} [AddCommGroup G] {R : ∀ i, Graded (b i).N G}
variable {m : Air U H} {n : Air U D} {p : Paper R}

/-- A family of leaves. -/
def Vine (e : ∀ i, (b i).Eye (H i)) (R : ∀ i, Graded (b i).N G) :=
  ∀ i, Leaf (R i) (e i)

@[instance_reducible]
def Vine.sleeve (x : Vine e R) (s : p.Storage) (m : Air U H) : Sleeve e m where
  base i := (x i).base (s i)
  tip i := (x i).obj
  clip i := (x i).clip

structure Tree (e : ∀ i, (b i).Eye (H i)) (R : ∀ i, Graded (b i).N G) where
  idx : Fidx
  leaf : idx → Vine e R

namespace Tree

variable (s : p.Storage) (m : Air U H)
variable (x y : Tree e R)

@[instance_reducible]
def hem : Hem e m :=
  ⟨x.idx, fun j => (x.leaf j).sleeve s m⟩

@[instance_reducible]
def sprig (i) : Sprig x.idx (R i) (e i) :=
  fun j => x.leaf j i

abbrev Eqs := ∀ i, (x.sprig i).Eqs (y.sprig i)

variable (f : x.Eqs y)

def cells : (x.hem s m).Cells (y.hem s m) :=
  fun k j i => (e i).map (f i k j).eval


def kernel (i) :=
  (x.sprig i).kernel (s i) (y.sprig i) (f i)

theorem kernel_eq (i) :
    ((x.hem s m).total s).kernel ((y.hem s m).total s)
      ((x.hem s m).block s (y.hem s m) (x.cells s m y f)) i =
      x.kernel s y f i := rfl

abbrev Col :=
  ∀ i, (b i).Arr ((x.sprig i).base (s i)).wire ((x.sprig i).base (s i)).wire

structure Seeds (t : p.Stock e) (a : x.Col s) : Prop where
  ok (i) : (p.ink i).ok (a i)
  paid (i) : (t i).paid (a i)
  covers (i) : ((e i).map (a i)).range = x.kernel s y f i

theorem seeds {t : p.Stock e} (h : ∀ i, (t i).Full) : ∃ a, x.Seeds s y f t a := by
  choose a hp hr using fun i => (h i).generate (x.kernel s y f i)
  exact ⟨_,fun i => (h i).ok (hp i),hp,hr⟩

variable {s x y f} {t : p.Stock e} {a : x.Col s}

theorem Seeds.generated (ha : x.Seeds s y f t a) :
    (x.hem s m).Generated s (y.hem s m) t (x.cells s m y f)
      ((x.hem s m).total s).strip a :=
  ⟨ha.ok,ha.paid,.of_forall ha.covers⟩


end Tree

namespace Vine

variable (s : p.Storage) (m : Air U H) (x y : Vine e R)
variable [Serre.Available.{0}]

abbrev Line :=
  ∀ i, Mat (R i) (b i).A (x i).packet (y i).packet

def Legal (p : Paper R) (U : UFrame I) (f : x.Line y) :=
  ∀ᶠ i in U.f, ∀ j k, (p.ink i).Legal ((f i).at j k)

def cell (f : x.Line y) : (x.sleeve s m).Cells (y.sleeve s m) :=
  fun i => (e i).map (f i).eval

theorem reads (f : x.Line y) (hf : x.Legal y p U f) {g}
    (h : (x.sleeve s m).Sends (y.sleeve s m) (x.cell s m y f) g) :
    (x.sleeve s m).Reads (y.sleeve s m) p (x.cell s m y f) g :=
  ⟨h, Strip.visible p (x.sleeve s m).base (y.sleeve s m).base (x.cell s m y f)
    (hf.mono fun i hi => (s i).visible_eval (e i) hi)⟩

end Vine

end

end OAI.NumberTheory.Langlands.LatticeModifications.Coat

end
end

/-!
# Adding a distinguished cell for reversal challenges

Use the **positive** enlarged matrix (move signs onto the solution).
Standard little calculation: if after removing the cell we are
exact and the removed cell was covered by the remaining ones, the
same holds after adding the cell, and the kernel projects fully to
the cell's value.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.bipro

open scoped Ac

variable {C : Ac} {J K : Type*} [Finite J] [Finite K]
variable {X : Option J → C} {Y : K → C}
variable (f : ∀ k j, Mor (X j) (Y k))

def tailMx : Mor (bipro fun j => X (some j)) (bipro Y) :=
  matrix fun k j => f k (some j)

def headMx : Mor (X none) (bipro Y) :=
  lift fun k => f k none

def tailInto (X : Option J → C) :
    Mor (bipro fun j => X (some j)) (bipro X) :=
  desc fun j => incl X (some j)

theorem into_proj (X : Option J → C) : tailInto X ≫ₐ proj X none = 0 := by
  apply ext_out
  intro j
  rw [tailInto, incl_desc_seq, incl_proj_ne X (by simp), Mor.seq_zero]

theorem into_matrix : tailInto X ≫ₐ matrix f = tailMx f := by
  apply bipro.ext
  intro k j
  rw [tailMx, entry_matrix, entry, tailInto, Mor.seq_assoc, incl_desc_seq]
  exact entry_matrix ..

theorem incl_matrix_none :
    incl X none ≫ₐ matrix f = headMx f := by
  apply ext_in
  intro k
  rw [headMx, lift_proj, Mor.seq_assoc]
  exact entry_matrix ..


theorem incl_matrix_some (j) :
    incl X (some j) ≫ₐ matrix f =
      incl (fun j => X (some j)) j ≫ₐ tailMx f := by
  rw [← into_matrix, tailInto, incl_desc_seq]

variable [Abel C]

/-- Reader solution inequality. -/
def HeadCovered :=
  (headMx f).range ≤ (tailMx f).range

variable {f}

theorem HeadCovered.projects (h : HeadCovered f) :
    (proj X none).push (matrix f).ker = ⊤ := by
  apply top_unique
  intro a _
  obtain ⟨b,hb⟩ : ∃ b, tailMx f b = headMx f a := h ⟨a,rfl⟩
  refine ⟨incl X none a - tailInto X b, ?_, ?_⟩
  · change matrix f _ = 0
    rw [Mor.map_sub, ← Mor.seq_apply, incl_matrix_none, ← Mor.seq_apply, into_matrix,
      hb, sub_self]
  · rw [Mor.map_sub, ← Mor.seq_apply, incl_proj, ← Mor.seq_apply, into_proj,
      Mor.aid_apply, Mor.zero_apply, sub_zero]

theorem HeadCovered.exact {Z : C} {g : Mor (bipro Y) Z}
    (h : HeadCovered f) (hex : ExactA (tailMx f) g) :
    ExactA (matrix f) g := by
  rw [ExactA.iff_range]
  apply le_antisymm
  · rw [Mor.range_le_ker_iff]
    apply ext_out
    rintro (_|j) <;> rw [← Mor.seq_assoc, Mor.seq_zero]
    · rw [incl_matrix_none, ← Mor.range_le_ker_iff, ← ExactA.iff_range.mp hex]
      exact h
    · rw [incl_matrix_some, Mor.seq_assoc]
      have : tailMx f ≫ₐ g = 0 := by rw [← Mor.range_le_ker_iff, ExactA.iff_range.mp hex]
      rw [this, Mor.seq_zero]

  · rw [← ExactA.iff_range.mp hex, ← into_matrix]
    rintro _ ⟨x,rfl⟩
    exact ⟨tailInto X x,by rw [Mor.seq_apply]⟩

end OAI.NumberTheory.Langlands.bipro
