module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Dial
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Codec

/-!
# Tile registers

A badge comprises q columns in the finite residue ring; x and y readings
use a line-direction. Coarsening is reduction; the chosen section
also controls reading of upper digits.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp

open GaloisReciprocity Tiles Block Real

variable [PeriodRings] {p : ℕ} [Fact p.Prime]

structure Badge (X : Input p) where
  b : ℕ
  pos : 0 < b
  tile : Block.Section p b (3*b)

namespace Badge

variable {X : Input p} (r : Badge X)

abbrev f := 3*r.b

abbrev m := r.b + r.f

abbrev word := X.Dial r.m

def weight : ℝ := r.b * log p

lemma weight_pos : 0 < r.weight :=
  mul_pos (Nat.cast_pos.mpr r.pos)
    (log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt))

def halves : X.Dial r.b × X.Dial r.f ≃ r.word where
  toFun z := (r.tile.merge (z.1.1,z.2.1), fun i => r.tile.merge (z.1.2 i,z.2.2 i))
  invFun z :=
    (((r.tile.merge.symm z.1).1, fun i => (r.tile.merge.symm (z.2 i)).1),
     ((r.tile.merge.symm z.1).2, fun i => (r.tile.merge.symm (z.2 i)).2))
  left_inv z := by simp
  right_inv z := by simp

def door : (X.Dial r.b × X.Dial r.f) × blank ≃ r.word :=
  (Equiv.prodPUnit _).trans r.halves

def drum : Drum r.word where
  coarse := X.Dial r.b
  fine := X.Dial r.f
  bonus := blank
  mount := relabel r.door.symm
  amp := (√r.weight)⁻¹

abbrev left := (bit p r.f).prod (X.tail r.m)

def upper : Port (bit p r.f) (bit p r.m) :=
  (Port.right (bit p r.b) _).trans (relabel r.tile.merge.symm)

/-- Everything except coarse head. -/
def rest : Port r.left r.word :=
  r.upper.prod (.refl _)

/-- Low tile reads upper-head digits and van. -/
def x (u : X.V r.m) : Port r.left r.word :=
  r.rest.trans (relabel (X.slide u))

/-- High tile reads upper-cab digits. -/
def y (v : X.V r.m) : Port (bit p r.f) r.word :=
  r.upper.trans (X.cab v)

/-- High tile and tail. -/
def duo (v : X.V r.m) : Port r.left r.word :=
  r.rest.trans (relabel (X.tip v))

lemma read_x (u : X.V r.m) (z : r.word) :
    (r.x u).get z = (r.tile.hi z.1, z.2 - z.1 • u) := rfl

lemma read_y (v : X.V r.m) (z : r.word) :
    (r.y v).get z = r.tile.hi (z.1 + v ⬝ᵥ z.2) := rfl

lemma read_duo (v : X.V r.m) (z : r.word) :
    (r.duo v).get z = ((r.y v).get z,z.2) := rfl

def split : Port r.word r.drum.core :=
  relabel r.halves

lemma return_read (z : r.word) :
    r.split.get (r.drum.mount.get z).1 = z :=
  r.halves.apply_symm_apply z

lemma card_left : Nat.card r.left = p ^ (r.f + r.m * X.key.n) := by
  change Nat.card (bit p _ × X.tail _) = _
  rw [Nat.card_prod,card_bit,X.card_tail, ← pow_mul p r.m, ← pow_add]

lemma card_core : Nat.card r.drum.core = p ^ (r.m * X.q) := by
  rw [show Nat.card r.drum.core = Nat.card r.word from Nat.card_congr r.halves,
    pow_mul]
  exact X.card_dial _

lemma coarse : Nat.card r.drum.coarse = p ^ (r.b * X.q) := by
  rw [pow_mul]
  exact X.card_dial _

lemma low_size : r.drum.Size X.q .low r.left := by
  rw [Drum.Size,r.card_left,r.coarse,r.card_core,copies, ← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  unfold m Input.q
  ring

lemma high_size : r.drum.Size X.q .high (bit p r.f) := by
  rw [Drum.Size,card_bit,r.coarse,r.card_core,copies,pow_one, ← pow_mul, ← pow_add]
  congr 1
  unfold m
  ring

def trim (u : X.V r.m) : X.V r.b :=
  fun i => lo r.b r.f (u i)

lemma left_read (u : X.V r.m) (z : X.Dial r.b × X.Dial r.f) :
    r.trim ((r.x u).get (r.halves z)).2 = (X.van (r.trim u)).get z.1 := by
  rw [read_x, Input.van_get]
  funext i
  change lo _ _ (r.tile.merge _ - r.tile.merge _ * u i) = _
  rw [map_sub,map_mul,r.tile.lo_merge,r.tile.lo_merge]
  rfl

lemma left_full (u : X.V r.m) (z z' : X.Dial r.b × X.Dial r.f) (base : z.1 = z'.1)
    (e : (r.x u).get (r.halves z) = (r.x u).get (r.halves z')) : z = z' := by
  rw [read_x, read_x] at e
  obtain ⟨h,t⟩ := Prod.mk.inj e
  change r.tile.hi (r.tile.merge _) = r.tile.hi (r.tile.merge _) at h
  rw [r.tile.hi_merge, r.tile.hi_merge] at h
  have f := congrArg Prod.fst base
  have head : (r.halves z).1 = (r.halves z').1 :=
    congrArg r.tile.merge (Prod.ext f h)
  rw [head] at t
  exact r.halves.injective (Prod.ext head (sub_left_injective t))

theorem low_codec (u : X.V r.m) :
    Packed ((r.x u).trans r.split) (.left r.drum.coarse r.drum.fine) (X.van (r.trim u)) where
  reads {z z'} e := by
    exact (r.left_read u z).symm.trans
      ((congrArg (fun t => r.trim t.2) e).trans (r.left_read u z'))
  full e b := r.left_full _ _ _ b e
  size := by

    rw [r.card_left,r.coarse,X.card_tail,r.card_core, ← pow_mul p, ← pow_add, ← pow_add]
    congr 1
    unfold m Input.q
    ring

def raiseDir (v : X.V r.m) : X.V r.f :=
  fun i => tailMod r.b r.f (v i)

set_option backward.isDefEq.respectTransparency.types false in
lemma right_read (v : X.V r.m) (a : X.Dial r.b) :
    ∃ z, ∀ u : X.Dial r.f, (r.y v).get (r.halves (a,u)) =
      z + ((X.cab (r.raiseDir v)).get u : D p r.f) := by
  let head := r.tile.rep a.1 + ∑ i, v i * r.tile.rep (a.2 i)
  refine ⟨r.tile.hi head, fun u => ?_⟩
  rw [read_y, Input.cab_get, ← r.tile.hi_add_up]
  apply congrArg
  change r.tile.merge (a.1,u.1) + ∑ i, v i * r.tile.merge (a.2 i,u.2 i) =
    head + up _ (u.1 + ∑ i, (tailMod _ _ (v i)) * u.2 i)
  simp only [head, r.tile.merge_apply, mul_add, mul_up,
    Finset.sum_add_distrib, map_add, map_sum]
  abel

theorem high_codec (v : X.V r.m) :
    ViaFine ((r.y v).trans r.split) (X.cab (r.raiseDir v)) where
  fiber a u w := by
    change (r.y v).get (r.halves (a,u)) = (r.y v).get (r.halves (a,w)) ↔ _
    obtain ⟨_,e⟩ := r.right_read v a
    erw [e,e,add_right_inj]
  size := rfl

end Badge
end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
