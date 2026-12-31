module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat

/-!
# Arithmetic and agreement of MX
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace MX

open Filter

variable {I : Type} {M : Machine I} {p q r s : Batch M.N}

@[ext]
theorem ext {f g : MX M p q} (h : ∀ i j, f.val i j = g.val i j) : f = g :=
  funext fun i => funext (h i)

theorem id_val (M : Machine I) (p i j) :
    (MX.id M p).val i j = Mat.id _ _ _ := rfl

@[simp] theorem seq_val (f : MX M p q) (g : MX M q r) (i j) :
    (f.seq g).val i j = (f.val i j).seq (g.val i j) := rfl

@[simp] theorem zero_val (i j) : (0 : MX M p q).val i j = 0 := rfl

@[simp] theorem add_val (f g : MX M p q) (i j) :
    (f + g).val i j = f.val i j + g.val i j := rfl

@[simp] theorem neg_val (f : MX M p q) (i j) :
    (-f).val i j = -f.val i j := rfl

@[simp] theorem sub_val (f g : MX M p q) (i j) :
    (f - g).val i j = f.val i j - g.val i j := rfl

@[simp] theorem smul_val (c : ℚ) (f : MX M p q) (i j) :
    (c • f).val i j = c • f.val i j := rfl

def value (i) (j : M.Mask i) : MX M p q →ₗ[ℚ] Mat (M.R i) (M.bench i).A (p i) (q i) where
  toFun f := f.val i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem sum_val {ι : Type*} (t : Finset ι) (f : ι → MX M p q) (i j) :
    (∑ k ∈ t, f k).val i j = ∑ k ∈ t, (f k).val i j :=
  map_sum (value i j) f t

@[simp] theorem id_seq (f : MX M p q) : (id M p).seq f = f :=
  ext fun _ _ => Mat.id_seq _

@[simp] theorem seq_id (f : MX M p q) : f.seq (id M q) = f :=
  ext fun _ _ => Mat.seq_id _

@[simp] theorem assoc (f : MX M p q) (g : MX M q r) (h : MX M r s) :
    (f.seq g).seq h = f.seq (g.seq h) :=
  ext fun _ _ => Mat.seq_assoc ..

@[simp] theorem add_seq (f h : MX M p q) (g : MX M q r) :
    (f+h).seq g = f.seq g + h.seq g :=
  ext fun _ _ => Mat.add_seq ..

@[simp] theorem seq_add (f : MX M p q) (g h : MX M q r) :
    f.seq (g+h) = f.seq g + f.seq h :=
  ext fun _ _ => Mat.seq_add ..

def post (p : Batch M.N) (g : MX M q r) : MX M p q →ₗ[ℚ] MX M p r :=
  (AddMonoidHom.mk' (fun f => f.seq g) fun _ _ =>
    add_seq ..).toRatLinearMap

def pre (r : Batch M.N) (f : MX M p q) : MX M q r →ₗ[ℚ] MX M p r :=
  (AddMonoidHom.mk' (fun g => f.seq g) fun _ _ =>
    seq_add ..).toRatLinearMap

variable {ι : Type*}

@[simp] theorem zero_seq (p : Batch M.N) (g : MX M q r) :
    (0 : MX M p q).seq g = 0 :=
  map_zero (post p g)

@[simp] theorem sub_seq (f f' : MX M p q) (g : MX M q r) :
    (f - f').seq g = f.seq g - f'.seq g :=
  map_sub (post p g) f f'

@[simp] theorem neg_seq (f : MX M p q) (g : MX M q r) :
    (-f).seq g = -f.seq g :=
  map_neg (post p g) f

@[simp] theorem smul_seq (c : ℚ) (f : MX M p q) (g : MX M q r) :
    (c • f).seq g = c • f.seq g :=
  map_smul (post p g) c f

@[simp] theorem sum_seq (t : Finset ι) (f : ι → MX M p q) (g : MX M q r) :
    (∑ k ∈ t, f k).seq g = ∑ k ∈ t, (f k).seq g :=
  map_sum (post p g) f t

@[simp] theorem seq_zero (f : MX M p q) (r : Batch M.N) :
    f.seq (0 : MX M q r) = 0 :=
  map_zero (pre r f)

@[simp] theorem seq_sub (f : MX M p q) (g g' : MX M q r) :
    f.seq (g - g') = f.seq g - f.seq g' :=
  map_sub (pre r f) g g'

@[simp] theorem seq_neg (f : MX M p q) (g : MX M q r) :
    f.seq (-g) = -f.seq g :=
  map_neg (pre r f) g

@[simp] theorem seq_smul (f : MX M p q) (c : ℚ) (g : MX M q r) :
    f.seq (c • g) = c • f.seq g :=
  map_smul (pre r f) c g

@[simp] theorem seq_sum (f : MX M p q) (t : Finset ι) (g : ι → MX M q r) :
    f.seq (∑ k ∈ t, g k) = ∑ k ∈ t, f.seq (g k) :=
  map_sum (pre r f) g t

variable {U : UFrame I}

namespace Same
variable {f f' g g' : MX M p q}

@[refl] theorem refl (f : MX M p q) : f.Same U f :=
  .of_forall fun _ _ => rfl

@[symm] theorem symm (h : f.Same U g) : g.Same U f := by
  filter_upwards [h] with i h j using (h j).symm

@[trans] theorem trans (h : f.Same U g) (h' : g.Same U g') : f.Same U g' := by
  filter_upwards [h, h'] with i a b j using (a j).trans (b j)

instance : Trans (Same (p := p) (q := q) U) (Same (M := M) U) (Same U) :=
  ⟨trans⟩

theorem seq {g g' : MX M q r} (hf : f.Same U f') (hg : g.Same U g') :
    (f.seq g).Same U (f'.seq g') := by
  filter_upwards [hf, hg] with i a b j
  rw [seq_val, seq_val, a, b]

theorem add (hf : f.Same U f') (hg : g.Same U g') :
    (f + g).Same U (f' + g') := by
  filter_upwards [hf, hg] with i a b j
  rw [add_val, add_val, a, b]

theorem diff (hf : f.Same U f') : (f - f').Same U 0 := by
  filter_upwards [hf] with i h j
  rw [sub_val, zero_val, h, sub_self]

end Same

end MX

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
