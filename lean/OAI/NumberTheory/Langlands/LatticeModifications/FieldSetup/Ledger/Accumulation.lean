module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.Intervals
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.Reckoning
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil

/-!
# Accumulating actual tags

Group identity using endpoint recuts and scalar tails.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger

open ArithmeticShtukas.Pulse Tori

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {J : Type}
variable {G : Type} [CommGroup G]

def get (a : S.Main) : DVec S.n S.Emb G →* G where
  toFun x := x (S.idxEmb a.2.2) a.2.1 ^ a.1.sign
  map_one' := by simp
  map_mul' _ _ := by simp [mul_zpow]

lemma get_powv (a : S.Main) (z : G) (c : Cochar S.n S.Emb) :
    get a (powv z c) = z ^ S.weight c a := by
  change (z ^ c _ _) ^ a.1.sign = _
  rw [weight, ←zpow_mul, mul_comm]

variable (L : S.Ledger J) (T : l.Stop J) (φ : MulAut G) (z : G)

def endRecut : DVec S.n S.Emb G :=
  recut (vfrob l.perm φ) (factors L.η (fun _ => z)) 1 T.k

/-- Diagonal vertices for factors `z'` and endpoint `x`. -/
def path (z' : S.Leg → G) (x : DVec S.n S.Emb G)
    (v : (T.a.profile T.s).Vertex) : DVec S.n S.Emb G :=
  vertex (factors (L.c T) z') x (passed (T.a.arr T.s) v)

def nonscalar (z' : S.Leg → G) (x : DVec S.n S.Emb G) (d' : S.Dial) (u : ℝ) : S.Main → G :=
  let loc := Cursor.main (T.a.arr T.s) p d' u
  let f := vfrob (l.perm ^ loc.1) (φ ^ loc.1)
  S.wd (f (L.path T z' x loc.2.1)) (f (L.path T z' x loc.2.2))

lemma eval_nonscalar (z' : S.Leg → G) (x : DVec S.n S.Emb G) (d' : S.Dial) (u : ℝ)
    (a : S.Main) :
    let loc := Cursor.main (T.a.arr T.s) p d' u
    L.nonscalar T φ z' x d' u a = get a ((vfrob l.perm φ ^ loc.1)
      (L.path T z' x (a.1.side loc.2.1 loc.2.2))) := by
  simp only [nonscalar, zpow_vfrob]
  rcases a with ⟨w,i⟩
  cases w <;> rfl

lemma index_eq (d' : S.Dial) (h : Cursor.Ready (T.a.arr T.s) p d') (u : ℝ) (w : Part) :
    let loc := Cursor.main (T.a.arr T.s) p d' u
    let v := w.side loc.2.1 loc.2.2
    T.k + pending (passed (T.a.arr T.s) v) + (fun _ => loc.1) =
      fun i => index T d' u i w := by
  intro loc v
  have hdual : d'.read T.a.step .dual = d'.dual T.a.step := by
    funext i
    simp [Dial.read, Dial.dual, Part.late]
    cases (T.a.step i).down <;> rfl
  have read : Cursor.At (T.a.arr T.s) p (d'.read T.a.step w) u loc.1 v := by
    cases w
    · exact (h.read u).std
    · rw [hdual]; exact (h.read u).dual
    · exact (h.read u).std
    · exact (h.read u).std
  funext i
  have := read ((T.a.arr T.s).legEquiv.symm i)
  rw [Equiv.apply_symm_apply] at this
  simp only [Pi.add_apply, pending, mem_passed, index, this]
  split <;> omega

theorem nonscalar_recut (d' : S.Dial) (h : Cursor.Ready (T.a.arr T.s) p d')
    (zero : ∑ i, L.η i = 0) (u : ℝ) (a : S.Main) :
    L.nonscalar T φ (Tori.turn φ (fun _ => z) T.k) (L.endRecut T φ z) d' u a =
      (∏ i, oprod (fun n => (φ ^ n) z ^ L.wt l a i n) (index T d' u i a.1))⁻¹ := by
  have hc := closed_actual l.perm φ L.η z zero
  rw [eval_nonscalar, path, c, ←turn_factors, endRecut, hc.vertex_iter,
    index_eq T d' h u a.1, recut, one_div, map_inv, map_prod]
  simp only [map_oprod, zpow_vfrob, factors, vfrob_powv, get_powv, wt,
    Scope.perm, ←map_zpow, weight_shift]


open Coil


/-- Two laws of the scalar tails needed for actual tags. -/
structure Coherent (p : Nat.Primes) : Prop where
  add_one (n) : load (beta p).z (n+1) = load (beta p).z n * ft p n (beta p).z
  turn (k n) :
    (pTag p).z ^ k * load (ft p k (beta p).z) n = load (beta p).z (k+n)

def β (p : Nat.Primes) (n : ℤ) := ft p n (beta p).z

lemma Coherent.oprod_eq (hc : Coherent p) (n) :
    oprod (β p) n = load (beta p).z n / load (beta p).z 0 := by
  induction n using int_ind with
  | zero => simp
  | succ n =>
    rw [oprod_add_one, hc.add_one]
    simp only [β]
    rw [mul_div_right_comm, mul_left_inj]

lemma Coherent.one_coil (hc : Coherent p) (k r u) :
    (pTag p).z ^ k * single (β p k) r u =
      oprod (β p) (k + after p r u) / oprod (β p) (shutterNum p u) := by
  rw [single, ←mul_div_assoc, β, hc.turn, hc.oprod_eq, hc.oprod_eq, shutterNum,
    div_div_div_cancel_right]

variable (d' : S.Dial)

lemma Coherent.leg (hc : Coherent p) (i : S.Leg) (u) :
    scalarEval T d' u i (oprod (β p)) =
      (pTag p).z ^ ((d'.total i : ℤ) * T.k i) * Coil.leg d' i (β p (T.k i)) u := by
  rw [mul_comm (d'.total i : ℤ), zpow_mul, zpow_natCast, Dial.total, pow_add, sq]
  simp only [scalarEval, ←hc.one_coil, Coil.leg, Coil.extra, mul_pow]
  rw [mul_mul_mul_comm _ (single _ _ _) _ (single _ _ _), mul_mul_mul_comm]

lemma Coherent.main (hc : Coherent p) (u z) (hz : ∀ i, z (.inl i) = β p (T.k i)) :
    (∏ i, scalarEval T d' u i (oprod (β p))) =
      (pTag p).z ^ turns T d' * Coil.main d' z u := by
  simp only [hc.leg, Finset.prod_mul_distrib, Coil.main, hz, turns, pow_sum]

variable {L T d'}

theorem exact_fold {B d} (h : L.OK B) (hat : L.At T d d') (hc : Coherent p) (j)
    (hf : (L.bands d j).Forward (clocks T.x))
    (φ : MulAut (FrameC p)ˣ) (hφ : ∀ n, (φ ^ n) (beta p).z = β p n)
    (z) (hz : ∀ i, z (.inl i) = β p (T.k i)) (u a) :
    ((L.book d j).sheet T.x).fold (Digit.logP p) (S.colorPerm l.theta) (β p) u a =
      (pTag p).z ^ turns T d * Coil.main d' z (u+j) *
        L.nonscalar T φ (fun i => z (.inl i)) (L.endRecut T φ (beta p).z) d' (u+j) a := by
  have ht : turns T d = turns T d' := by simp [turns, Dial.total, hat.power]
  have hz' : (fun i => z (.inl i)) = Tori.turn φ (fun _ => (beta p).z) T.k :=
    funext fun i => (hz i).trans (hφ _).symm
  rw [fold h hat j hf, hc.main T d' _ z hz, ht, hz',
    nonscalar_recut _ _ _ _ _ hat.ready h.zero]
  simp only [hφ, div_eq_mul_inv]

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger
