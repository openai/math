module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.FilteredTests
public import OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Evaluation

/-!
# Lattice constraints on rank tests

Changing to sheared coordinates separates the ideal constraints and makes the effect of deletion explicit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FilteredTestSystem

/-! ### Sheared frames -/

/-- Which parent-child links to set. -/
inductive Glaze | plain | both | single

def Glaze.link : Glaze → Shade → Bool
  | .plain => fun _ => false
  | .both => Shade.extra
  | .single => (· == .N)

lemma Glaze.no_second (g : Glaze) (s : Shade) :
    g.link s.parent = false := by cases g <;> cases s <;> rfl

variable (r : FilteredTestSystem) {A : Type*} [CommRing A]

/-- In these coordinates, a zero on a linked child wire means:
the original value must be the negative of the parent's. -/
def glazed (g : Glaze) : (r.Wire → A) →ₗ[A] (r.Wire → A) where
  toFun x i := if g.link (r.shade i) then x i + x (r.parent i) else x i
  map_add' x y := by
    ext i
    simp only [Pi.add_apply]
    split
    · exact add_add_add_comm ..
    · rfl
  map_smul' a x := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply]
    split
    · rw [smul_add]
    · rfl

lemma glazed_apply (g : Glaze) (x : r.Wire → A) (i) :
    r.glazed g x i = if g.link (r.shade i) then x i + x (r.parent i) else x i := rfl

lemma glazed_surjective (g : Glaze) :
    Function.Surjective (r.glazed (A := A) g) := by
  intro y
  refine ⟨(fun i => if g.link (r.shade i) then y i - y (r.parent i) else y i), ?_⟩
  funext i
  simp only [glazed_apply, shade_parent, Glaze.no_second, Bool.false_eq_true, ↓reduceIte]
  split
  · exact sub_add_cancel ..
  · rfl

/-- Specifications on each shade of wires. -/
abbrev Panes (A : Type*) [CommRing A] := Shade → Ideal A

/-- Read specifications in a sheared frame. -/
def cubby (g : Glaze) (P : Panes A) : Submodule A (r.Wire → A) :=
  (Submodule.pi Set.univ (P ∘ r.shade)).comap (r.glazed g)

lemma mem_cubby {g : Glaze} {P : Panes A} {x} :
    x ∈ r.cubby g P ↔ ∀ i, r.glazed g x i ∈ P (r.shade i) := by
  simp [cubby, Submodule.mem_pi]

lemma cubby_mono (g : Glaze) : Monotone (r.cubby (A := A) g) := by
  intro P Q h x hx
  exact r.mem_cubby.mpr fun i => h _ (r.mem_cubby.mp hx i)

lemma cubby_inf (g : Glaze) (P Q : Panes A) :
    r.cubby g P ⊓ r.cubby g Q = r.cubby g (P ⊓ Q) := by
  ext x
  simp [mem_cubby, forall_and]

lemma cubby_sup (g : Glaze) (P Q : Panes A) :
    r.cubby g P ⊔ r.cubby g Q = r.cubby g (P ⊔ Q) := by
  refine le_antisymm ((r.cubby_mono g).le_map_sup ..) ?_
  intro x hx
  choose p hp q hq he using
    fun i => Submodule.mem_sup.mp (r.mem_cubby.mp hx i)
  obtain ⟨y, hy⟩ := r.glazed_surjective g p
  refine Submodule.mem_sup.mpr ⟨y, r.mem_cubby.mpr fun i => hy.symm ▸ hp i,
    x - y, r.mem_cubby.mpr fun i => ?_, add_sub_cancel ..⟩
  rw [map_sub, Pi.sub_apply, hy, ← he i, add_sub_cancel_left]
  exact hq i

/-- Changing frames without changing the module. -/
lemma cubby_frame (g g' : Glaze) (P : Panes A)
    (h : ∀ s : Shade, g.link s ≠ g'.link s → P s.parent ≤ P s) :
    r.cubby g P = r.cubby g' P := by
  suffices ∀ g g' : Glaze, (∀ s : Shade, g.link s ≠ g'.link s → P s.parent ≤ P s) →
      r.cubby g P ≤ r.cubby g' P from
    le_antisymm (this _ _ h) (this _ _ fun s hs => h s (Ne.symm hs))
  intro g g' ht x hx
  refine r.mem_cubby.mpr fun i => ?_
  have a := r.mem_cubby.mp hx i
  rw [glazed_apply] at a ⊢
  by_cases he : g.link (r.shade i) = g'.link (r.shade i)
  · rwa [← he]
  have b := r.mem_cubby.mp hx (r.parent i)
  simp only [glazed_apply, shade_parent, Glaze.no_second, Bool.false_eq_true, ↓reduceIte] at b
  have b' := ht _ he b
  have c : x i ∈ P (r.shade i) := by
    split at a
    · simpa only [add_sub_cancel_right] using sub_mem a b'
    · exact a
  split
  · exact add_mem c b'
  · exact c

lemma merge_cubby {g : Glaze} {P Q R S : Panes A}
    (h : ∀ s, P s ⊔ Q s = R s ∧ P s ⊓ Q s = S s) :
    r.cubby g P ⊔ r.cubby g Q = r.cubby g R ∧
    r.cubby g P ⊓ r.cubby g Q = r.cubby g S := by
  rw [cubby_sup, cubby_inf]
  exact ⟨congrArg _ (funext fun s => (h s).1), congrArg _ (funext fun s => (h s).2)⟩

def Test.panes (t : Test) : Panes A :=
  fun s => if t.picks s then ⊤ else ⊥

def Test.frame (t : Test) : Glaze :=
  if t = .G then .both else .plain

lemma Test.link (t : Test) (s) : t.frame.link s = t.links s := by
  by_cases h : t = .G <;> simp [frame, h, Glaze.link, Test.links]

lemma seat_cubby (t : Test) :
    r.seat t A = r.cubby t.frame t.panes := by
  ext x
  rw [mem_seat, mem_cubby]
  refine forall_congr' fun i => ?_
  rw [glazed_apply, Test.link]
  by_cases h : t.picks (r.shade i)
  · simp [allowed, h, Test.panes]
  · simp only [allowed, h, Bool.false_eq_true, not_false_eq_true, true_implies, Test.panes, ↓reduceIte,
        Ideal.mem_bot]
    split
    · exact eq_neg_iff_add_eq_zero
    · rfl

lemma seat_switch (t : Test) (g : Glaze)
    (h : ∀ s : Shade, t.frame.link s ≠ g.link s →
      t.picks s.parent → t.picks s) :
    r.seat t A = r.cubby g t.panes := by
  rw [seat_cubby]
  apply r.cubby_frame
  intro s hs
  by_cases hp : t.picks s.parent
  · simp [Test.panes, h s hs hp]
  · simp [Test.panes, hp]

/-! ### Merges -/

def start : Panes A
  | .Ph | .X | .I | .V | .B => ⊤
  | _ => ⊥

def during (J : Ideal A) : Panes A
  | .Ph | .X | .I | .V | .B | .Q => ⊤
  | .Pc => J
  | _ => ⊥

def finish : Panes A
  | .Out => ⊥
  | _ => ⊤

/-- Intermediate state just after the first join. -/
def primed (A : Type*) [CommRing A] :=
  r.cubby .both (start (A := A))

/-- State partway through the digit joins. -/
def inside (J : Ideal A) :=
  r.cubby .single (during J)

/-- State just before the last join (inputs free). -/
def loaded (A : Type*) [CommRing A] :=
  r.cubby .plain (finish (A := A))

lemma merge_one (A : Type*) [CommRing A] :
    r.seat .G A ⊔ r.seat .VB A = r.primed A ∧
    r.seat .G A ⊓ r.seat .VB A = r.seat .B A := by
  rw [seat_cubby, seat_switch _ .VB .both, seat_switch _ .B .both, primed]
  · apply merge_cubby
    intro s
    cases s <;> dsimp [Test.panes, Test.picks, start] <;> simp
  all_goals intro s; cases s <;> decide

lemma merge_two (A : Type*) [CommRing A] :
    r.primed A ⊔ r.seat .VQ A = r.inside ⊥ ∧
    r.primed A ⊓ r.seat .VQ A = r.seat .V A := by
  rw [primed, inside, cubby_frame _ .single .both, seat_switch _ .VQ .both,
      seat_switch _ .V .both]
  · apply merge_cubby
    intro s
    cases s <;> dsimp [Test.panes, Test.picks, start, during] <;> simp
  · intro s; cases s <;> decide
  · intro s; cases s <;> decide
  · intro s hs
    cases s <;> try exact (hs rfl).elim
    exact le_top

lemma merge_four (A : Type*) [CommRing A] :
    r.inside ⊤ ⊔ r.seat .PcTN A = r.loaded A ∧
    r.inside ⊤ ⊓ r.seat .PcTN A = r.seat .Pc A := by
  rw [inside, loaded, cubby_frame _ .plain .single, seat_switch _ .PcTN .single,
      seat_switch _ .Pc .single]
  · apply merge_cubby
    intro s
    cases s <;> dsimp [Test.panes, Test.picks, during, finish] <;> simp
  · intro s; cases s <;> decide
  · intro s; cases s <;> decide
  · intro s hs
    cases s <;> try exact (hs rfl).elim
    exact le_top

lemma merge_five (A : Type*) [CommRing A] :
    r.loaded A ⊔ r.seat .XTVout A = r.seat .Top A ∧
    r.loaded A ⊓ r.seat .XTVout A = r.seat .XTV A := by
  rw [loaded, seat_cubby, seat_cubby, seat_cubby]
  apply merge_cubby
  intro s
  cases s <;> dsimp [Test.panes, Test.picks, finish] <;> simp

/-! ### Digit slices -/

def strip (J K : Ideal A) : Panes A
  | .I => ⊤
  | .Ph => J
  | .Pc => K
  | _ => ⊥

/-- Part of PI with polynomial coefficients in J. -/
def slice (J : Ideal A) :=
  r.cubby .plain (strip J J)

/-- Slice remainder with additional constraint on the head coefficient.
Here `K ≤ J`. -/
def rest (J K : Ideal A) :=
  r.cubby .plain (strip J K)

lemma strip_switch (J K : Ideal A) :
    r.cubby .plain (strip J K) = r.cubby .single (strip J K) := by
  apply cubby_frame
  intro s hs
  cases s <;> try exact (hs rfl).elim
  exact le_rfl

lemma merge_three {J K : Ideal A} (h : K ≤ J) :
    r.inside K ⊔ r.slice J = r.inside J ∧
    r.inside K ⊓ r.slice J = r.rest J K := by
  rw [slice, rest, strip_switch, strip_switch, inside, inside]
  apply merge_cubby
  intro s
  cases s <;> simp [during, strip, h]

lemma slice_top (A : Type*) [CommRing A] :
    r.slice ⊤ = r.seat .PI A := by
  rw [slice, seat_cubby]
  exact congrArg (r.cubby .plain) (funext fun s => by cases s <;> rfl)

lemma slice_bot (A : Type*) [CommRing A] :
    r.slice ⊥ = r.seat .I A := by
  rw [slice, seat_cubby]
  exact congrArg (r.cubby .plain) (funext fun s => by cases s <;> rfl)

lemma slice_mono : Monotone (r.slice (A := A)) := by
  intro J K h
  apply cubby_mono
  intro s
  cases s <;> simp [strip, h]

lemma slice_le (J : Ideal A) : r.slice J ≤ r.seat .PI A :=
  (r.slice_mono le_top).trans_eq (r.slice_top A)

lemma mem_slice {J : Ideal A} {x} :
    x ∈ r.slice J ↔ x ∈ r.seat .PI A ∧ ∀ i, x (r.pin i) ∈ J := by
  constructor
  · intro hx
    refine ⟨r.slice_le J hx, fun i => ?_⟩
    have h := r.mem_cubby.mp hx (r.pin i)
    rw [shade_pin] at h
    split at h <;> exact h
  · rintro ⟨hx, h⟩
    rw [← slice_top] at hx
    refine r.mem_cubby.mpr fun i => ?_
    have hx' := r.mem_cubby.mp hx i
    rcases i with o | (t | i)
    · exact hx'
    · cases t <;> exact hx'
    · rw [shade_pin]
      split <;> exact h i

lemma rest_le {J K : Ideal A} (h : K ≤ J) : r.rest J K ≤ r.slice J := by
  apply cubby_mono
  intro s
  cases s <;> simp [strip, h]

lemma mem_rest {J K : Ideal A} (h : K ≤ J) {x} :
    x ∈ r.rest J K ↔ x ∈ r.slice J ∧ x (r.pin 0) ∈ K := by
  constructor
  · intro hx
    refine ⟨r.rest_le h hx, ?_⟩
    have h := r.mem_cubby.mp hx (r.pin 0)
    rw [shade_pin, ite_eq_left rfl] at h
    exact h
  · rintro ⟨hx, h⟩
    refine r.mem_cubby.mpr fun i => ?_
    have hx' := r.mem_cubby.mp hx i
    rcases i with o | (t | i)
    · exact hx'
    · cases t <;> exact hx'
    · rw [shade_pin] at hx' ⊢
      by_cases hi : i = 0
      · subst i; rw [ite_eq_left rfl]; exact h
      · rw [ite_eq_right hi] at hx' ⊢
        exact hx'

end OAI.NumberTheory.Transcendence.PadicSchanuel.FilteredTestSystem

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FilteredTestSystem

open Matrix Polylogarithm PolyAction OAI.NumberTheory.Transcendence.Schanuel

variable (r : FilteredTestSystem) {A : Type*} [CommRing A]

/-! ### Map helpers -/

lemma mem_after_iff (g : GL r.Wire A) (P Q : Submodule A (r.Wire → A))
    (h : ∀ x : r.Wire → A, x ∈ P → g.val *ᵥ x ∈ Q)
    (h' : ∀ x : r.Wire → A, x ∈ Q → (g⁻¹).val *ᵥ x ∈ P)
    (x : r.Wire → A) : g.val *ᵥ x ∈ Q ↔ x ∈ P := by
  refine ⟨fun hx => ?_, h x⟩
  simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec] using h' _ hx

lemma map_of_iff (g : GL r.Wire A) (P Q : Submodule A (r.Wire → A))
    (h : ∀ x : r.Wire → A, g.val *ᵥ x ∈ Q ↔ x ∈ P) :
    P.map g.val.mulVecLin = Q := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (h y).2 hy
  · intro hx
    have e : g.val *ᵥ (g⁻¹).val *ᵥ x = x := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
    exact ⟨_, (h _).1 (by rwa [e]), e⟩

/-! ### Translation blocks -/

section
variable (v : r.shape.Q → A) (x : r.Wire → A)

lemma trans_out (i) :
    ((r.shape.trans v).val *ᵥ x) (.inl i) =
      (r.shape.outMat v *ᵥ x ∘ Sum.inl) i := by
  rw [Shape.val_trans, Shape.transMat, fromBlocks_mulVec, Sum.elim_inl, zero_mulVec, add_zero]

lemma trans_in (i) :
    ((r.shape.trans v).val *ᵥ x) (.inr i) =
      Sum.elim (x ∘ r.tag)
        (center r.shape.d (v ∘ r.shape.sel) *ᵥ x ∘ r.pin) i := by
  simp only [Shape.val_trans, Shape.transMat, Shape.inMat, fromBlocks_mulVec, Sum.elim_inr,
    zero_mulVec, zero_add, add_zero, one_mulVec]
  rfl

lemma trans_tag (i) :
    ((r.shape.trans v).val *ᵥ x) (r.tag i) = x (r.tag i) := r.trans_in v x _

lemma trans_pin (j) :
    ((r.shape.trans v).val *ᵥ x) (r.pin j) =
      (center r.shape.d (v ∘ r.shape.sel) *ᵥ x ∘ r.pin) j := r.trans_in v x _

lemma center_no_const (j : r.shape.Pin) (hj : j ≠ 0) :
    center r.shape.d (v ∘ r.shape.sel) j 0 = 0 := by
  rw [center, transpose_apply, affMat_apply]
  have : j.val ≠ 0 := fun h => hj (Mon.val_injective h)
  simp [MvPolynomial.coeff_one, this.symm]

lemma center_head (j : r.shape.Pin) :
    center r.shape.d (v ∘ r.shape.sel) 0 j =
      evalVec r.shape.d (-(v ∘ r.shape.sel)) j := by
  rw [center, transpose_apply, affMat_apply]
  rw [Mon.val_zero]
  change MvPolynomial.constantCoeff (monoEval j.val (affine 1 (-(v ∘ r.shape.sel)))) = _
  rw [map_monoEval, evalVec_eq]
  congr 1
  ext i
  simp [affine]

end

/-! ### Test invariance -/

lemma Test.pc_of_ph {t : Test} (h : t ≠ .G) : t.picks .Ph → t.picks .Pc := by
  cases t <;> first | decide | exact (h rfl).elim

lemma links_pin (t : Test) (j) : t.links (r.shade (r.pin j)) = false := by
  rw [shade_pin]
  split <;> simp [Test.links, Shade.extra]

lemma pin_not_picked {t : Test} {v : r.shape.Q → A}
    (h : t = .G → v ∘ r.shape.sel = 0)
    {j k : r.shape.Pin} (hj : ¬ r.allowed t (r.pin j))
    (hk : center r.shape.d (v ∘ r.shape.sel) j k ≠ 0) :
    ¬ r.allowed t (r.pin k) := by
  by_cases he : j = k
  · exact he ▸ hj
  by_cases hg : t = .G
  · rw [h hg, center_zero, Matrix.one_apply_ne he] at hk
    contradiction
  have hko : k ≠ 0 := by
    rintro rfl
    exact hk (r.center_no_const v j he)
  rw [allowed, shade_pin] at hj ⊢
  rw [ite_eq_right hko]
  intro hk'
  apply hj
  split
  · exact Test.pc_of_ph hg hk'
  · exact hk'

lemma trans_mem_seat {t : Test} {v : r.shape.Q → A}
    (h : t = .G → v ∘ r.shape.sel = 0)
    {x : r.Wire → A} (hx : x ∈ r.seat t A) :
    (r.shape.trans v).val *ᵥ x ∈ r.seat t A := by
  rw [mem_seat] at hx ⊢
  rintro (i | (i | j)) hi
  · have hn (k) : ¬ t.links (r.shade (.inl k)) := by simp [shade, Test.links, Shade.extra]
    have : x ∘ Sum.inl = 0 := by
      ext k
      simpa only [Function.comp_apply, Pi.zero_apply, ite_eq_right (hn k)] using hx (.inl k) hi
    rw [trans_out, ite_eq_right (hn i), this, mulVec_zero, Pi.zero_apply]
  · rw [parent, trans_tag, trans_tag]
    exact hx (r.tag i) hi
  · rw [trans_pin, links_pin, ite_eq_right Bool.false_ne_true, mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : center r.shape.d (v ∘ r.shape.sel) j k = 0
    · rw [hk, zero_mul]
    · rw [Function.comp_apply, hx _ (r.pin_not_picked h hi hk), links_pin,
        ite_eq_right Bool.false_ne_true, mul_zero]

lemma map_trans_seat {t : Test} {v : r.shape.Q → A}
    (h : t = .G → v ∘ r.shape.sel = 0) :
    (r.seat t A).map (r.shape.trans v).val.mulVecLin = r.seat t A := by
  apply r.map_of_iff
  apply r.mem_after_iff
  · exact fun _ => r.trans_mem_seat h
  · rw [← Shape.trans_neg]
    refine fun _ => r.trans_mem_seat (fun ht => ?_)
    change -(v ∘ _) = _
    rw [h ht, neg_zero]

lemma scale_mem_seat (χ : Aˣ) {t : Test}
    {x : r.Wire → A} (hx : x ∈ r.seat t A) :
    (r.shape.scale χ).val *ᵥ x ∈ r.seat t A := by
  rw [mem_seat] at hx ⊢
  intro i hi
  rw [Shape.val_scale, Shape.scaleMat, mulVec_diagonal, mulVec_diagonal,
      grade_parent, hx i hi]
  split
  · rw [mul_neg]
  · rw [mul_zero]

lemma map_scale_seat (t : Test) (χ : Aˣ) :
    (r.seat t A).map (r.shape.scale χ).val.mulVecLin = r.seat t A := by
  apply r.map_of_iff
  apply r.mem_after_iff
  · exact fun _ => r.scale_mem_seat _
  · rw [← Shape.scale_inv]
    exact fun _ => r.scale_mem_seat _

lemma map_twist_seat {t : Test} {v : r.shape.Q → A} (χ : Aˣ)
    (h : t = .G → v ∘ r.shape.sel = 0) :
    (r.seat t A).map (r.shape.twist χ v).val.mulVecLin = r.seat t A := by
  rw [Shape.twist, Units.val_mul, mulVecLin_mul, Submodule.map_comp,
    map_trans_seat r h, map_scale_seat]

/-! ### Slice invariance -/

lemma trans_mem_slice (v : r.shape.Q → A) {J : Ideal A}
    {x : r.Wire → A} (hx : x ∈ r.slice J) :
    (r.shape.trans v).val *ᵥ x ∈ r.slice J := by
  rw [mem_slice] at hx ⊢
  refine ⟨r.trans_mem_seat (by simp) hx.1, fun j => ?_⟩
  rw [trans_pin, mulVec, dotProduct]
  exact sum_mem fun i _ => J.mul_mem_left _ (hx.2 i)

lemma trans_mem_slice_iff (v : r.shape.Q → A) {J : Ideal A} (x : r.Wire → A) :
    (r.shape.trans v).val *ᵥ x ∈ r.slice J ↔ x ∈ r.slice J := by
  apply r.mem_after_iff
  · exact fun _ => r.trans_mem_slice v
  · rw [← Shape.trans_neg]
    exact fun _ => r.trans_mem_slice _

lemma map_trans_slice (v : r.shape.Q → A) (J : Ideal A) :
    (r.slice J).map (r.shape.trans v).val.mulVecLin = r.slice J :=
  r.map_of_iff _ _ _ (r.trans_mem_slice_iff v)

/-! ### Slice after deleting a dart -/

def tip (b : r.shape.Y → A) : (r.Wire → A) →ₗ[A] A where
  toFun x := (x ∘ r.pin) ⬝ᵥ evalVec r.shape.d b
  map_add' _ _ := add_dotProduct ..
  map_smul' _ _ := smul_dotProduct ..

lemma tip_apply (b : r.shape.Y → A) (x) :
    r.tip b x = ∑ i, x (r.pin i) * evalVec r.shape.d b i := rfl

lemma trans_head (v : r.shape.Q → A) (x : r.Wire → A) :
    ((r.shape.trans v).val *ᵥ x) (r.pin 0) =
      r.tip (-(v ∘ r.shape.sel)) x := by
  rw [trans_pin, tip_apply, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [center_head]; exact mul_comm ..

variable {J K : Ideal A}

lemma tip_mem (b : r.shape.Y → A) {x} (hx : x ∈ r.slice J) :
    r.tip b x ∈ J := by
  rw [tip_apply]
  exact sum_mem fun i _ => J.mul_mem_right _ ((r.mem_slice.mp hx).2 i)

lemma tip_cong {I : Ideal A} {b c : r.shape.Y → A}
    (h : J * I ≤ K) (he : ∀ i, b i - c i ∈ I)
    {x} (hx : x ∈ r.slice J) :
    r.tip b x ∈ K ↔ r.tip c x ∈ K := by
  have eq : Ideal.Quotient.mk I ∘ b = Ideal.Quotient.mk I ∘ c :=
    funext fun i => Ideal.Quotient.eq.mpr (he i)
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
  have e : Ideal.Quotient.mk K (r.tip b x) = Ideal.Quotient.mk K (r.tip c x) := by
    rw [Ideal.Quotient.eq, tip_apply, tip_apply, ← Finset.sum_sub_distrib]
    refine h (sum_mem fun i _ => ?_)
    rw [← mul_sub]
    refine Ideal.mul_mem_mul ((r.mem_slice.mp hx).2 i) ?_
    rw [← Ideal.Quotient.eq, map_evalVec, map_evalVec]
    exact congrArg (evalVec r.shape.d · i) eq
  rw [e]

/-- Position of a scaled unisolvent point. -/
def spot (A : Type*) [CommRing A] (u : ℤ) (α : r.shape.Pin) : r.shape.Y → A :=
  fun i => u * (MomentPacking.samplePoints r.shape.Y r.shape.d α i : A)

/-- Test: the slice with one evaluation deleted. -/
def deletion (u : ℤ) (α : r.shape.Pin) (J K : Ideal A) :=
  r.slice J ⊓ Submodule.comap (r.tip (r.spot A u α)) K

variable (u : ℤ)

lemma mem_deletion (α : r.shape.Pin) {x} :
    x ∈ r.deletion u α J K ↔ x ∈ r.slice J ∧ r.tip (r.spot A u α) x ∈ K := Iff.rfl

lemma deletion_le (α : r.shape.Pin) :
    r.deletion u α J K ≤ r.slice J := inf_le_left

lemma le_deletion (α : r.shape.Pin) (h : K ≤ J) :
    r.slice K ≤ r.deletion u α J K :=
  fun _ hx => ⟨r.slice_mono h hx, r.tip_mem _ hx⟩

lemma deletion_to_rest {α : r.shape.Pin} {v : r.shape.Q → A} {I : Ideal A}
    (h : K ≤ J) (hle : J * I ≤ K)
    (he : ∀ i, -v (r.shape.sel i) - r.spot A u α i ∈ I) :
    (r.deletion u α J K).map (r.shape.trans v).val.mulVecLin = r.rest J K := by
  apply r.map_of_iff
  intro x
  rw [mem_rest r h, trans_mem_slice_iff, trans_head, mem_deletion]
  exact and_congr_right (fun hx => r.tip_cong hle he hx)

/-! ### Joint deletion -/

def stride : ℤ :=
  (MomentPacking.sampleMatrix r.shape.Y r.shape.d u).det

def hitMat (A : Type*) [CommRing A] : Matrix r.shape.Pin r.shape.Pin A :=
  .of fun i α => evalVec r.shape.d (r.spot A u α) i

lemma hitMat_det :
    (r.hitMat u A).det = (r.stride u : A) := by
  let φ := Int.castRingHom A
  change _ = φ (MomentPacking.sampleMatrix r.shape.Y r.shape.d u).det
  rw [RingHom.map_det]
  apply congrArg
  ext i α
  change evalVec _ _ i =
    φ (evalVec r.shape.d (u • MomentPacking.samplePoints r.shape.Y r.shape.d α) i)
  rw [map_evalVec]
  apply congrArg (evalVec r.shape.d · i)
  ext
  simp [spot, φ]

lemma to_slice (x : r.Wire → A)
    (hx : ∀ α, x ∈ r.deletion u α J K) :
    (r.stride u : A) • x ∈ r.slice K := by
  rw [mem_slice]
  refine ⟨(r.seat .PI A).smul_mem _ (r.slice_le J (hx 0).1), fun i => ?_⟩
  have : (x ∘ r.pin) ᵥ* r.hitMat u A ᵥ* (r.hitMat u A).adjugate =
      ((r.stride u : A) • x) ∘ r.pin := by
    rw [vecMul_vecMul, mul_adjugate, vecMul_smul, hitMat_det, vecMul_one]
    rfl
  change (((r.stride u : A) • x) ∘ r.pin) i ∈ _
  rw [← this, vecMul, dotProduct]
  exact sum_mem fun α _ => K.mul_mem_right _ (hx α).2

end OAI.NumberTheory.Transcendence.PadicSchanuel.FilteredTestSystem
