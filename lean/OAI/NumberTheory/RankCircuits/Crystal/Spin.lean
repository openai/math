module
-- OAI.NumberTheory.EllipticRank changes: pointed observation in Pod.
public import OAI.NumberTheory.RankCircuits.Crystal.Wire

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
namespace Wire
open EC
open Igneous (Rack)

variable {E : Env} {r : Rack} {u : Job E}
open Equiv (Perm)
open Igneous.Rack (advance observe packCell cellShift)

/-- Smaller grid as subgroup. -/
def listenIn (r : Rack) (u : Job E) (l : r.Level) :
    r.Letter u l →+ Grid u.d :=
  Grid.inc ⟨_, (r.side_cut u l).symm⟩

lemma listenIn_inj (r : Rack) (u : Job E) (l : r.Level) :
    Function.Injective (listenIn r u l) :=
  fun _ _ h => Subtype.ext (congrArg (Subtype.val (p:=fun x => x ∈ grid u.d)) h)

variable (a : StdDuet r)

def amp : Note u a →+ Duo u where
  toFun x i := listenIn r u a.1 (x i)
  map_zero' := by funext i; exact map_zero _
  map_add' _ _ := by funext i; exact map_add _ _ _

lemma amp_inj : Function.Injective (amp a (u:=u)) := by
  intro x y h
  exact funext fun i => listenIn_inj _ _ _ (congrFun h i)

lemma amp_emit (x : Duo u) :
    amp a (emit a x) = r.cut u a.1 • x := by
  funext i; rfl

lemma note_killed (x : Note u a) : r.side u a.1 • x = 0 := by
  funext i; exact Grid.killed _

lemma amp_preim (x : Duo u) (hx : r.side u a.1 • x = 0) :
    ∃ y, amp a y = x := by
  refine ⟨fun i => ⟨(x i : Pt), congrArg Subtype.val (congrFun hx i)⟩, rfl⟩

lemma dim_preim (f : AddAut (Duo u)) (x : Note u a) :
    ∃ y, amp a y = f (amp a x) := by
  apply amp_preim
  rw [← map_nsmul, ← map_nsmul, note_killed, map_zero, map_zero]

/-- Restrict automorphism to a Note. -/
def dimNote (f : AddAut (Duo u)) : AddAut (Note u a) where
  toFun x := (dim_preim a f x).choose
  invFun x := (dim_preim a f.symm x).choose
  left_inv x := by
    apply amp_inj
    rw [(dim_preim ..).choose_spec, (dim_preim ..).choose_spec]
    exact f.left_inv _
  right_inv x := by
    apply amp_inj
    rw [(dim_preim ..).choose_spec, (dim_preim ..).choose_spec]
    exact f.right_inv _
  map_add' x y := by
    apply amp_inj
    rw [(dim_preim ..).choose_spec, map_add, map_add, map_add,
      (dim_preim ..).choose_spec, (dim_preim ..).choose_spec]

lemma dim_amp (f : AddAut (Duo u)) (x) :
    amp a (dimNote a f x) = f (amp a x) :=
  (dim_preim ..).choose_spec

lemma dim_add (f g : AddAut (Duo u)) :
    dimNote a (f+g) = dimNote a f + dimNote a g := by
  apply AddEquiv.ext; intro x
  apply amp_inj
  change amp a _ = amp a (dimNote a f (dimNote a g x))
  rw [dim_amp, dim_amp, dim_amp]; rfl

lemma dim_emit (f : AddAut (Duo u)) (x) :
    dimNote a f (emit a x) = emit a (f x) := by
  apply amp_inj
  rw [dim_amp, amp_emit, amp_emit, map_nsmul]

/-- On registry, apply endomorphism to the paired slots in each column. -/
def onCord (f : Duo u →+ Duo u) : Cord r u →+ Cord r u where
  toFun v j := f (v j)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

lemma play_onCord (f : Duo u →+ Duo u) (v : Cord r u) (l) :
    play l (onCord f v) = f (play l v) := by
  change (∑ j, _ • f (v j)) = f (∑ j, _ • v j)
  rw [map_sum]
  simp only [map_zsmul]

abbrev castCord (f : AddAut (Duo u)) : Cord r u →+ Cord r u :=
  onCord f.toAddMonoidHom

def twirlFn (f : AddAut (Duo u)) : r.Registry u →+ r.Registry u where
  toFun ρ := ρ + thread a (castCord f (block a ρ) - block a ρ)
  map_zero' := by simp only [map_zero, sub_self, add_zero]
  map_add' _ _ := by simp only [map_add, add_sub_add_comm]; abel

variable (f g : AddAut (Duo u)) (ρ : r.Registry u)

lemma twirlFn_def : twirlFn a f ρ =
    ρ + thread a (castCord f (block a ρ) - block a ρ) := rfl

lemma twirlFn_block :
    block a (twirlFn a f ρ) = castCord f (block a ρ) := by
  rw [twirlFn_def, map_add, block_thread]; abel

lemma twirlFn_zero : twirlFn a 0 ρ = ρ := by
  rw [twirlFn_def]
  change ρ + thread a (block a ρ - block a ρ) = _
  rw [sub_self, map_zero, add_zero]

lemma twirlFn_add :
    twirlFn a (f+g) ρ = twirlFn a f (twirlFn a g ρ) := by
  rw [twirlFn_def, twirlFn_def, twirlFn_block, twirlFn_def,
    show castCord (f+g) (block a ρ) = castCord f (castCord g (block a ρ)) from rfl,
    add_assoc, ← map_add]
  congr 2
  abel

def twirl : AddAut (r.Registry u) where
  toFun := twirlFn a f
  map_add' := map_add _
  invFun := twirlFn a (-f)
  left_inv ρ := by rw [← twirlFn_add, neg_add_cancel, twirlFn_zero]
  right_inv ρ := by rw [← twirlFn_add, add_neg_cancel, twirlFn_zero]

lemma twirl_def : twirl a f ρ =
    ρ + thread a (castCord f (block a ρ) - block a ρ) := rfl

lemma twirl_block :
    block a (twirl a f ρ) = castCord f (block a ρ) := twirlFn_block ..

lemma twirl_add : twirl a (f+g) = twirl a f + twirl a g :=
  AddEquiv.ext (twirlFn_add a f g)

lemma twirl_thread (v) : twirl a f (thread a v) = thread a (castCord f v) := by
  rw [twirl_def, block_thread, map_sub]; abel

lemma twirl_flat (h : block a ρ = 0) : twirl a f ρ = ρ := by
  rw [twirl_def, h, map_zero, sub_self, map_zero, add_zero]

def playNote : Perm (r.Packet u) := warp a (dimNote a f).toEquiv

lemma playNote_advance :
    playNote a f * advance ρ = advance (twirl a f ρ) * playNote a f := by
  apply Equiv.ext; intro x
  simp only [playNote, Equiv.Perm.mul_apply]
  refine note_ext a rfl rfl ?_ ?_
  · rw [warp_note, note_advance, note_advance, warp_note, warp_lid, twirl_block,
      play_onCord]
    exact (map_add (dimNote a f) ..).trans (by rw [dim_emit]; rfl)
  · intro k hk
    rw [warp_out _ _ _ hk, lines_advance, lines_advance, warp_lid,
      twirl_def, map_add, Pi.add_apply, Pi.add_apply, Pi.add_apply, buzz_thread_out _ _ hk,
      add_zero, warp_out _ _ _ hk]

/-- Representation on cells, the paired row action. -/
def spin : Perm (r.Cell u) := relay (twirl a f).toEquiv (playNote a f)

@[simp] lemma spin_fst (x) : (spin a f x).1 = twirl a f x.1 := rfl
@[simp] lemma spin_obs (x) : observe (spin a f x) = Rack.hearPod (playNote a f) (observe x) :=
  relay_obs ..

lemma playNote_add : playNote a (f+g) = playNote a f * playNote a g := by
  rw [playNote, playNote, playNote, dim_add, ← warp_mul]; rfl

lemma spin_add : spin a (f+g) = spin a f * spin a g := by
  rw [spin, spin, spin, relay_mul, twirl_add, playNote_add]; rfl

lemma spin_zero : spin a (0 : AddAut (Duo u)) = 1 :=
  mul_right_cancel (a := spin a (0 : AddAut (Duo u))) (by rw [← spin_add, add_zero, one_mul])

lemma spin_neg : spin a (-f) = (spin a f)⁻¹ :=
  (eq_inv_of_mul_eq_one_left (by rw [← spin_add, neg_add_cancel, spin_zero]))

lemma spin_shift :
    spin a f * cellShift ρ = cellShift (twirl a f ρ) * spin a f := by
  apply Equiv.ext; intro x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  refine Rack.cell_ext ?_ ?_
  · rw [spin_fst, shift_fst, shift_fst, spin_fst, map_add]
  · rw [spin_obs, Rack.observe_cellShift, Rack.observe_cellShift, spin_obs, ← Equiv.Perm.mul_apply,
      ← map_mul, playNote_advance, map_mul, Equiv.Perm.mul_apply]

lemma spin_flat (h : block a ρ = 0) : Commute (spin a f) (cellShift ρ) := by
  show _ * _ = _ * _
  rw [spin_shift, twirl_flat _ _ _ h]

lemma spin_thread (v) :
    spin a f * cellShift (thread a v) =
      cellShift (thread a (castCord f v)) * spin a f := by
  rw [spin_shift, twirl_thread]

lemma spin_hush :
    spin a f * hush ρ = hush (twirl a f ρ) * spin a f := by
  apply Equiv.ext; intro x; apply Rack.cell_ext <;> simp

section
variable (A B : AddAut (Grid u.d))

/-- Horizontal only. -/
def plain : AddAut (Duo u) where
  toFun x := ![A (x 0), x 1]
  invFun x := ![A.symm (x 0), x 1]
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv x := by funext i; fin_cases i <;> simp
  map_add' x y := by funext i; fin_cases i <;> simp

@[simp] lemma plain_h (x) : plain A x 0 = A (x 0) := rfl
@[simp] lemma plain_v (x) : plain A x 1 = x 1 := rfl

lemma plain_add : plain (A+B) = plain A + plain B := by
  apply AddEquiv.ext; intro x; funext i; fin_cases i <;> rfl

lemma twirl_plain_h (j) :
    twirl a (plain A) ρ (a.slot 0,j) = A (ρ (a.slot 0,j)) :=
  congrFun (congrFun (twirl_block a (plain A) ρ) j) 0

lemma twirl_plain_out (k) (hne : k ≠ a.slot 0) (j) :
    twirl a (plain A) ρ (k,j) = ρ (k,j) := by
  rcases in_or_out a k with ⟨i,rfl⟩|h
  · fin_cases i
    · exact (hne rfl).elim
    · exact congrFun (congrFun (twirl_block a (plain A) ρ) j) 1
  · rw [twirl_def, Pi.add_apply, thread_out _ _ h, add_zero]

lemma spin_plain_flat (h : ∀ j, ρ (a.slot 0,j) = 0) : Commute (spin a (plain A)) (cellShift ρ) := by
  have e : twirl a (plain A) ρ = ρ := by
    funext ⟨k,j⟩
    by_cases hk : k = a.slot 0
    · rw [hk, twirl_plain_h, h, map_zero]
    · exact twirl_plain_out _ _ _ _ hk _
  show _ * _ = _ * _
  rw [spin_shift, e]

lemma playNote_amp (x) :
    amp a (note a (playNote a f x)) = f (amp a (note a x)) := by
  rw [playNote, warp_note]; exact dim_amp ..

def ampLine (x : r.Packet u) (k : r.Row) := listenIn r u k.1 (lines x k)

lemma plain_lines_h (x) :
    ampLine (playNote a (plain A) x) (a.slot 0) = A (ampLine x (a.slot 0)) :=
  congrFun (playNote_amp a (plain A) x) 0

lemma plain_lines_out (x) (k) (hne : k ≠ a.slot 0) :
    lines (playNote a (plain A) x) k = lines x k := by
  rcases in_or_out a k with ⟨i,rfl⟩|h
  · fin_cases i
    · exact (hne rfl).elim
    · exact listenIn_inj _ _ _ (congrFun (playNote_amp a (plain A) x) 1)
  · exact warp_out _ _ _ h

lemma spin_plain_eq (b : StdDuet r) (h : a.slot 0 = b.slot 0) :
    spin a (plain A) = spin b (plain A) := by
  unfold spin
  congr 1
  · congr 1
    apply AddEquiv.ext; intro ρ; funext ⟨k,j⟩
    by_cases hk : k = a.slot 0
    · rw [hk, twirl_plain_h, h, twirl_plain_h]
    · rw [twirl_plain_out _ _ _ _ hk, twirl_plain_out _ _ _ _ (h ▸ hk)]
  · apply Equiv.ext; intro x
    refine packet_ext rfl ?_ rfl
    funext k
    by_cases hk : k = a.slot 0
    · apply listenIn_inj
      change ampLine _ _ = ampLine _ _
      rw [hk, plain_lines_h, h, plain_lines_h]
    · rw [plain_lines_out _ _ _ _ hk, plain_lines_out _ _ _ _ (h ▸ hk)]

end

variable (L M : Grid u.d →+ Grid u.d)

/-- Negative spatial slant. -/
def inclineBy : AddAut (Duo u) where
  toFun x := ![x 0, x 1 - L (x 0)]
  invFun x := ![x 0, x 1 + L (x 0)]
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv x := by funext i; fin_cases i <;> simp
  map_add' x y := by funext i; fin_cases i <;> simp; abel

@[simp] lemma inclineBy_h (x) : inclineBy L x 0 = x 0 := rfl
@[simp] lemma inclineBy_v (x) : inclineBy L x 1 = x 1 - L (x 0) := rfl

lemma inclineBy_add : inclineBy (L+M) = inclineBy L + inclineBy M := by
  apply AddEquiv.ext; intro x; funext i
  fin_cases i <;> simp [AddAut.add_apply]; abel

lemma inclineBy_zero : inclineBy 0 = (0 : AddAut (Duo u)) := by
  apply AddEquiv.ext; intro x; funext i; fin_cases i <;> simp

lemma inclineBy_plain (A : AddAut (Grid u.d)) :
    inclineBy L + plain A = plain A + inclineBy (L.comp A.toAddMonoidHom) := by
  apply AddEquiv.ext; intro x; funext i; fin_cases i <;> rfl

end OAI.NumberTheory.RankCircuits.Crystal.Deck.Wire
