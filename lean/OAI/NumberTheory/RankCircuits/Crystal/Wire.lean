module
-- OAI.NumberTheory.EllipticRank changes: pointed observation in Pod, spare signals.
public import OAI.NumberTheory.RankCircuits.Igneous.Packet
public import OAI.NumberTheory.RankCircuits.Crystal.Duet

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
namespace Wire
open EC
open Igneous (Rack)

variable {E : Env} {r : Rack} {u : Job E}
open Equiv (Perm)
open Igneous.Rack (advance hearPod observe packCell cellShift)

/-- Coupled cell permutation induced on registry and observation. -/
def relay (g : Perm (r.Registry u)) (a : Perm (r.Packet u)) : Perm (r.Cell u) where
  toFun x := packCell (g x.1) (hearPod a (observe x))
  invFun y := packCell (g⁻¹ y.1) ((hearPod a)⁻¹ (observe y))
  left_inv x := by simp
  right_inv y := by simp

section
variable (g h : Perm (r.Registry u)) (a b : Perm (r.Packet u))

@[simp] lemma relay_fst (x) : (relay g a x).1 = g x.1 := rfl
@[simp] lemma relay_obs (x) : observe (relay g a x) = hearPod a (observe x) := by
  simp [relay]

lemma relay_mul : relay g a * relay h b = relay (g*h) (a*b) := by
  apply Equiv.ext; intro x; apply Rack.cell_ext <;> simp

lemma relay_comm (hg : Commute g h) (ha : Commute a b) : Commute (relay g a) (relay h b) := by
  show _ * _ = _ * _
  rw [relay_mul, relay_mul, hg.eq, ha.eq]

lemma shift_relay (ρ : r.Registry u) :
    cellShift ρ = relay (Equiv.addLeft ρ) (advance ρ) := by
  apply Equiv.ext; intro x; refine Rack.cell_ext rfl ?_
  rw [relay_obs, Rack.observe_cellShift]
end

/-- Registry-only translation. -/
def hush (ρ : r.Registry u) := relay (Equiv.addLeft ρ) 1

variable (ρ σ : r.Registry u)

@[scoped simp] lemma shift_fst (x) : (cellShift ρ x).1 = ρ + x.1 := rfl
@[simp] lemma hush_fst (x) : (hush ρ x).1 = ρ + x.1 := rfl
@[simp] lemma hush_obs (x) : observe (hush ρ x) = observe x := by simp [hush]

lemma shift_add : cellShift (ρ+σ) = cellShift ρ * cellShift σ := by
  apply Equiv.ext; intro x
  exact Prod.ext (add_assoc ..) rfl

lemma shift_comm : Commute (cellShift ρ) (cellShift σ) := by
  show _ * _ = _ * _
  rw [← shift_add, ← shift_add, add_comm]

lemma hush_add : hush (ρ+σ) = hush ρ * hush σ := by
  apply Equiv.ext; intro x; apply Rack.cell_ext <;> simp [add_assoc]

lemma hush_comm : Commute (hush ρ) (cellShift σ) := by
  show _ * _ = _ * _
  apply Equiv.ext; intro x; apply Rack.cell_ext <;> simp [Rack.observe_cellShift, add_left_comm]

/-- Two-slot block in a registry. Column first. -/
abbrev Cord (r : Rack) (u : Job E) := r.Col → Fin 2 → Grid u.d
abbrev Note (u : Job E) (a : StdDuet r) := Fin 2 → r.Letter u a.1

variable (a : StdDuet r)

def block : r.Registry u →+ Cord r u where
  toFun x j i := x (a.slot i,j)
  map_zero' := rfl
  map_add' _ _ := rfl

def Outside (k : r.Row) : Prop := ∀ i, a.slot i ≠ k

lemma in_or_out (k : r.Row) : (∃ i, a.slot i = k) ∨ Outside a k :=
  em _ |>.imp_right fun h i e => h ⟨i,e⟩

def thread : Cord r u →+ r.Registry u where
  toFun x j :=
    if j.1 = a.slot 0 then x j.2 0
    else if j.1 = a.slot 1 then x j.2 1
    else 0
  map_zero' := by ext; split_ifs <;> rfl
  map_add' x y := by funext j; simp only [Pi.add_apply]; split_ifs; rfl; rfl; simp

lemma thread_at (v : Cord r u) (i j) : thread a v (a.slot i,j) = v j i := by
  fin_cases i <;> simp [thread, a.inj.eq_iff]

lemma thread_out (v : Cord r u) {k} (h : Outside a k) (j) :
    thread a v (k,j) = 0 := by
  simp [thread, (h 0).symm, (h 1).symm]

@[simp] lemma block_thread (v : Cord r u) : block a (thread a v) = v := by
  funext j i; exact thread_at ..

def listen : r.Letters u →+ Note u a where
  toFun x i := x (a.slot i)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Set two rows' notes. -/
def write (v : Note u a) (x : r.Letters u) : r.Letters u :=
  Function.update (Function.update x (a.slot 1) (v 1)) (a.slot 0) (v 0)

@[simp] lemma listen_write (v : Note u a) (x) :
    listen a (write a v x) = v := by
  funext i
  change (write a v x) (a.slot i) = v i
  fin_cases i
  · exact Function.update_self ..
  · change (Function.update (Function.update x (a.slot 1) (v 1)) (a.slot 0) (v 0)) (a.slot 1) = v 1
    rw [Function.update_of_ne (fun h => by cases a.inj h), Function.update_self]

lemma write_out (v : Note u a) (x) {k} (h : Outside a k) :
    write a v x k = x k := by
  rw [write, Function.update_of_ne (h 0).symm, Function.update_of_ne (h 1).symm]

lemma notes_ext {x y : r.Letters u} (h : listen a x = listen a y)
    (hout : ∀ k, Outside a k → x k = y k) : x = y := by
  funext k
  rcases in_or_out a k with ⟨i,rfl⟩|k
  · exact congrFun h i
  · exact hout _ k

lemma block_ext {ρ σ : r.Registry u} (h : block a ρ = block a σ)
    (hout : ∀ k, Outside a k → ∀ j, ρ (k,j) = σ (k,j)) : ρ = σ := by
  funext ⟨k,j⟩
  rcases in_or_out a k with ⟨i,rfl⟩|k
  · exact congrFun (congrFun h j) i
  · exact hout _ k j

abbrev Lid (r : Rack) (u : Job E) := r.Marks u × r.Bits E × r.Annex u

def lid (x : r.Packet u) : Lid r u := (x.1, x.2.1, x.2.2.2.2)
def lines (x : r.Packet u) : r.Letters u := x.2.2.1
def drum (x : r.Packet u) : r.Dummy u := x.2.2.2.1

def kit (l : Lid r u) (s : r.Letters u) (d : r.Dummy u) : r.Packet u :=
  (l.1, l.2.1, s, d, l.2.2)

lemma packet_ext {x y : r.Packet u}
    (hl : lid x = lid y) (hs : lines x = lines y) (hd : drum x = drum y) : x = y := by
  change kit (lid x) (lines x) (drum x) = _
  rw [hl,hs,hd]; rfl

def note (x : r.Packet u) : Note u a := listen a (lines x)

lemma note_ext {x y : r.Packet u}
    (hl : lid x = lid y) (hd : drum x = drum y)
    (h : note a x = note a y)
    (hout : ∀ k, Outside a k → lines x k = lines y k) : x = y :=
  packet_ext hl (notes_ext a h hout) hd

def buzz (l : Lid r u) : r.Registry u →+ r.Letters u :=
  Rack.modulate l.1 l.2.1

def play (l : Lid r u) : Cord r u →+ (Fin 2 → Grid u.d) where
  toFun z := ∑ j, Rack.signal l.1 l.2.1 j • z j
  map_zero' := by simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero]
  map_add' _ _ := by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]

abbrev Duo (u : Job E) := Fin 2 → Grid u.d

def emit : Duo u →+ Note u a where
  toFun x i := r.chop u a.1 (x i)
  map_zero' := by ext i; simp
  map_add' _ _ := by funext; simp

@[simp] lemma lid_advance (x) : lid (advance ρ x) = lid x := rfl
@[simp] lemma drum_advance (x) : drum (advance ρ x) = drum x := rfl
lemma lines_advance (x) : lines (advance ρ x) = lines x + buzz (lid x) ρ := rfl

lemma note_advance (x) :
    note a (advance ρ x) = note a x + emit a (play (lid x) (block a ρ)) := by
  rw [note, lines_advance, map_add, ← note]
  congr 1
  funext i
  change r.chop u a.1 _ = r.chop u a.1 ((∑ j, _ • block a ρ j) i)
  rw [Finset.sum_apply]; rfl

lemma flat_note {a} (h : block a ρ = 0) (x) :
    note a (advance ρ x) = note a x := by
  rw [note_advance, h, map_zero, map_zero, add_zero]

lemma buzz_thread_out (v : Cord r u) {k} (h : Outside a k) (l) :
    buzz l (thread a v) k = 0 := by
  change r.chop u k.1 (∑ c, _ • thread a v (k,c)) = 0
  simp only [thread_out _ _ h, smul_zero, Finset.sum_const_zero, map_zero]

lemma thread_static (v : Cord r u) {k} (h : Outside a k) (x) :
    lines (advance (thread a v) x) k = lines x k := by
  rw [lines_advance, Pi.add_apply, buzz_thread_out _ _ h, add_zero]

def warpFn (f : Perm (Note u a)) (x : r.Packet u) : r.Packet u :=
  kit (lid x) (write a (f (note a x)) (lines x)) (drum x)

lemma warp_cancel (f : Perm (Note u a)) (x : r.Packet u) :
    warpFn a f⁻¹ (warpFn a f x) = x := by
  refine note_ext a rfl rfl ?_ ?_
  · change listen a (write a (f⁻¹ (listen a (write a _ _))) _) = _
    rw [listen_write, listen_write]
    exact f.left_inv _
  · intro k hk
    change write a _ (write a _ _) k = _
    rw [write_out _ _ _ hk, write_out _ _ _ hk]

/-- Warp a packet's note. -/
def warp (f : Perm (Note u a)) : Perm (r.Packet u) where
  toFun := warpFn a f
  invFun := warpFn a f⁻¹
  left_inv := warp_cancel a f
  right_inv x := warp_cancel a f⁻¹ x

section
variable (f g : Perm (Note u a))

@[simp] lemma warp_lid (x) : lid (warp a f x) = lid x := rfl
@[simp] lemma warp_drum (x) : drum (warp a f x) = drum x := rfl
@[simp] lemma warp_note (x) : note a (warp a f x) = f (note a x) := listen_write ..
lemma warp_out (x) {k} (h : Outside a k) : lines (warp a f x) k = lines x k := write_out _ _ _ h

lemma warp_mul : warp a (f*g) = warp a f * warp a g := by
  apply Equiv.ext; intro x
  rw [Equiv.Perm.mul_apply]
  refine note_ext a rfl rfl (by simp) ?_
  intro k hk; rw [warp_out _ _ _ hk, warp_out _ _ _ hk, warp_out _ _ _ hk]

lemma warp_flat (h : block a ρ = 0) :
    Commute (warp a f) (advance ρ) := by
  apply Equiv.ext; intro x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  refine note_ext a rfl rfl ?_ ?_
  · rw [warp_note, flat_note _ h, flat_note _ h, warp_note]
  · intro k hk
    rw [warp_out _ _ _ hk, lines_advance, lines_advance, Pi.add_apply, Pi.add_apply,
      warp_out _ _ _ hk, warp_lid]

lemma warp_passive (h : block a ρ = 0) :
    Commute (relay 1 (warp a f)) (cellShift ρ) := by
  rw [shift_relay]
  exact relay_comm _ _ _ _ (Commute.one_left _) (warp_flat _ _ _ h)

end

end OAI.NumberTheory.RankCircuits.Crystal.Deck.Wire
