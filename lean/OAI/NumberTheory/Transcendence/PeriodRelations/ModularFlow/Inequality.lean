module

public import OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow.Boundary
public import OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.Protocol

/-!
# The box kernel; proof of modular inequality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow

open Tensor Tensor.Flat TensorCost
open scoped Classical RealInnerProductSpace

section

variable {X I B : Type}
  [Fintype X] [AddCommGroup X] [Fintype I] [DecidableEq I] [Nonempty I] [Fintype B] [Nonempty B]

/-- Compose a separated kernel with the boundary protocol. -/
theorem protocol {L : Layout Plane X} {Y : X → ℂ} {w ε : ℝ}
    (pos : I → Plane → Plane) (iso : ∀ i, Isometry (pos i))
    (j : (I → X) × B → ℂ)
    {N : Layout Plane B} {P : B → ℂ}
    (free : ((Layout.pi fun i => L.map (pos i)).prod N).Pure j)
    (bin : ∀ p, j p = 0 ∨ j p = 1)
    (sep : ∀ x x' b, j (x, b) ≠ 0 → j (x', b) ≠ 0 → (∀ i, Y (x i - x' i) ≠ 0) → x = x')
    (send : ∀ b, ∑ x, tpi (fun _ => Y) x * j (x, b) = P b)
    (h : Cash N P (Fintype.card I * (w - ε)) (ε * Fintype.card I) (ε * Fintype.card I)) :
    Nonempty (Protocol L Y w ε) := by
  obtain ⟨A, val, m, ready, int, paid, deliver, mass⟩ := h
  let k := fun z : (I → X) × A.X => ∑ b, j (z.1, b) * m (b, z.2)

  refine ⟨{
    I := I
    pos := pos
    place := iso
    A := A
    val := val
    ready := ready
    k := k
    int := ?_
    paid := ?_
    send := ?_
    B := B
    j := j
    binary := bin
    sep := sep _ _ _
    m := m
    factor := fun _ _ => rfl
    small := mass }⟩
  · intro p
    have ji q : j q ∈ Reso.ints := by rcases bin q with e|e <;> simp [e]
    have hk : k p ∈ Reso.ints :=
      Subring.sum_mem _ fun _ _ => mul_mem (ji _) (int _)
    obtain ⟨z, hz⟩ := hk
    exact ⟨z, hz.symm⟩
  · let R := Layout.pi fun i => L.map (pos i)
    let M := (R.prod A.L).prod N
    have q : M.Local (R.prod N) (fun z => (z.1.1, z.2)) :=
      fun _ _ _ e => ⟨e.1.1, e.2⟩
    have r : M.Local (N.prod A.L) (fun z => (z.2, z.1.2)) :=
      fun _ _ _ e => ⟨e.2, e.1.2⟩
    exact flatTest_iff.mpr fun v hv =>
      (((Cost.pure (free.pull q)).mul ((flatTest_iff.mp paid v hv).pull r)).contract).mono (zero_add _).le
  · intro y
    simp only [k, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, send]
    exact deliver y

end

def gate (p : Prop) : ℂ := if p then 1 else 0

lemma gate_and (p q : Prop) : gate p * gate q = gate (p ∧ q) := by
  by_cases hp : p <;> simp [gate, hp]

lemma gate_all {I : Type} [Fintype I] (p : I → Prop) :
    ∏ i, gate (p i) = gate (∀ i, p i) := by
  by_cases h : ∀ i, p i
  · simp [gate, h]
  rw [show gate (∀ i, p i) = 0 from ite_eq_right h]
  obtain ⟨i, hi⟩ := not_forall.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

lemma gate_pure {X I : Type} [Fintype I] {L : Layout Plane X} {p : I → X → Prop}
    (h : ∀ i, L.Pure (fun x => gate (p i x))) :
    L.Pure (fun x => gate (∀ i, p i x)) :=
  (Layout.pure_prod (s := Finset.univ) (fun i _ => h i)).congr fun _ => gate_all _

namespace Tile

variable (T : Tile) (R n : ℕ)

abbrev Slots := Slice n × T.Grid R
abbrev Input := T.Slots R n → T.X

lemma size : (Fintype.card (T.Slots R n) : ℝ) = T.volume R n := by
  simp [Slots, Slice, volume, vol]

def place (i : T.Slots R n) (x : Plane) := loc T.site i.2 + x

def board : Layout Plane (T.Input R n × T.Boundary R n) :=
  (Layout.pi fun i => T.layout.map (T.place R n i)).prod (T.start R n).L

def localWord (x : T.Input R n) (s : Slice n) (z : T.Grid R) := x (s, z)
def read (b : T.Boundary R n) (s : Slice n) : T.Rim R :=
  fun f => b (f, T.best 0) s

def agrees (b : T.Boundary R n) : Prop :=
  ∀ i : T.Leg R, b i = b (i.1, T.best 0)

def test (x : T.Input R n) (b : T.Boundary R n) : Prop :=
  T.agrees R n b ∧ ∀ s, ok (T.localWord R n x s) (T.read R n b s)

def box (p : T.Input R n × T.Boundary R n) := gate (T.test R n p.1 p.2)

lemma b_read (i : T.Leg R) :
    (T.board R n).At (T.face R i.1) (fun p => p.2 i) :=
  fun _ _ e => e.2 i rfl

lemma sees (s : Slice n) (y : T.Outer R) :
    (T.board R n).At (loc T.site y)
      (fun p => patch (T.localWord R n p.1 s) (T.read R n p.2 s) y) := by
  intro p q e
  funext i
  dsimp only
  by_cases hit : y ∈ Set.range (step i)
  · obtain ⟨z, rfl⟩ := hit
    rw [patch_hit, patch_hit]
    exact e.1 (s, z) (T.site i) (loc_step ..).symm i rfl
  let f : T.Face R := ⟨i, y, hit⟩

  rw [patch, patch, dite_eq_right hit, dite_eq_right hit]
  exact congrFun (T.b_read R n (f, T.best 0) p q e) s

lemma free : (T.board R n).Pure (T.box R n) := by
  have a : (T.board R n).Pure (fun p => gate (T.agrees R n p.2)) := by
    unfold agrees
    apply gate_pure
    intro i
    apply Layout.At.pure (s := T.face R i.1)
    intro p q e
    dsimp only
    exact congrArg₂ (fun x y => gate (x = y)) (T.b_read R n i p q e)
      (T.b_read R n (i.1, T.best 0) p q e)
  have b : (T.board R n).Pure (fun p =>
      gate (∀ s, ok (T.localWord R n p.1 s) (T.read R n p.2 s))) := by
    apply gate_pure
    intro s
    unfold ok
    apply gate_pure
    intro y
    apply Layout.At.pure (s := loc T.site y)
    intro p q e
    dsimp only
    exact congrArg (fun x => gate (T.syn x = 0)) (T.sees R n s y p q e)
  exact (a.mul b).congr fun _ => gate_and ..

lemma test_sep {x x' b} (h : T.test R n x b) (h' : T.test R n x' b)
    (diff : ∀ i, T.word (x i - x' i)) : x = x' :=
  funext fun i => congrFun (sep (h.2 i.1) (h'.2 i.1) (fun z => diff (i.1, z))) i.2

def valid (x : T.Input R n) (b : T.Boundary R n) :=
  (∀ i, T.word (x i)) ∧ T.test R n x b

lemma valid_unique {x x' b} (h : T.valid R n x b) (h' : T.valid R n x' b) :
    x = x' :=
  T.test_sep R n h.2 h'.2 fun i => (T.word_iff _).mpr
    (sub_mem ((T.word_iff _).mp (h.1 i)) ((T.word_iff _).mp (h'.1 i)))

lemma valid_exists (b) :
    b ∈ Set.range (T.report R n) ↔ ∃ x, T.valid R n x b := by
  constructor
  · rintro ⟨z, rfl⟩
    choose x hx ho using fun s => (z s).prop
    exact ⟨fun i => x i.1 i.2, fun _ => hx _ _, fun _ => rfl, ho⟩
  · rintro ⟨x, hx, ha, ho⟩
    refine ⟨fun s => ⟨T.read R n b s, T.localWord R n x s, fun _ => hx _, ho s⟩, ?_⟩
    exact funext (fun i => (ha i).symm)

lemma box_nonzero (p) : T.box R n p ≠ 0 ↔ T.test R n p.1 p.2 := by simp [box, gate]

lemma box_send (b) :
    ∑ x, tpi (fun _ => T.Y) x * T.box R n (x, b) = T.copied R n b := by
  have e x : tpi (fun _ => T.Y) x * T.box R n (x, b) = gate (T.valid R n x b) := by
    change (∏ i, gate (T.word (x i))) * gate (T.test R n x b) = _
    rw [gate_all, gate_and, valid]
  simp_rw [e]
  rw [copied]
  split
  next h =>
    obtain ⟨x, hx⟩ := (T.valid_exists R n b).mp h
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
    · exact ite_eq_left hx
    · exact fun y _ ne => ite_eq_right (fun hy => ne (T.valid_unique R n hy hx))
  next h =>
    exact Finset.sum_eq_zero fun x _ => ite_eq_right (fun hx => h ((T.valid_exists ..).mpr ⟨x, hx⟩))

open MixedTate.Obstruction.Relay

theorem success (relay : Principle) {ε : ℝ} (he : 0 < ε) :
    Nonempty (Protocol T.layout T.Y T.w ε) := by
  obtain ⟨r, m, hr, hm, c⟩ := T.cash relay he
  rw [← T.size] at c
  let : NeZero r := ⟨by omega⟩
  let : NeZero m := ⟨by omega⟩
  refine protocol (T.place r m) (fun _ => isometry_add_left _)
    (T.box r m) (T.free r m) ?_ ?_ (T.box_send r m) c

  · intro p; unfold box gate; split <;> simp
  · intro x y b h k d
    exact T.test_sep r m ((T.box_nonzero r m (x, b)).mp h) ((T.box_nonzero r m (y, b)).mp k)
      (fun i => by simpa [Y] using d i)

lemma supp : T.layout.supp ⊆ T.sites :=
  (Layout.supp_pi _).trans <| Set.iUnion_subset fun i =>
    (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr
      (Finset.mem_image_of_mem T.site (Finset.mem_univ i)))

lemma shift : Spin.Shift T.layout where
  translate a _ _ _ e i h := congrArg (· + a i) (e i h)

end Tile

open Cap

/-- Paper 7, prop:T-modular, and consequence for mod-two. -/
theorem ModularLaw.assemblyStep (sound : Sound) (relay : MixedTate.Obstruction.Relay.Principle) :
    ModularLaw where
  modular T := sound T.layout T.sites T.Y T.w T.shift T.supp T.encode.range
    (fun x => by by_cases h : x ∈ T.encode.range <;> simp [Tile.Y, T.word_iff, h]) (fun _ => T.success relay)
  generic := ModularFlow.generic
  integrable := Tile.weight_int
  width S h := by
    have i := support_int S
    have e := width_integral S
    rw [← Sweep.formula] at e
    simp only [support, dite_eq_left h] at i e
    exact ⟨i, e⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow
