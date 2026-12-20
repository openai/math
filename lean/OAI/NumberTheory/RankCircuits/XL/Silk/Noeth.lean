module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Fg

/-! # Noetherian modules -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K L M N I J P Q m : Span F} {x y z : F}

def ACC (R M : Span F) : Prop :=
  ∀ f : ℕ → Span F, Monotone f →
    (∀ n, Over R (f n)) → (∀ n, f n ≤ M) → ∃ n, f (n+1) ≤ f n

lemma ACC.maximal (h : ACC R M) {p : Span F → Prop}
    (sub : ∀ ⦃N⦄, p N → Over R N ∧ N ≤ M) (ne : ∃ N, p N) :
    ∃ N, p N ∧ ∀ ⦃L⦄, p L → N ≤ L → L ≤ N := by
  by_contra! bad
  have s (x : Subtype p) : ∃ y : Subtype p, x.val ≤ y.val ∧ ¬y.val ≤ x.val := by
    obtain ⟨y,hy,g⟩ := bad x.val x.prop
    exact ⟨⟨y,hy⟩,g⟩
  choose f a b using s
  obtain ⟨x,hx⟩ := ne
  let t : ℕ → Subtype p := Nat.rec ⟨x,hx⟩ (fun _ => f)
  obtain ⟨n,g⟩ := h (fun n => (t n).val) (monotone_nat_of_le_succ fun n => a (t n))
    (fun n => (sub (t n).prop).1) (fun n => (sub (t n).prop).2)
  exact b _ g

lemma noeth_of_acc (r : Box R) (o : Over R M) (h : ACC R M) : Noeth R M := by
  refine ⟨o, fun N n le => ?_⟩
  obtain ⟨L,⟨g,v⟩,max⟩ := h.maximal (p := fun L => FG R L ∧ L ≤ N)
    (fun _ ⟨g,v⟩ => ⟨g.over r, v.trans le⟩)
    ⟨0, FG.zero _, bot_le⟩
  have e : N ≤ L := by
    intro x hx
    silk [max ⟨g.add (FG.atom R x), by silk⟩ (by silk)]
  rwa [le_antisymm e v]

namespace Noeth

lemma fg (h : Noeth R M) : FG R M := h.small h.over le_rfl

lemma sub (h : Noeth R M) (n : Over R N) (le : N ≤ M) : Noeth R N :=
  ⟨n, fun _ o w => h.small o (w.trans le)⟩

lemma directed (h : Noeth R M) (r : Box R) {ι : Sort*} [Nonempty ι] {f : ι → Span F}
    (d : Directed (· ≤ ·) f) (o : ∀ i, Over R (f i)) (le : ∀ i, f i ≤ M) :
    ∃ i, ∀ j, f j ≤ f i := by
  obtain ⟨i,g⟩ := (h.small (Over.iSup o) (iSup_le le)).compact r d o le_rfl
  exact ⟨i, iSup_le_iff.mp g⟩

lemma acc (h : Noeth R M) (r : Box R) : ACC R M := by
  intro f m o le
  obtain ⟨i,g⟩ := h.directed r m.directed_le o le
  exact ⟨i,g _⟩

lemma zero (R : Span F) : Noeth R 0 :=
  ⟨by silk, fun _ _ le => by rw [le_bot_iff.mp le]; exact FG.zero R⟩

/-- Extension principle from two noetherian pieces.
`L ⊓ N` is the first piece; `L / (L ⊓ N)` (quotient) only needs to be a
subquotient of `M`. -/
lemma joint (h : Noeth R M) (r : Box R) (o : Over R L) (n : Over R N)
    (glue : Noeth R (L ⊓ N)) (le : L ≤ N + M) :
    Noeth R L := by
  refine noeth_of_acc r o ?_
  intro f u b v
  have d : Monotone (fun i => f i ⊓ N) := fun _ _ q => by silk [u q]
  have e : Monotone (fun i => (N + f i) ⊓ M) := fun _ _ q => by silk [u q]
  obtain ⟨i,a⟩ := glue.directed r d.directed_le
    (fun k => by silk [b k]) (fun k => by silk [v k])
  obtain ⟨j,c⟩ := h.directed r e.directed_le
    (fun k => by silk [b k]) (fun _ => inf_le_right)
  let k := i ⊔ j
  have cap : f (k+1) ⊓ N ≤ f k ⊓ N := (a _).trans (d le_sup_left)
  have cup : (N + f (k+1)) ⊓ M ≤ (N + f k) ⊓ M := (c _).trans (e le_sup_right)
  have up := u (Nat.le_succ k)
  have mid : N + f k = N + f (k+1) :=
    eq_of_le_of_inf_le_of_sup_le (by silk) cup (by silk [v (k+1)])
  exact ⟨k, (eq_of_le_of_inf_le_of_sup_le up cap (by silk)).ge⟩

lemma weave (h : Noeth R M) (r : Box R) (o : Over R L) (n : Over R N)
    (le : L ≤ N + M) (disj : L ⊓ N ≤ 0) : Noeth R L :=
  h.joint r o n ((zero R).sub (by silk) disj) le

lemma add (h : Noeth R M) (g : Noeth R N) (r : Box R) : Noeth R (M + N) :=
  g.joint r (by silk) h.over (h.sub (by silk) inf_le_right) le_rfl

lemma enlarge (h : Noeth R M) (r : Box R) (s : Box S) (le : R ≤ S)
    (e : Over S M) : Noeth S M :=
  ⟨e, fun _ o v => (h.small (by silk) v).enlarge r s le o⟩

lemma mul_atom (h : Noeth R M) (x : F) : Noeth R (M * ⌜x⌝) := by
  by_cases nx : x = 0
  · rw [nx,atom_zero,mul_zero]
    exact zero R
  refine ⟨by silk, fun N _ _ => ?_⟩
  have g : FG R (N * ⌜x⁻¹⌝) := h.small (by silk) (by silk)
  rw [show N = N * ⌜x⁻¹⌝ * ⌜x⌝ by silk]
  exact g.mul_atom x

lemma mul_via (h : Noeth R (M * S)) (g : FG S N) (r : Box R) : Noeth R (M * N) := by
  refine FG.induction (p := fun N => Noeth R (M * N)) ?_ ?_ g
  · rw [mul_zero]; exact zero _
  · intro L _ k x
    rw [mul_add, ← mul_assoc]
    exact add (h.mul_atom _) k r

lemma trans (h : Noeth R S) (g : FG S M) (r : Box R) : Noeth R M := by
  rw [← one_mul M]
  exact mul_via (by simpa) g r

lemma mul (h : Noeth R M) (g : FG R N) (r : Box R) : Noeth R (M * N) :=
  mul_via (by rwa [show M * R = M by silk]) g r

lemma ring_of_nonzero (h : Noeth R M) (r : Box R) (ne : M ≠ 0) : Noeth R R := by
  obtain ⟨x,hx,nx⟩ := SetLike.not_le_iff_exists.mp (by silk : ¬M ≤ 0)
  exact (h.mul_atom x⁻¹).sub r.over (by silk)

lemma den {s : Set F} (h : Noeth R M) (d : Denom R s) :
    Noeth (den R s) (den M s) := by
  refine ⟨d.over h.over, fun N n le => ?_⟩
  rw [← d.contract h.over n le]
  exact (h.small (by silk [d.le_den (M := R)]) inf_le_left).den d

lemma loc (h : Noeth R M) (p : PrimeAt R P) :
    Noeth (loc R P) (loc R P * M) := by
  rw [p.loc_mul_eq_den h.over]
  exact h.den p.surround

lemma loc_self (h : Noeth R R) (p : PrimeAt R P) :
    Noeth (Silk.loc R P) (Silk.loc R P) :=
  h.den p.surround

lemma of_fg (h : Noeth R R) (r : Box R) (g : FG R M) : Noeth R M := h.trans g r

end Noeth

end OAI.NumberTheory.RankCircuits.XL.Silk
