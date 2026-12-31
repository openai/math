module

public import OAI.NumberTheory.Langlands.LatticeModifications.EnamelTail
public import OAI.NumberTheory.Langlands.LatticeModifications.Aerial.Pairing

/-!
# Film tubes: a single generic coupon
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Aerial

open CategoryTheory.Langlands

open scoped Ac Topology
open Filter Depths

universe u

variable {I : Type u} {U : UFrame I} [Serre.Available.{u}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)]
  [GenericKit.{0}] [∀ i, LengthComplete (C i)] [∀ i, LocalCore (C i)]
  (X : Aerial C) (v : Viewport U)

abbrev Tops := ∀ i, Sb (gen (C i) (X.bundle i))

def pipe (h : ℝ) (S : X.Tops) : X.Frames v :=
  fun i => genTail (v.W i) (v.width i * h) (S i)

omit [Serre.Available.{u}] in
lemma pipe_rated {S : X.Tops} {r} (hr : ∀ᶠ i in U.f, rk (S i) ≤ X.unit i * r)
    {h} (hh : 0 ≤ h) {s} (hs : s ≤ h) :
    X.Rated v h r (X.pipe v s S) := by
  filter_upwards [hr, v.wide h] with i hi hw
  exact (tail_atRate (mul_nonneg (v.width_pos i).le hh) hw
    (mul_le_mul_of_nonneg_left hs (v.width_pos i).le) (S i)).mono le_rfl hi

variable {X v}

lemma pipe_film {S : X.Tops} {h} (hh : 0 ≤ h) {s} (hs : s ≤ h)
    {a} (ha : (X.sound v).Shows (X.pipe v s S) a) :
    ∃ r, X.Rated v h r (X.pipe v s S) := by
  rcases le_or_gt s 0 with hs₀ | hs₀
  · have e : X.pipe v s S = ⊥ :=
      funext fun i => genTail_nonpos _ (mul_nonpos_of_nonneg_of_nonpos (v.width_pos i).le hs₀) (S i)
    rw [e]
    exact ⟨0, .bot⟩
  · refine ⟨(rk a + 1) / s, pipe_rated _ _ ?_ hh hs⟩
    filter_upwards [ha.tendsto.eventually (ge_mem_nhds (lt_add_one (rk a))), v.wide s]
      with i hi hw
    change rk (genTail _ _ (S i)) / (v.width i * X.unit i) ≤ _ at hi
    rw [rk_genTail_of_le hw, max_eq_left (mul_nonneg (v.width_pos i).le hs₀.le),
        div_le_iff₀ (mul_pos (v.width_pos i) (X.unit_pos i))] at hi
    rw [← mul_div_assoc, le_div_iff₀ hs₀]
    apply le_of_mul_le_mul_left _ (v.width_pos i)
    convert hi using 1 <;> ring

lemma film_of_pipe {S : X.Tops} {h} (hh : 0 ≤ h) {s} (hs : s ≤ h)
    {a} (ha : (X.sound v).Shows (X.pipe v s S) a) :
    X.Film v h a := by
  obtain ⟨r, hr⟩ := pipe_film hh hs ha
  exact ⟨r, _, ha, hr⟩

variable [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))] {Y Z : Aerial C}

def Pairing.top (e : Pairing X Y Z) (S : X.Tops) (T : Y.Tops) : Z.Tops :=
  fun i => ((gen (C i)).iso (e.iso i)).sub
    ((S i).tensor (Y := gen (C i) (Y.bundle i)) (T i))

lemma Pairing.cross_pipe (e : Pairing X Y Z) {S : X.Tops} {T : Y.Tops}
    {h r s} (hh : 0 ≤ h) (hr : r ≤ h) (hs : s ≤ h)
    {a b} (ha : (X.sound v).Shows (X.pipe v r S) a) (hb : (Y.sound v).Shows (Y.pipe v s T) b) :
    (Z.sound v).Shows (Z.pipe v (r+s-h) (e.top S T)) (e.cross v h a b) := by
  obtain ⟨_, hx⟩ := pipe_film hh hr ha
  obtain ⟨_, hy⟩ := pipe_film hh hs hb
  refine (e.shows_raw hx hy ha hb).congr ?_
  filter_upwards [v.wide h] with i hw
  have h₀ := (v.width_pos i).le
  unfold Pairing.raw pipe
  rw [enamel_tail _ (mul_nonneg h₀ hh) hw
    (mul_le_mul_of_nonneg_left hr h₀) (mul_le_mul_of_nonneg_left hs h₀), mul_sub, mul_add]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Aerial
