module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Repair.Heat
import OAI.NumberTheory.Langlands.Probe.MeshTail
import OAI.NumberTheory.Langlands.PriceCost
import OAI.NumberTheory.Langlands.Tail

/-!
# Budget for mesh repair

Combine the comparison ladder and its vertex costs with tail reflection
through far boxes.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Repair

open _root_.CategoryTheory DG Probe

set_option backward.isDefEq.lazyProjDelta false

section

variable {C : TriCat.{0}} (P : Price C) {X Y : C} {δ k : ℝ}

private lemma self_match : MeshMatch P P (𝟭 _) 0.001 where
  exact := fun _ _ _ _ _ h => h
  charge _ := rfl
  sends := ⟨fun _ _ h _ a => h (by linarith), fun _ _ h => P.low_mono h (by linarith)⟩
  cost X := by simpa [two_mul] using P.mass_nonneg X
  recover X := by simpa [two_mul] using P.mass_nonneg X

private def extra (k : ℝ) := tailConst 0.01 * (k + 1)
private lemma extra_pos (h : 0 < k) : 0 < extra k :=
  mul_pos (tailConst_pos (by norm_num)) (by linarith)

private lemma low (p : ℝ) (f : X ⟶ Y) (c : P.cost f ≤ k * δ)
    (h : P.mass (P.lower p Y) ≤ δ) :
    P.mass (P.lower (p - 0.01) X) ≤ extra k * δ := by
  obtain ⟨Z, _, t⟩ := C.fiber f
  rw [extra, mul_assoc, add_mul, one_mul]
  refine (P.mass_lower_triangle _ (by norm_num : (0:ℝ)<0.01) t.ext).trans ?_
  rw [sub_add_cancel]
  rw [P.cost_eq' t] at c
  exact mul_le_mul_of_nonneg_left (add_le_add ((P.mass_lower_le ..).trans c) h)
    (tailConst_pos (by norm_num)).le

private lemma high (p : ℝ) (f : X ⟶ Y) (c : P.cost f ≤ k * δ)
    (h : P.mass (P.upper p Y) ≤ δ) :
    P.mass (P.upper (p + 0.01) X) ≤ extra k * δ := by
  obtain ⟨Z, _, t⟩ := C.fiber f
  rw [extra, mul_assoc, add_mul, one_mul]
  refine (P.mass_upper_triangle _ (by norm_num : (0:ℝ)<0.01) t.ext).trans ?_
  rw [add_sub_cancel_right]
  rw [P.cost_eq' t] at c
  exact mul_le_mul_of_nonneg_left (add_le_add ((P.mass_upper_le ..).trans c) h)
    (tailConst_pos (by norm_num)).le

end

variable {d : Unit → ℕ} {L m R : Unit → ℤ}
variable {z : Unit → ℂ} {cost : ℝ → ℝ} {r δ φ : ℝ}

section

variable {A : DGCat.{0}} [Stable A] {P : Price A.triCat} {p : Price (cat ℤ d A).triCat}
  {F : Raw d A} {G J : Diag (shape ℤ d) A} {g : Trace L G F}
  (mesh : MeshAccuracy d (tests ℤ d A) P p z 0.001 cost)
  (q : Quiet L R P F φ δ) (hd : 0 ≤ δ)
  (cheap : ∀ x (hx : L ≤ x), x () ≤ R () + d () →
    P.cost (cornerMap g x hx) ≤ heat d L R * δ)

private lemma past (mr : m ≤ R) {x} (hx : x ∈ box d m) : x () ≤ R () + d () :=
  (hx ()).2.trans (add_le_add_left (mr ()) _)

include mesh hd cheap

private lemma arrow (lm : L ≤ m) (mr : m ≤ R) (near : Near z m r)
    {f : G ⟶ J} (t : Tracks g lm f) :
    p.cost f ≤ cost r * heat d L R * δ := by
  obtain ⟨X, _, tri⟩ := (cat ℤ d A).triCat.cone f
  rw [p.cost_eq tri, mul_assoc]
  refine mesh.recover_mass near X (mul_nonneg (heat_pos ..).le hd) fun x hx => ?_
  obtain ⟨b, hb, e⟩ := t x hx
  have h : P.cost (atV f (corner d x)) = P.mass ((tests ℤ d A x).obj X) :=
    P.cost_eq (eval_exact ℤ d A x tri)
  rw [← h, ← P.cost_comp_iso _ b, e]
  exact cheap _ _ (past mr hx)

include q

private lemma tails [BoxedAPI] (lr : L ≤ R)
    (nl : Near z L r) (nr : Near z R r)
    (left : left d z (realInt L) ≤ 0.002) (right : right d z (realInt R) ≤ 0.002) :
    p.mass (p.lower (φ - 0.10) G) ≤ 2 * 0.001⁻¹ * cost r * extra (heat d L R) * δ ∧
    p.mass (p.upper (φ + 0.10) G) ≤ 2 * 0.001⁻¹ * cost r * extra (heat d L R) * δ := by
  have he := mul_nonneg (extra_pos (heat_pos d L R)).le hd
  rw [mul_assoc _ (extra _)]
  constructor
  · refine (p.monotone_mass_lower G ?_).trans
      (mesh.lower (BoxedAPI.boxed d A) (self_match p) (by norm_num) (by norm_num) nl
        (p := φ - 0.08 - 0.01) he
        (fun x hx => low P _ (cornerMap g _ (base_le hx))
          (cheap _ _ (past lr hx)) (q.low x hx)))
    linarith
  · refine (p.antitone_mass_upper G ?_).trans
      (mesh.upper (BoxedAPI.boxed d A) (self_match p) (by norm_num) (by norm_num) nr
        (p := φ + 0.08 + 0.01) he
        (fun x hx => high P _ (cornerMap g _ (lr.trans (base_le hx)))
          (cheap _ _ (past le_rfl hx)) (q.high x hx)))
    linarith

end

private lemma near3 (z : Unit → ℂ) (L m R : Unit → ℤ) :
    ∃ r, Near z L r ∧ Near z m r ∧ Near z R r := by
  let k (x : Unit → ℤ) := max |(z ()).re + x ()| (z ()).im
  have ok {x r} (h : k x ≤ r) : Near z x r := fun | () => max_le_iff.mp h
  exact ⟨max (k L) (max (k m) (k R)), ok (le_max_left ..),
    ok ((le_max_left ..).trans (le_max_right ..)),
    ok ((le_max_right ..).trans (le_max_right ..))⟩

public lemma meshTheorem [SubLine.BoxAPI.{0}] [BoxedAPI]
    (lift : ∀ d L (A : DGCat.{0}) [Stable A], (cells d L A).Full) :
    DefectMeshTheorem where
  budget {d L m R z} cost lm mr left right := by
    obtain ⟨r, nl, nm, nr⟩ := near3 z L m R
    let B := cost r * heat d L R
    let T := 2 * 0.001⁻¹ * cost r * extra (heat d L R)
    let C := max (max B T) 1
    have bc : B ≤ C := (le_max_left ..).trans (le_max_left ..)
    have tc : T ≤ C := (le_max_right ..).trans (le_max_left ..)
    refine ⟨C, zero_lt_one.trans_le (le_max_right ..), ?_⟩
    intro A _ P p mesh H H' h F φ δ hh q
    have hL : L ∈ box d L := fun i => ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩
    have hd : 0 ≤ δ := (P.mass_nonneg _).trans (q.low L hL)
    have lr := lm.trans mr
    obtain ⟨G, M, J, i, j, k, l, g, fac, iso, f, f'⟩ := ladder lm lr hh
    have cheap := trace_cost (lift d L A) hd q g iso
    obtain ⟨lo, hi⟩ := tails mesh q hd cheap lr nl nr left right
    have b := mul_le_mul_of_nonneg_right bc hd
    have t := mul_le_mul_of_nonneg_right tc hd
    refine ⟨G, M, J, i, j, k, l, fac,
      (arrow mesh hd cheap lm mr nm f).trans b,
      (arrow mesh hd cheap lr le_rfl nr f').trans b,
      lo.trans t, hi.trans t, fun x hx => ?_⟩
    obtain ⟨a, ha, _⟩ := f x hx
    exact ⟨asIso a⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Repair
