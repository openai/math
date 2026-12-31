module

public import OAI.NumberTheory.Langlands.Obs
import OAI.NumberTheory.Langlands.Tail
import OAI.NumberTheory.Langlands.AI.AIRank
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Controlling an outgoing probe rank

This is `pair:outgoing`. Let `r` be observation on the left box (including
the repetitions budgeted in `Screen.Model.box`). Then

    rank μf ≤ rank r(f) + cost of box observations of the
                         source in positive cohomological degrees.

We only need the case where these observations vanish beyond a
prescribed range.

First cut away high phases of the target. Consider two cuts of the
fiber: one in the original category, one in the projection. The first
cuts by phase. It gives a factorization bounding the rank. The second
cuts by box degree. It gives a cost estimate in the projection. To
compare the factorizations there, use a triangle and a tail inequality
(as in the text). Only bare observations and phase bounds are needed;
in particular we shortcut the box-heart/image and pushout argument.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open _root_.CategoryTheory

variable {C : TriCat.{0}} {E : Ac.{0}} [Abel E] [Measured E]
  {s : Format} {R : Screen s C E} {P : Price C}


section

variable {r : AF C.ac E} {K A T L B : C} {N : ℕ}

-- Numerical estimate on the second factorization.
private theorem box_cost (co : r.Cohom)
    {i : K ⟶ A} {g : A ⟶ T} {v : L ⟶ T} {h : T ⟶ B}
    (t : C.tri i g) (u : C.tri v h)
    (kK : Above r 0 K) (kL : Below r (-1) L) (kB : Below r 0 B)
    (tail : ∀ j : ℤ, N < j → IsZeroA (obs r A j)) :
    total r T ≤ (len E).rk (r.onTri (g ≫ h)) +
      ∑ j ∈ Finset.range N, len E (obs r A (j+1)) := by
  have kT : Below r 0 T := co.below u.ext (kL.mono (by norm_num)) kB
  have le (j : ℤ) (hj : 0 < j) : len E (obs r T j) ≤ len E (obs r A j) := by
    obtain ⟨_, he⟩ := co.obs_epic' t.ext j (kK (j+1) (by exact_mod_cast (by omega : -(j+1) < 0)))
    exact (len E).epic_le he
  let S := (Finset.range (N+1)).image (fun (j : ℕ) => (j:ℤ))
  have supp : Function.support (fun j => len E (obs r T j)) ⊆ S := by
    intro j hj
    have hn : 0 ≤ j := le_of_not_gt fun h0 =>
      hj ((len E).isZero (kT j (by exact_mod_cast neg_pos.mpr h0)))
    have hn' : j ≤ N := by
      by_contra! h0
      apply hj
      exact le_antisymm ((le j (by omega)).trans ((len E).isZero (tail _ h0)).le) ((len E).nonneg _)
    exact Finset.mem_image.mpr ⟨j.toNat, Finset.mem_range.mpr (by omega), by omega⟩
  rw [total, finsum_eq_sum_of_support_subset _ supp,
    Finset.sum_image (by intro x _ y _ h; exact Int.ofNat_inj.mp h), Finset.sum_range_succ', 
    add_comm]
  simp only [Nat.cast_add, Nat.cast_zero, Nat.cast_one, obs_zero]
  rw [AF.onTri_comp, (len E).rk_epic_seq (co.epic' t (kK 1 (by norm_num))),
    (len E).rk_monic (co.monic' u (kL.zero (by norm_num)))]
  exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => le _ (by omega))

end


-- Tail comparison in the projection.
private theorem tail_compare {K D A U V W T : C}
    {u : U ⟶ D} {v : D ⟶ V} {k : K ⟶ D} {f : D ⟶ A} {w : A ⟶ W} {g : A ⟶ T}
    (t : C.tri u v) (tw : C.tri (u ≫ f) w) (tt : C.tri (k ≫ f) g)
    (hu : P.High (-27/100) U) (hv : P.Low (-1/5) V)
    (hk : P.High (-1/5) K) (hw : P.Low (61/100) W) :
    P.mass W ≤ 10 * P.mass T := by
  obtain ⟨l, rfl⟩ := P.lift t hv hk k
  obtain ⟨J, _, tj⟩ := C.cone l
  rw [Category.assoc] at tt
  have hJ : P.High (-27/100) J :=
    P.high_ext (tj.ext.rot (C.shift_one _)) hu (P.high_shift (C.shift_one _) hk (by norm_num))
  have ext : C.ext T W (C.shift J 1) := (tj.oct_ext tw tt).rot (C.shift_one _)
  rw [show (10:ℝ) = tailConst (1/10) by norm_num [tailConst, min_def]]
  apply tailConst_bound (by norm_num) (P.mass_nonneg _)
  intro d d₀ dδ d₁
  have z := P.high_shift (q := 72/100) (C.shift_one _) hJ (by norm_num)
  calc
    _ ≤ P.tailLo (72/100) W := P.tailLo_large d₀ d₁ (P.low_mono hw (by linarith))
    _ ≤ _ := P.tailLo_triangle _ ext
    _ ≤ _ := by rw [P.tailLo_ge (P.high_ge z), add_zero]; exact P.tailLo_le ..

private theorem projection_bound (model : R.Model P)
    {U D V A W B : C} {u : U ⟶ D} {v : D ⟶ V} {f : D ⟶ A} {w : A ⟶ W} {g : A ⟶ B}
    (fib : C.tri f g) (t : C.tri u v) (tw : C.tri (u ≫ f) w)
    (hu : P.High (-27/100) U) (hv : P.Low (-1/5) V)
    (hb : P.Low (61/100) B)
    {N : ℕ} (tail : ∀ j : ℤ, N < j → IsZeroA (obs (R.view s.box) A j)) :
    16 * P.mass W ≤
      (len E).rk ((R.view s.box).onTri g) +
        ∑ j ∈ Finset.range N, len E (obs (R.view s.box) A (j+1)) := by
  have hw := P.low_ext (t.oct_ext fib tw) (P.low_mono hv (by norm_num)) hb
  have kB := (model.box_below hb).step_zero (by norm_num)
  obtain ⟨K, L, ⟨k, _, tK⟩, kK, kL⟩ := model.box_trunc D 0
  norm_num at kK kL
  have hk : P.High (-1/5) K := model.box.above kK (by norm_num)
  obtain ⟨T, _, tt⟩ := C.cone (k ≫ f)
  obtain ⟨_, _, tL, _, rfl⟩ := tK.oct fib tt
  refine le_trans ?_ (box_cost (model.cohom _) tt tL kK kL kB tail)
  linarith [tail_compare t tw tt hu hv hk hw, P.mass_nonneg W, model.box.cost T]

/-- Identify an observation with its projected counterpart, also off degree zero. -/
noncomputable def Projector.obsCompare (F : Projector R) (i : s.Label) (A : C) (j : ℤ) :
    IsoA (obs (R.view i) A j) (obs (F.screen.view i) (F.proj.obj A) j) :=
  ((F.compare i).app _).trans
    ((F.screen.view i).sampleIso (F.exact.shift A j).some)

/-- A cost-controlled factorization to a low target. -/
theorem Screen.Projects.factor (h : R.Projects P)
    {A B : C} (g : A ⟶ B) (low : P.Low (3/5) B)
    {N : ℕ} (tail : ∀ j : ℤ, N < j → IsZeroA (obs (R.view s.box) A j)) :
    ∃ (W : C) (i : A ⟶ W) (p : W ⟶ B), i ≫ p = g ∧
      4 * P.mass W ≤
      (len E).rk ((R.view s.box).onTri g) +
        ∑ j ∈ Finset.range N, len E (obs (R.view s.box) A (j+1)) := by
  obtain ⟨F, sound⟩ := h.exists_sound
  obtain ⟨D, f, fib⟩ := C.fiber g
  obtain ⟨U, V, hu, hv, u, v, t⟩ := P.exists_cut (-1/4) D
  obtain ⟨W, i, tw⟩ := C.cone (u ≫ f)
  obtain ⟨_, p, _, _, e⟩ := t.oct fib tw
  refine ⟨W, i, p, e, ?_⟩
  have tq := F.exact tw
  rw [Functor.map_comp] at tq
  calc
    _ ≤ 16 * F.price.mass (F.proj.obj W) := by linarith [sound.mass' W]
    _ ≤ _ := projection_bound (N := N) sound.model (F.exact fib) (F.exact t) tq
      (sound.above (P.high_ge hu) (by norm_num))
      (F.price.low_mono (sound.below hv) (by norm_num))
      (F.price.low_mono (sound.below low) (by norm_num))
      (fun j hj => (tail j hj).of_iso (F.obsCompare _ _ _).symm)
    _ = _ := by
      exact congrArg₂ _ ((F.compare _).rk_eq (C.packMor g)).symm
        (Finset.sum_congr rfl fun _ _ => (len E).iso (F.obsCompare _ _ _).symm)

/-- Left-box control on a probe rank, by the rank of the observation (box with
repetitions) and an error from finitely many positive cohomological degrees. -/
theorem Screen.Projects.rk_outgoing (h : R.Projects P)
    {D : Ac.{0}} [Abel D] [Measured D] {μ : AF C.ac D}
    (co : μ.Cohom)
    (bound : ∀ X, len D (μ.sample X) ≤ 4 * P.mass X)
    (high : ∀ X, P.High (3/5) X → IsZeroA (μ.sample X))
    {A B : C} (f : A ⟶ B)
    {N : ℕ} (tail : ∀ j : ℤ, N < j → IsZeroA (obs (R.view s.box) A j)) :
    (len D).rk (μ.onTri f) ≤
      (len E).rk ((R.view s.box).onTri f) +
        ∑ j ∈ Finset.range N, len E (obs (R.view s.box) A (j+1)) := by
  obtain ⟨H, L, hH, hL, _, g, t⟩ := P.exists_cut (3/5) B
  obtain ⟨W, i, p, e, k⟩ := h.factor (f ≫ g) hL tail
  calc
    _ = (len D).rk (μ.onTri (i ≫ p)) := by
      rw [e, AF.onTri_comp, (len D).rk_seq_monic _ (co.monic' t (high H hH))]
    _ ≤ len D (μ.sample W) := by
      rw [AF.onTri_comp]
      exact ((len D).rk_seq_le_left ..).trans ((len D).rk_le_tgt _)
    _ ≤ _ := bound W
    _ ≤ _ := k
    _ ≤ _ := by
      rw [AF.onTri_comp]
      exact add_le_add ((len E).rk_seq_le_left ..) le_rfl


namespace Screen.Projects

variable (h : R.Projects P)
include h

theorem cohom (i) : (R.view i).Cohom := by
  obtain ⟨F, u⟩ := h.exists_sound
  intro X Y Z f g t
  let e := (F.compare i).symm
  exact (u.model.cohom i (F.exact t)).of_iso (e.app _) (e.app _) (e.app _)
    (e.natural (C.packMor f)) (e.natural (C.packMor g))

theorem forward (i) : Forward P (R.view i) (s.depth + 1/100) (4 * s.K) := by
  obtain ⟨F, u⟩ := h.exists_sound
  constructor
  · intro X
    rw [(F.compare i).len_eq]
    exact u.observed i X
  · intro X a hx j hj
    exact ((u.model.forward i).above (u.above hx) j (by linarith)).of_iso
      (F.obsCompare i X j)
  · intro X a hx j hj
    exact ((u.model.forward i).below (u.below hx) j (by linarith)).of_iso
      (F.obsCompare i X j)

theorem tail_obs {X : C} (hx : P.Ge (-1) X) (i : s.Label) (j : ℤ)
    (hj : ((s.depth + 2 : ℕ) : ℤ) < j) : IsZeroA (obs (R.view i) X j) := by
  have ht : s.depth + 2 < (j:ℝ) := by exact_mod_cast hj
  exact (h.forward i).above hx j (by linarith)

end Screen.Projects
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
