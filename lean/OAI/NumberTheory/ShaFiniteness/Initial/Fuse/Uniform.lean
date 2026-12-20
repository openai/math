module

public import OAI.NumberTheory.ShaFiniteness.Initial.Fuse.Shell
public import OAI.NumberTheory.ShaFiniteness.Initial.Fuse.Period

/-!
Exactness when summed picture lengths obey the natural upper bound.
-/

public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Square
open Filter Topology OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits
open Stage Stage.Obj Tower WC WC.Bundle

variable {D : Script} {S : Square D} [TapeTheory]
variable {s : S.menu} {X Y : S.tape.Cut} {f : D.R}
variable {d w w' r : ℝ} {u : FinPlace D.K}

namespace Show

variable (h : S.Show)
variable {t z : ℝ}

omit [TapeTheory] in
/-- Sum of expected branch lengths. -/
private theorem tariff (D : Script) (w m : ℝ) :
    (∑ _ : D.Br, w * (m / D.g)) = w * m := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, D.card_br]
  field_simp [D.g_pos.ne']

private theorem total (hx : S.tape.Small X) (l : List S.menu) :
    (∑ σ, (l.map (fun s => len ((S.slot s).branch σ (S.pic s X)))).sum) =
      (l.map (fun s => len (S.pic s X))).sum := by
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    rw [← (S.split_pic s hx.adm).len, ih]

section
variable (hx : S.tape.Small X) (hy : S.tape.Small Y)
variable (bound : ∀ s, len (S.pic s X) + len (S.pic s Y) ≤ s.val.width * (len X + len Y))
include h hx hy bound

private theorem exact_price (hu : D.Separates u) (ht : 0 < t) (σ) :
    Menu.Exact t (fun s => len ((S.slot s).branch σ (S.pic s X)))
      (len X / D.g) (Real.log u.1.val) := by
  intro x l hl
  have width := hl.width
  rw [add_sub_cancel_left] at width
  rw [Menu.Path, Real.exp_add, Real.exp_log (by exact_mod_cast u.1.prop.pos)] at hl
  let w := t * Real.log u.1.val
  have low {Z} (hz : S.tape.Small Z) (τ) (_ : τ ∈ Finset.univ) :
      w * (len Z / D.g) ≤ (l.map (fun s => len ((S.slot s).branch τ (S.pic s Z)))).sum :=
    h.period hu τ (Real.exp_pos x) ht hl hz
  symm
  refine (Finset.sum_eq_sum_iff_of_le (low hx)).mp
    (le_antisymm (Finset.sum_le_sum (low hx)) ?_) σ (Finset.mem_univ _)
  have k := Finset.sum_le_sum (low hy)
  rw [tariff, total hx]
  rw [tariff, total hy] at k
  apply le_of_add_le_add_right (a := w * len Y)
  refine (add_le_add le_rfl k).trans ?_
  change _ = w at width
  rw [← List.sum_map_add, ← mul_add, ← width, ← List.sum_map_mul_right]
  exact List.sum_le_sum (fun s _ => bound s)

private theorem uniform (s σ) :
    len ((S.slot s).branch σ (S.pic s X)) = s.val.width * (len X / D.g) := by
  refine Menu.lock h.all s (fun s => len ((S.slot s).branch σ (S.pic s X)))
    (fun _ => Cut.len_nonneg _) ?_ _ ?_
  · intro s
    exact (len_mono le_top).trans_eq ((Obj.len_top _).trans (S.slot_vol s))
  · intro n
    obtain ⟨u, hu, hn⟩ := D.exists_separates n
    exact ⟨u.1, hn, h.exact_price hx hy bound hu s.val.t_pos σ⟩

private theorem len_pic_pair (s) :
    len (S.pic s X) = s.val.width * len X := by
  rw [(S.split_pic s hx.adm).len, ← tariff D]
  exact Finset.sum_congr rfl (fun σ _ => h.uniform hx hy bound s σ)

theorem frugal_pair : S.Frugal S.tape X ∧ S.Frugal S.tape Y := by
  refine ⟨⟨hx, fun s => (h.len_pic_pair hx hy bound s).le⟩,
    hy, fun s => (h.len_pic_pair hy hx ?_ s).le⟩
  intro z
  rw [add_comm, add_comm (len Y)]
  exact bound z

end

private theorem twice (hx : S.Frugal S.tape X) (s) :
    len (S.pic s X) + len (S.pic s X) ≤ s.val.width * (len X + len X) := by
  rw [mul_add]
  exact add_le_add (hx.2 s) (hx.2 s)

include h

theorem len_branch (hx : S.Frugal S.tape X) (s σ) :
    len ((S.slot s).branch σ (S.pic s X)) = s.val.width * (len X / D.g) :=
  h.uniform hx.1 hx.1 (twice hx) s σ

theorem len_pic (hx : S.Frugal S.tape X) (s) :
    len (S.pic s X) = s.val.width * len X :=
  h.len_pic_pair hx.1 hx.1 (twice hx) s

end Show
end OAI.NumberTheory.ShaFiniteness.Square
