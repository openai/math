module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Adj

/-! # Two charts -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K L M N I J P Q m : Span F} {x y z : F}

/-- Blocks of powers through degree k. -/
def band (L : Span F) (x : F) : ℕ → Span F
  | 0 => L
  | n+1 => L + ⌜x⌝ * band L x n

lemma le_band (L : Span F) (x : F) (n : ℕ) : L ≤ band L x n := by
  cases n <;> rw [band]
  silk

lemma band_succ (L : Span F) (x : F) (n : ℕ) :
    band L x (n+1) = L + ⌜x⌝ * band L x n := by rw [band]

lemma band_mono (L : Span F) (x : F) : Monotone (band L x) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => rw [band]; exact le_band ..
  | succ n ih =>
    silk [band_succ L x n, band_succ L x (n+1)]

lemma band_le_adj (L : Span F) (x : F) (n : ℕ) : band L x n ≤ adj L x := by
  induction n with
  | zero => rw [band]; exact le_adj ..
  | succ n ih => rw [band]; silk [adj_step L x]

lemma iSup_band (L : Span F) (x : F) : (⨆ n, band L x n) = adj L x := by
  refine le_antisymm (iSup_le (band_le_adj L x)) (adj_le_of_shift ?_
    ((le_band _ _ 0).trans (le_iSup _ _)))
  rw [Span.mul_iSup]
  refine iSup_le fun n => le_iSup_of_le (n+1) ?_
  rw [band]; silk

lemma FG.band (h : FG R L) (x : F) (n : ℕ) : FG R (band L x n) := by
  induction n with
  | zero => rw [Silk.band]; exact h
  | succ n ih =>
    rw [Silk.band,mul_comm]
    exact h.add (ih.mul_atom _)

lemma Over.band (h : Over R L) (x : F) (n : ℕ) : Over R (band L x n) := by
  induction n with
  | zero => rw [Silk.band]; exact h
  | succ n ih => rw [Silk.band]; silk

/-- Bounded degree for sections: two tails, one in each direction. -/
lemma sections_bound (r : Box R) (h : Noeth R L) (x : F) :
    ∃ k, adj L x ⊓ adj L x⁻¹ ≤ band L x k := by
  by_cases nx : x = 0
  · subst x
    refine ⟨0, inf_le_left.trans (adj_le_of_shift (by silk) (le_band ..))⟩
  let A := adj L x
  let B := ⌜x⌝ * A
  have a : L ≤ A := le_adj ..
  have b : B ≤ A := shift_adj ..
  have oa : Over R A := by silk [le_adj R x, h.over.adj x]
  -- Capture L ∩ B ("Bad" end of relation) at a bounded degree.
  have g := (h.small (show Over R (L ⊓ B) by silk) inf_le_left).mul_atom x⁻¹
  obtain ⟨k,e⟩ := g.compact r (band_mono L x).directed_le (h.over.band x)
    (by rw [iSup_band]; silk)
  let C := band L x k
  have lo : L ≤ C := le_band ..
  have hi : C ≤ A := band_le_adj ..
  have step : C ≤ L + ⌜x⌝ * C := by
    unfold C; rw [← band_succ]; exact band_mono _ _ (Nat.le_add_right ..)
  -- Therefore all words in C ∩ B can be shifted down and stay in C.
  have down : C ⊓ B ≤ ⌜x⌝ * C := by
    silk [Span.modular (by silk : ⌜x⌝ * C ≤ B) L]
  have bound n : A ⊓ band L x⁻¹ n ≤ C := by
    induction n with
    | zero => rw [band]; silk
    | succ n ih =>
      rw [band, inf_comm, Span.modular a]
      silk
  refine ⟨k, fun y hy => ?_⟩
  obtain ⟨_,q⟩ := Span.mem_inf.mp hy
  rw [← iSup_band, Span.directed_mem_iSup (band_mono _ _).directed_le] at q
  obtain ⟨n,_⟩ := q
  silk [bound n]

/-- Finite generation of the intersection; no overlap hypotheses required. -/
lemma FG.sections (r : Box R) (h : Noeth R R) (f : FG (Silk.adj R x) M)
    (g : FG (Silk.adj R x⁻¹) N) : FG R (M ⊓ N) := by
  obtain ⟨U,u,hU⟩ := (fg_adj_iff r).mp f
  obtain ⟨V,v,hV⟩ := (fg_adj_iff r).mp g
  obtain ⟨k,e⟩ := sections_bound r (h.of_fg r (u.add v)) x
  refine (h.of_fg r ((u.add v).band x k)).small ?_ (le_trans ?_ e)
  · silk [f.over (r.box_adj _), g.over (r.box_adj _), le_adj R x, le_adj R x⁻¹]
  · rw [← hU, ← hV]
    exact inf_le_inf (adj_mono le_sup_left _) (adj_mono le_sup_right _)

end OAI.NumberTheory.RankCircuits.XL.Silk
