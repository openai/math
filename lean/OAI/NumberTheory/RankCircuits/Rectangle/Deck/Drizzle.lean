/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Fog

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096
section

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

open Classical

lemma fog_sum (I : Band) (f : A.g.Tile → ℝ) :
    A.measure.eval (fun c => if A.Fog I.a I.b c then f c.i else 0) =
      ∑ i ∈ A.g.active I, ((A.g.cell i).b * (A.g.cell i).mu) * f i := by
  simp only [A.fog_band]
  rw [A.measure_vary (fun i => if i ∈ A.g.active I then f i else 0)]
  simp only [mul_ite,mul_zero,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

lemma fog_bounds {I} (sm : Slim p I) :
    let M := A.measure.eval (fun c => if A.Fog I.a I.b c then 1 else 0)
    I.ell ≤ M + 2*A.g.err ∧ M ≤ I.ell + A.g.err * I.ell := by
  rw [A.fog_sum _ (fun _ => 1)]
  simp only [mul_one]
  have h := A.g.clip_ell sm
  refine ⟨(sub_le_iff_le_add'.mp h.2).trans (add_le_add
    (Finset.sum_le_sum fun _ _ => A.g.cell_upper _)
    (mul_le_mul_of_nonneg_left A.g.δ_err (by norm_num))), ?_⟩
  refine (Finset.sum_le_sum (s := A.g.active I) (fun _ _ => A.g.cell_over _)).trans ?_
  rw [← Finset.mul_sum,← one_add_mul]
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp h.1)
    (add_nonneg zero_le_one A.g.err_pos.le)

end Atlas
end


namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

variable {x y : ℝˢ}

omit [PrismAPI] in
lemma mod_fog (hp : z.Has p) (hx : 0 < x) (l : x ≤ y) (u : y ≤ x*p.num) :
    z.G.Mod (hlog (y/x)) := by
  obtain ⟨a,b⟩ : 0 ≤ hlog (y/x) ∧ hlog (y/x) ≤ p.log := by
    standardize with hx l u
    have g := (one_le_div hx).mpr l
    exact ⟨Real.log_nonneg g,Real.log_le_log (zero_lt_one.trans_le g)
      ((div_le_iff₀ hx).mpr (by rwa [mul_comm]))⟩
  trop

open Classical

@[internal] def shade (f : z.Flag p) (c : z.Cell p) : ℝˢ := if c ∈ f then 1 else 0

lemma fog_measure (hp : z.Has p) (hx : 0 < x) (l : x ≤ y) (u : y ≤ x*p.num) :
    heval (z.cloud p) (z.shade (z.fog x y)) =ₐ[z.G.v] hlog (y/x) := by
  rcases l.eq_or_lt with rfl|e
  · rw [show (z.shade (z.fog (p := p) x x)) = fun _ => 0 by
          funext c; exact ite_eq_right fun h => lt_irrefl x (z.fog_lt h),
        heval_zero,div_self hx.ne',show hlog 1 = 0 by standardize; exact Real.log_one]
    trop
  have bounds : let M := heval (z.cloud p) (z.shade (z.fog x y))
                hlog (y/x) ≤ M + 2*z.dust p ∧ M ≤ hlog (y/x) + z.dust p * hlog (y/x) := by
    astd with hx e u
    exact a₀.fog_bounds (I := ⟨x,y,hx,e⟩) (u.trans (mul_comm ..).le)
  trop [z.mod_fog hp hx l u]

lemma integrate_shade {d : ℝˢ} (hp : z.Has p)
    (hx : 0 < x) (l : x ≤ y) (u : y ≤ x*p.num) (md : z.G.Mod d)
    (f : z.Cell p → ℝˢ) (hf : Native f)
    (on : ∀ c ∈ z.fog x y, f c =ₐ[z.G.v] d)
    (off : ∀ c ∉ z.fog x y, f c =ₐ[z.G.v] 0) :
    heval (z.cloud p) f =ₐ[z.G.v] d * hlog (y/x) := by
  have := z.mod_cloud hp
  refine (eval_aeqNative (s := z.G.v) (g := fun c => d * z.shade (z.fog x y) c)
    (z.cloud p) (z.G.mod_mass (z.cloud p)) hf (by standardize; exact ⟨_,fun _ => rfl⟩) (fun c _ => ?_)).trans ?_
  · unfold shade
    split
    · rw [mul_one]; exact on _ ‹_›
    · rw [mul_zero]; exact off _ ‹_›
  · rw [eval_mulNative (f := z.shade (z.fog (p := p) x y)) (hf := by standardize; exact ⟨_,fun _ => rfl⟩)]
    exact (z.fog_measure hp hx l u).mul_left md


end Params
end OAI.NumberTheory.RankCircuits.Square
