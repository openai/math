module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Piece.Toll
import OAI.NumberTheory.Langlands.MeterBasic

/-!
# Reading one cell at a year
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Supply Vacuum Dust Easel Filter

open Finset

namespace Piece
variable {S : Scheme} {d : Draft} {T : Tray} {R : ℝ} {A : Tokens} {z : Cell Badge} {x : Badge}
  (p : Piece S d T R A z x)

variable {N : Ac.{0}} [Tensor N] {w : Weave N Badge}
  {r : RateCard} {c : Cost N} {vol : (Col → ℝ) → ℝ} {e : ℝ} {v : ℝ → ℝ}
  (s : Store S d T R w r c vol e v)
include p s

lemma price {y : ℝ} (k : |y - A.widthR S.col| ≤ 16 * mesh d.n) :
    |v y - vol A.widthR| ≤ e := by
  have x : 0 ≤ A.widthR S.col :=
    Rat.cast_nonneg.mpr ((mul_nonneg (by decide) (mesh_pos _).le).trans p.lower)
  have e : ray S.face (A.widthR S.col) = A.widthR := by
    funext j; by_cases h : j = S.col
    · simp [ray,h,Scheme.face]
    simp [ray,Scheme.face,h,Tokens.widthR,s.legible.width_support p.word h]
  simpa only [e] using s.agree x p.upper k

lemma net_near :
    |net S z - A.widthR S.col| ≤ 2 * mesh d.n := by
  rw [net_eq,Tokens.widthR]
  exact_mod_cast p.near s.small s.legible s.drift

lemma net_price :
    |v (net S z) - vol A.widthR| ≤ e :=
  p.price s ((p.net_near s).trans (mul_le_mul_of_nonneg_right (by norm_num)
    (Rat.cast_nonneg.mpr (mesh_pos _).le)))

lemma high (n : z.G.Nonempty) :
    c.rank (w.v z) / r.rate x ≤ vol A.widthR + 2 * e := by
  have toll : Toll S T z := p.toll n (inter_subset_right.trans (erase_subset ..)) Subset.rfl (by
    change 0 < net S z
    rw [net_eq]
    apply Rat.cast_pos.mpr
    linarith only [(abs_le.mp (p.near s.small s.legible s.drift)).1,p.lower,mesh_pos d.n])
  rw [← p.unit Subset.rfl p.first.mem s.sorted]
  refine le_trans (le_trans ?_ (s.fee p.fit toll)) ?_
  · apply div_le_div_of_nonneg_right _ (r.unit_pos _).le
    have m := s.installation.workshop.toMeter
    rw [← m.split_mono (s.installation.valid.split p.fit)]
    exact m.complex (s.installation.valid.complex p.fit)
  · linarith only [(abs_le.mp (p.net_price s)).2]

lemma finish (he : 0 < e)
    (lo : vol A.widthR - 3 * e ≤ c.cost (w.retain z) / r.rate x)
    (hi : c.rank (w.v z) / r.rate x ≤ vol A.widthR + 2 * e) :
    Reading S T w r c vol e A z x := by
  refine ⟨p.unit Subset.rfl p.first.mem s.sorted,p.fit.sub p.first.mem,
    p.stroke.2 _ p.first.mem,p.stroke.up p.gross,?_,?_⟩
  · have h : _ ≤ c.rank (w.v z) / r.rate x :=
      lo.trans (div_le_div_of_nonneg_right (s.installation.workshop.toMeter.cost_src _)
        (r.pos _).le)
    rw [Sized,abs_le]
    constructor <;> linarith only [hi,h,he]
  · rw [← div_le_iff₀ (r.pos _), Cost.loss, sub_div]
    linarith only [hi,lo,he]

lemma read_plain (he : 0 < e) (hz : z.G = ∅)
    (h : c.rank (w.v z) = c.rank (w.b.v z.A) ∧
      c.cost (w.retain z) = c.rank (w.b.v z.A)) :
    Reading S T w r c vol e A z x := by
  have k := p.net_price s
  rw [net,hz,Strings.Tuning.debt,sum_empty,sub_zero] at k
  have m := s.rank p.stroke p.fit.sub
  rw [p.unit Subset.rfl p.first.mem s.sorted] at m
  rw [abs_le] at k m
  exact p.finish s he (by rw [h.2]; linarith only [m.1,k.1,he])
    (by rw [h.1]; linarith only [m.2,k.2])

omit s in
lemma gross' {Y : Badges} (b : Y ⊆ z.A) :
    (S.width Y : ℝ) ≤ ceiling S T :=
  (Rat.cast_le.mpr (width_mono S b)).trans p.gross

lemma read_fee (he : 0 < e) (n : z.G.Nonempty)
    (charge : ∀ {Y b}, Join ⟨Y,∅⟩ b z →
      (∀ v : Spigot (w.v b), v.Rotor c.rank → c.loss (w.gate Y b v) ≤ e * r.unit Y) →
      c.rank (w.b.v Y) - e * r.unit Y ≤ c.cost (w.retain z)) :
    Reading S T w r c vol e A z x := by
  obtain ⟨X,a,b,dlo,dhi⟩ := p.cut s.legible s.small s.drift
  let Y : Badges := z.A \ X
  let fee : Cell Badge := ⟨X,z.G⟩
  have f : (mesh d.n : ℝ) ≤ net S fee := by rw [net_eq]; exact Rat.cast_le.mpr dlo
  have sub := b.trans (erase_subset ..)
  have t : Toll S T fee := p.toll n a sub ((Rat.cast_pos.mpr (mesh_pos _)).trans_le f)
  have j : Join ⟨Y,∅⟩ fee z :=
    ⟨⟨sdiff_disjoint,sdiff_union_of_subset sub⟩,⟨disjoint_bot_left,empty_union _⟩⟩
  have stroke := p.stroke_of sdiff_subset (p.remains b)
  have y : Y ⊆ T.badges := sdiff_subset.trans p.fit.sub
  -- Use the gate at this fee (under generic retained rank implication).
  have lo := charge j (s.gate (p.fits sub) t (stroke.unary y) (p.appends b)
    (p.gross' sub) (stroke.up (p.gross' sdiff_subset)) f
    (fun _ m => Scheme.grain_bound (p.grains ▸ (m : _ ∈ z.G))))

  -- Needed price close to that of the fee complement.
  have near : |(S.width Y : ℝ) - A.widthR S.col| ≤ 16 * mesh d.n := by
    have near : |S.width Y - A.width S.col| ≤ 16 * mesh d.n := by
      have h : S.width Y + S.width X = S.width z.A := sum_sdiff sub
      have m := abs_le.mp (p.near s.small s.legible s.drift)
      rw [abs_le]
      constructor <;> linarith only [m,dlo,dhi,h,mesh_pos d.n]
    rw [Tokens.widthR]
    exact_mod_cast near
  have rank := s.rank stroke y
  have u : r.unit Y = r.rate x := p.unit sdiff_subset (p.remains b) s.sorted
  rw [u] at lo rank
  refine p.finish s he ?_ (p.high s n)
  apply le_trans _ (div_le_div_of_nonneg_right lo (r.pos _).le)
  rw [sub_div,mul_div_cancel_right₀ _ (r.pos _).ne']
  linarith only [(abs_le.mp rank).1,(abs_le.mp (p.price s near)).1]

end Piece
end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
