module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Floor

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

open Filter

namespace Wing

variable (t : Wing)

/-- A narrow wing, suitable as kite base. -/
structure Narrow : Prop where
  left : t.b.a = t.a
  short : t.b.b ≤ (3/2)*t.a

theorem Narrow.high_a {t : Wing} (n : t.Narrow) :
    t.high.a = t.L*t.a := by rw [Wing.high_a,n.left]

theorem make {m L : ℕ} (b : Band) (short : b.b ≤ (3/2)*b.a)
    (pos : 0 < m) (dyadic : ∃ k : ℕ, L = 2^k)
    (lo : m ≤ L) (hi : L ≤ 2*m) :
    ∃ t : Wing, t.Narrow ∧ t.m = m ∧ t.L = L ∧ t.high = b := by
  let f := b.scale (L:ℝ)⁻¹
  have q : 0 < (L:ℝ) := by exact_mod_cast pos.trans_le lo
  have p := inv_pos.mpr q
  have s : f.b ≤ (3/2)*f.a := by
    rw [Band.a_scale _ p,Band.b_scale _ p]
    cash only [short,p]
  refine ⟨⟨f,m,L,f.a,⟨pos,dyadic,lo,hi,f.pos⟩,
    by constructor <;> cash only [s]⟩,⟨rfl,s⟩,rfl,rfl,?_⟩
  change f.scale L = b
  rw [←Band.scale_mul _ q p,mul_inv_cancel₀ q.ne', Band.scale_one]

theorem recover_e {w d : ℝ} {x : Batch P K} (h : t.deficit w x ≤ d) :
    dimℚ K * (w - rdLog K / 2) - t.m * t.high.ell - dimℚ K * t.L * d ≤ x.e := by
  have e : dimℚ K * t.L * t.deficit w x =
      dimℚ K * (w-rdLog K/2) - t.m*t.high.ell - x.e := by
    have l : 0 < (t.L:ℝ) := by lcash only
    have b : 0 < dimℚ K := by lcash only
    rw [deficit,fuel,Wing.e,high_ell]
    field_simp
  cash only [e,h,dimℚ K * t.L]

end Wing

variable [Spectrum.WAPI] [IsGalois ℚ K] [Laws P] [Harvest P] {ι : K →+* F}

theorem Kite.sink {k : Kite} {C d w ε : ℝ} (reach : LP.Reach (k.region P ι) C d)
    (big : 4 * HR.rad K / exp w ≤ ε) (small : ε ≤ 1) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, ∃ x : Batch P K, (k.wing u).Fly ι w x ∧
      (k.wing u).cost x ≤ C ∧ (k.wing u).deficit w x ≤ d + 2*ε := by
  have p : 0 < ε := by lcash only [big]
  have h : ∀ᶠ v in atTop, 3 * exp (w-v) ≤ ε := by
    filter_upwards [eventually_small (3 * exp w) p] with v hv using (by lcash only [hv])
  unfold LP.Reach at reach
  obtain ⟨v,⟨u,hu,l,⟨x,f,rfl⟩,c,e⟩,b,g⟩ :=
    (reach.and_eventually (h.and (eventually_ge_atTop w))).exists
  obtain ⟨y,r,j,de⟩ := f.descend g (by lcash only [big,small])
  exact ⟨u,hu,y,r,j.trans c,de.trans (add_le_add e (by lcash only [big,b]))⟩

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
