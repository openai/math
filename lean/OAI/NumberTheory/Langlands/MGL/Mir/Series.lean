module

public import OAI.NumberTheory.Langlands.MGL.ThetaLemmas
public import OAI.NumberTheory.Langlands.MGL.Mir.Column
import OAI.NumberTheory.Langlands.MGL.BinaryLemmas
import OAI.NumberTheory.Langlands.MGL.LastRow

/-!
# Partial mirabolic series

The term at stage k+1, `series` indexed on N\GL in rank k via upper-left
block, as a function of rank n. We record the reindexing identity
on further restriction to the mirabolic in rank k (getting stage k).
Every sum here converges absolutely and locally uniformly assuming
`Packet`; we will get this hypothesis on good Whittaker functions from
the theta estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.MGL.Mir

open GroupTheory.Langlands
open scoped Matrix Classical

variable {F : Type} [Field F] [NumberField F] {n k : ℕ}

local notation "G" n:max => MGL n (Adele F)
local notation "Γ" n:max => (MGL n F ⧸ unip n F)

def mirTerm (W : G n → ℂ) (γ : Γ n) (g : G n) : ℂ :=
  if leftOut γ ∈ mirab n F then W (rat (leftOut γ) * g) else 0

structure Packet (ψ : AddCharacter (Adele F)) (W : G n → ℂ) : Prop where
  global : ψ.IsGlobal
  cont : Continuous W
  whit : ψ.IsWhittaker W
  mirBound (S : Set (G n)) (hS : IsCompact S) :
    ∃ b : Γ n → ℝ, Summable b ∧ ∀ γ, ∀ g ∈ S, ‖mirTerm W γ g‖ ≤ b γ

def emb (h : k ≤ n) (γ : Γ k) : Γ n :=
  leftMk _ (embedUL h (leftOut γ))

section
omit [NumberField F]
variable (h : k ≤ n)

theorem leftMk_emb (a b : MGL k F) :
    leftMk (unip n F) (embedUL h a) = leftMk (unip n F) (embedUL h b) ↔
      leftMk (unip k F) a = leftMk (unip k F) b := by
  rw [leftMk_eq, leftMk_eq, ← map_inv, ← map_mul, embedUL_mem_unip]

@[simp] theorem emb_leftMk (a : MGL k F) :
    emb h (leftMk _ a) = leftMk _ (embedUL h a) := by
  rw [emb, leftMk_emb, leftMk_leftOut]

theorem emb_injective : Function.Injective (emb (F := F) h) := by
  intro x y e
  rwa [emb, emb, leftMk_emb, leftMk_leftOut, leftMk_leftOut] at e

@[simp] theorem emb_refl (γ : Γ n) : emb (le_refl n) γ = γ := by simp [emb]

@[simp] theorem emb_emb {j} (h' : j ≤ k) (γ : Γ j) :
    emb h (emb h' γ) = emb (h'.trans h) γ := by
  obtain ⟨a,rfl⟩ := leftMk_surjective _ γ
  rw [emb_leftMk, emb_leftMk, embedUL_embedUL, emb_leftMk]

theorem emb_mem (hlt : k < n) (γ : Γ k) : leftOut (emb h γ) ∈ mirab n F := by
  rw [emb]
  obtain ⟨u,e⟩ := leftMk_eq_iff.mp
    (leftMk_leftOut (leftMk (unip n F) (embedUL h (leftOut γ))))
  rw [← e]
  exact (mirab n F).mul_mem (unip_le_mirab u.2) (embedUL_mem_mirab h _ hlt)

theorem in_range (γ : Γ (k+1)) (hγ : leftOut γ ∈ mirab (k+1) F) :
    γ ∈ Set.range (emb (Nat.le_succ k)) := by
  let g : mirab (k+1) F := ⟨_,hγ⟩
  refine ⟨leftMk _ (mirabProj g), ?_⟩
  rw [emb_leftMk]
  symm
  refine (leftMk_leftOut γ).symm.trans (leftMk_eq_iff.mpr ?_)
  exact ⟨⟨_,column_mem_unip _⟩, mirab_decomp g⟩

theorem tsum_mir_reindex (f : Γ (k+1) → ℂ) :
    (∑' γ, if leftOut γ ∈ mirab (k+1) F then f γ else 0) =
      ∑' γ, f (emb (Nat.le_succ k) γ) := by
  rw [← (emb_injective k.le_succ).tsum_eq]
  · exact tsum_congr fun γ => ite_eq_left (emb_mem k.le_succ (Nat.lt_succ_self k) γ)
  · intro γ hγ
    exact in_range γ (by_contra fun hn => hγ (ite_eq_right hn))

end

def term (h : k ≤ n) (W : G n → ℂ) (γ : Γ k) (g : G n) : ℂ :=
  W (rat (embedUL h (leftOut γ)) * g)

/-- Stage k+1. Used for k<n. -/
def series (h : k ≤ n) (W : G n → ℂ) (g : G n) : ℂ := ∑' γ, term h W γ g

namespace Packet

variable (h : k ≤ n)
variable {ψ : AddCharacter (Adele F)} {W : MGL n (Adele F) → ℂ}

theorem n_inv (p : Packet ψ W) (u : unip n F) (g : G n) :
    W (rat u.1 * g) = W g := whittaker_rational p.global p.whit u g

theorem term_eq (p : Packet ψ W) (γ : Γ k) (g : G n) :
    term h W γ g = W (rat (leftOut (emb h γ)) * g) := by
  rw [term, emb]
  refine (leftOut_leftMk (fun x => W (rat x * g)) (fun u y => ?_) _).symm
  rw [map_mul, mul_assoc, p.n_inv]

theorem term_mir (p : Packet ψ W) (hk : k < n) (γ : Γ k) (g : G n) :
    term h W γ g = mirTerm W (emb h γ) g := by
  rw [mirTerm, ite_eq_left (emb_mem h hk γ), p.term_eq]

theorem term_emb (p : Packet ψ W) {j} (h' : j ≤ k) (γ : Γ j) (g : G n) :
    term h W (emb h' γ) g = term (h'.trans h) W γ g := by
  rw [p.term_eq, p.term_eq, emb_emb]

theorem summable_mir (p : Packet ψ W) (g : G n) : Summable (fun γ => mirTerm W γ g) := by
  obtain ⟨_,hb,h⟩ := p.mirBound {g} isCompact_singleton
  exact hb.of_norm_bounded (fun γ => h γ g rfl)

theorem bound (p : Packet ψ W) (hk : k < n) (S : Set (G n)) (hS : IsCompact S) :
    ∃ b : Γ k → ℝ, Summable b ∧ ∀ γ, ∀ g ∈ S, ‖term h W γ g‖ ≤ b γ := by
  obtain ⟨b,hb,hb'⟩ := p.mirBound S hS
  refine ⟨_,hb.comp_injective (emb_injective h), fun γ g hg => ?_⟩
  rw [p.term_mir h hk]
  exact hb' _ _ hg

theorem summable_term (p : Packet ψ W) (hk : k < n) (g : G n) :
    Summable (fun γ => term h W γ g) := by
  obtain ⟨_,hb,hb'⟩ := p.bound h hk {g} isCompact_singleton
  exact hb.of_norm_bounded (fun γ => hb' γ g rfl)

theorem term_cont (p : Packet ψ W) (γ : Γ k) : Continuous (term h W γ) :=
  p.cont.comp (continuous_const.mul continuous_id)

theorem series_cont (p : Packet ψ W) (hk : k < n) : Continuous (series h W) := by
  refine continuous_iff_continuousAt.mpr fun g => ?_
  obtain ⟨S,hS,hg⟩ := exists_compact_mem_nhds g
  obtain ⟨_,hb,hb'⟩ := p.bound h hk S hS
  exact (continuousOn_tsum (fun γ => (p.term_cont h γ).continuousOn)
    hb hb').continuousAt hg

theorem restricted {k} (h : k + 1 ≤ n) (p : Packet ψ W) (g : G n) :
    (∑' γ : Γ (k+1), if leftOut γ ∈ mirab (k+1) F then term h W γ g else 0) =
      series (pre h) W g := by
  refine (tsum_mir_reindex (fun γ => term h W γ g)).trans ?_
  exact tsum_congr fun γ => p.term_emb h k.le_succ γ g

theorem whole {W : G (k+1) → ℂ} (p : Packet ψ W) :
    series k.le_succ W = mirabolicW W := by
  funext g
  simpa [term, mirabolicW] using (p.restricted le_rfl g).symm

theorem continuous_mir (p : Packet ψ W) (hn : 0 < n) : Continuous (mirabolicW W) := by
  cases n with
  | zero => cases hn
  | succ n =>
    rw [← p.whole]
    exact p.series_cont n.le_succ (Nat.lt_succ_self _)

theorem term_leftMk (p : Packet ψ W) (a : MGL k F) (g : G n) :
    term h W (leftMk _ a) g = W (rat (embedUL h a) * g) := by
  rw [p.term_eq, emb_leftMk]
  exact leftOut_leftMk (fun x => W (rat x * g))
    (fun u y => by rw [map_mul, mul_assoc, p.n_inv]) _

theorem left_tsum_eq {A : Type} [Group A] (H : Subgroup A) (a : A)
    {f g : (A ⧸ H) → ℂ}
    (h : ∀ b, f (leftMk H b) = g (leftMk H (b*a))) : ∑' x, f x = ∑' x, g x := by
  refine Eq.trans ?_ ((MulAction.toPerm a⁻¹).tsum_eq g)
  refine tsum_congr fun γ => ?_
  obtain ⟨b,rfl⟩ := leftMk_surjective _ γ
  rw [h, leftMk_mul_right]; rfl

theorem series_inv (p : Packet ψ W) (a : MGL k F) (g : G n) :
    series h W (rat (embedUL h a) * g) = series h W g := by
  apply left_tsum_eq _ a
  intro b
  rw [p.term_leftMk, p.term_leftMk, map_mul, map_mul, mul_assoc]

end Packet

def vec (x : Fin k → F) : Fin k → Adele F := algebraMap F (Adele F) ∘ x

lemma dot_vec (x y : Fin k → F) :
    vec x ⬝ᵥ vec y = algebraMap F (Adele F) (x ⬝ᵥ y) := by
  simp [vec, dotProduct]

lemma eLast_vec (k) : eLast k (Adele F) = vec (eLast k F) :=
  funext fun i => (map_eLast (algebraMap F (Adele F)) i).symm

lemma rat_col (h : k+1 ≤ n) (x : Fin k → F) :
    rat (col h x) = col h (vec x) :=
  col_map h x _

lemma rat_emb (h : k ≤ n) (a : MGL k F) :
    rat (embedUL h a) = embedUL h (rat a) :=
  map_embedUL _ h _

lemma row_rat (a : MGL k F) : lastRow (rat a) = vec (lastRow a) :=
  lastRow_map _ _

namespace Packet

variable {ψ : AddCharacter (Adele F)} {W : MGL n (Adele F) → ℂ}
variable (h : k+1 ≤ n)

theorem term_col (p : Packet ψ W) (γ : Γ k) (x : Fin k → Adele F) (g : G n) :
    term (pre h) W γ (col h x * g) =
      ψ (vec (lastRow (leftOut γ)) ⬝ᵥ x) * term (pre h) W γ g := by
  unfold term
  rw [rat_emb, ← mul_assoc, embed_mul_col, mul_assoc, p.whit.eq (col_mem_unip ..),
    simpleSum_col, Matrix.dotProduct_mulVec, ← row_rat]
  rfl

theorem series_col (p : Packet ψ W) (x : Fin k → F) (g : G n) :
    series (pre h) W (col h (vec x) * g) = series (pre h) W g := by
  unfold series
  refine tsum_congr fun γ => ?_
  rw [p.term_col, dot_vec, p.global.2, Circle.coe_one, one_mul]

theorem n_inv_mir (p : Packet ψ W) (hn : 0 < n)
    (γ : unip n F) (g : G n) :
    mirabolicW W (rat γ.1 * g) = mirabolicW W g := by
  cases n with
  | zero => cases hn
  | succ n =>
    let a : mirab (n+1) F := ⟨_,unip_le_mirab γ.2⟩
    have e : col le_rfl (lastCol a.1) * embedUL n.le_succ (mirabProj a) = γ.1 := by
      rw [col, embedUL_refl]
      exact mirab_decomp a
    rw [← p.whole, ← e, map_mul, rat_col, mul_assoc, p.series_col, p.series_inv]

end Packet

theorem series_zero (h : 0 ≤ n) (W : G n → ℂ) : series h W = W := by
  funext g
  unfold series
  let : Subsingleton (MGL 0 F) := ⟨fun x y => by ext i; exact Fin.elim0 i⟩
  let γ : Γ 0 := leftMk _ 1
  rw [tsum_eq_single γ]
  · rw [term, Subsingleton.elim (leftOut γ) 1, map_one, map_one, one_mul]
  · intro γ' hne
    obtain ⟨a,rfl⟩ := leftMk_surjective _ γ'
    rw [Subsingleton.elim a 1] at hne
    exact (hne rfl).elim

theorem series_adj (W : G (k+1) → ℂ) (g : G k) :
    nSeries (fun x => W (embedUL k.le_succ x)) g =
      series k.le_succ W (embedUL k.le_succ g) := by
  simp only [nSeries, series, term, rat_emb, map_mul]

theorem packet [HaveTheta F]
    (hc : Continuous (Adele.vecHeight (ι := Fin n) (F := F))) (hn : 0 < n)
    {ψ : AddCharacter (Adele F)} (hψ : ψ.IsGlobal)
    {W : G n → ℂ} (hW : IsGoodWhittaker ψ W) : Packet ψ W := by
  refine ⟨hψ,hW.continuous,hW.whittaker,fun S hS => ?_⟩
  let K := lastRow '' S
  have hK : IsCompact K := hS.image continuous_lastRow
  let Φ := K.indicator (fun _ => (1 : ℂ))
  have hΦ : Adele.Rapid Φ := by
    intro d
    obtain ⟨C,hC⟩ := (hK.image (hc.pow d)).bddAbove
    refine ⟨max C 1, zero_lt_one.trans_le (le_max_right ..), fun x => ?_⟩
    by_cases hx : x ∈ K
    · simpa [Φ, hx] using (hC (Set.mem_image_of_mem _ hx)).trans (le_max_left C 1)
    · simp [Φ,hx]
  obtain ⟨b,hb,hb'⟩ := HaveTheta.equal_compact hn hW hΦ S hS
  refine ⟨b,hb,fun γ g hg => ?_⟩
  have h := hb' γ g hg
  dsimp only at h
  rw [mirTerm]
  split
  · rename_i hγ
    have hrow : lastRow (rat (leftOut γ) * g) = lastRow g := by
      rw [lastRow_mul, row_rat, mem_mirab.mp hγ, ← eLast_vec]
      rfl
    simpa [hrow, Φ, show lastRow g ∈ K from Set.mem_image_of_mem _ hg] using h
  · rw [norm_zero]
    exact (norm_nonneg _).trans h

/-! ## Reindexing by the last row -/

section

omit [NumberField F] in
theorem lastRow_rep (a : MGL n F) :
    lastRow (leftOut (leftMk (unip n F) a)) = lastRow a := by
  rw [lastRow_eq_iff]
  exact unip_le_mirab (leftMk_eq.mp (leftMk_leftOut _))

variable {ψ : AddCharacter (Adele F)} {W : MGL n (Adele F) → ℂ}

theorem fiber (p : Packet ψ W) (a : MGL n F) (g : G n) :
    (∑' γ : Γ n,
      if lastRow (leftOut γ) = lastRow a then W (rat (leftOut γ) * g) else 0) =
      mirabolicW W (rat a * g) := by
  have e (b : MGL n F) (g : G n) :
      W (rat (leftOut (leftMk (unip n F) b)) * g) = W (rat b * g) :=
    leftOut_leftMk (fun x => W (rat x * g))
      (fun u y => by rw [map_mul, mul_assoc, p.n_inv]) b
  symm
  unfold mirabolicW
  apply Packet.left_tsum_eq _ a
  intro b
  simp only [mem_mirab, lastRow_rep, lastRow_eq_iff, e, map_mul, mul_assoc, mul_inv_cancel, mul_one]


theorem theta_eq (hn : 0 < n) (p : Packet ψ W) {f : G n → ℂ}
    (hr : ∀ γ g, f (rat γ * g) = f g) (hf : mirabolicW W = f)
    {Φ : (Fin n → Adele F) → ℂ}
    (hc : NCompactBound (fun g => W g * Φ (lastRow g))) (g : G n) :
    theta W Φ g = f g * ∑' ξ : {ξ : Fin n → F // ξ ≠ 0}, Φ (vec ξ.val ᵥ* g.val) := by
  let row (γ : Γ n) : {ξ : Fin n → F // ξ ≠ 0} :=
    ⟨lastRow (leftOut γ), lastRow_ne_zero hn.ne' _⟩
  rw [← tsum_mul_left]
  refine ((hc.summable g).hasSum.tsum_fiberwise row).tsum_eq.symm.trans ?_
  refine tsum_congr fun ξ => ?_
  obtain ⟨a,ha⟩ := exists_lastRow ξ.property
  refine (tsum_subtype _ (fun γ : Γ n =>
    W (rat (leftOut γ) * g) * Φ (lastRow (rat (leftOut γ) * g)))).trans ?_
  rw [← hr a g, ← hf, ← fiber p, ← tsum_mul_right]
  refine tsum_congr fun γ => ?_
  by_cases hγ : lastRow (leftOut γ) = lastRow a
  · rw [Set.indicator_of_mem _, ite_eq_left hγ]
    · rw [lastRow_mul, row_rat, hγ, ha]
    · exact Subtype.ext (hγ.trans ha)
  · rw [Set.indicator_of_notMem _, ite_eq_right hγ, zero_mul]
    · exact fun he => hγ ((congrArg Subtype.val he).trans ha.symm)

end
end OAI.NumberTheory.Langlands.MGL.Mir
