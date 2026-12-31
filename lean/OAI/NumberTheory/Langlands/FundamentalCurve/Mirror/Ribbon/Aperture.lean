module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Ribbon.Cover

/-! Exact interval bound under stable twists. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space


namespace Ribbon

variable {C : Ac.{0}} [Abel C] [Space C] [Measured C] {X : C}
variable [Phases] [Division] [TorsionData]

structure Air (R : Ribbon X) : Prop extends Law R where
  mass {d} : 0 < d → ∀ u, (R.tape d u).mass = d * len C X

structure OpenSky (R : Ribbon X) : Prop extends Air R where
  covers (m : ℤ) : ∃ n > max m 0, ∃ S, R.Covered S n ∧ S.Air

/-- Stability with respect to the cuts in p. -/
def Stable (R : Ribbon X) (p : Sb X → Prop) :=
  ∀ u v, ∃ g : P → Mor X X, (∀ s, (g s).Monic) ∧
    (∀ s A, p A → (g s).push A ≤ A) ∧
    ∀ d, (R.tape d u).routes (R.tape d v) id g

variable [LengthComplete C]
variable {R S : Ribbon X}

omit [Space C] [Phases] [Division] [TorsionData] in
lemma Stable.mass {p} (h : R.Stable p) (d u v) {Y} (hp : ∀ s, p (Y s)) :
    (R.cloud d u Y).mass = (R.cloud d v Y).mass := by
  have le u v : (R.cloud d u Y).mass ≤ (R.cloud d v Y).mass := by
    obtain ⟨g,hm,he,hg⟩ := h u v
    exact Tape.routes.mass_le (routes_cloud ((hg d).src_mono cloud_le) (fun _ hf s =>
      he s _ (hp _) ⟨_, cloud_mem hf s,rfl⟩))
      (fun _ _ hz => funext fun s => hm s (by simpa using hz s))
  exact (le u v).antisymm (le v u)

variable {n : ℤ} [NeZero n]

omit [LengthComplete C] in
lemma Air.full (h : R.Air) : R.Full 0 where
  toLaw := h.toLaw
  high := (Filter.eventually_gt_atTop 0).mono (fun d hd u => by rw [h.mass hd, add_zero])

omit [LengthComplete C] in
lemma Air.exact (h : R.Air) (k : S.Air) {d} (hd : 0 < d) : Covered.Exact R S n d := by
  simp [Covered.Exact,h.mass hd,k.mass (mul_pos (sq_pos_of_ne_zero (NeZero.ne n)) hd)]
  ring

variable [UnaryLaws] [PhaseLaws]

lemma Stable.cover_mass {p} (h : R.Stable p) (hc : R.Covered S n) (hr : R.Air) (hs : S.Air)
    {d} (hd : 0 < d) (u) {Y} (hp : ∀ s, p (Y s)) :
    (S.cloud (n^2*d) 0 (fun x => Y (n • x))).mass = (n:ℝ)^2 * (R.cloud d u Y).mass := by
  rw [← hc.cloud_mass _ hr.toLaw hs.toLaw (hr.exact hs hd)]
  simp_rw [h.mass d (grid n 0 _) u hp]
  simp [sq]

variable [TorsionLaws] [Random.API]
variable {p : Sb X → Prop} {d : ℤ}

omit [Phases] [Division] [TorsionData] [UnaryLaws] [PhaseLaws] [TorsionLaws] [Random.API] [NeZero n] in
private lemma resize {a : EReal} {b : ℝ} {r k x t : ℝ} (he : a ≤ (b:EReal) + ↑(r+k*x)) (hx : x ≤ t) :
    ↑((n:ℝ)^2)*a ≤ ↑((n:ℝ)^2)*(b:EReal) +
      ↑((n:ℝ)^2*r + t + ((n:ℝ)^2*k-1)*x:ℝ) := by
  refine le_trans (mul_le_mul_of_nonneg_left he (EReal.coe_nonneg.mpr (sq_nonneg _))) ?_
  rw [← EReal.coe_add,← EReal.coe_mul,← EReal.coe_mul,← EReal.coe_add,EReal.coe_le_coe_iff]
  linarith

lemma OpenSky.interval (h : R.OpenSky) (hs : R.Stable p) (hd : 0 < d) (u)
    {A B : Sb X} (hab : A ≤ B) (ha : R.deg A ≠ ⊥) (hp : p A)
    {I : Type} [Fintype I] {t : I → P} (ht : Function.Injective (red ∘ t))
    {Y} (hy : ∀ x, Y x ≤ B) (hyp : ∀ x, p (Y x)) (hyt : ∀ i, Y (red (t i)) ≤ A)
    {r : ℝ}
    (bound : ∀ Z, A ≤ Z → Z ≤ B →
      R.deg Z ≤ R.deg A + ↑(r+((Fintype.card I:ℝ)-d)*(rk Z-rk A) : ℝ)) :
    (R.cloud d u Y).mass ≤ r + (R.cloud d u (fun _ => A)).mass := by
  classical
  by_contra! lt
  obtain ⟨m,hm⟩ := exists_int_gt
    (rk B / ((R.cloud d u Y).mass - (r + (R.cloud d u (fun _ => A)).mass)))
  obtain ⟨n,hn,S,hc,hS⟩ := h.covers m
  have : NeZero n := ⟨(lt_of_le_of_lt (le_max_right ..) hn).ne'⟩
  have deg Z : S.deg Z = ↑((n:ℝ)^2)*R.deg Z :=
    hc.degree h.toAir.full (by rw [mul_zero]; exact hS.full) Z
  obtain ⟨a,ae⟩ : ∃ a : ℝ, R.deg A = a :=
    ⟨_, (EReal.coe_toReal (R.deg.ne_top _) ha).symm⟩
  let τ (k : I × Code.Grid n) := red (grid n (t k.1) k.2)
  let z := Finset.univ.image τ
  have le : (S.cloud (n^2*d) 0 (fun x => Y (n • x))).mass ≤
      (n:ℝ)^2*r + rk B + (S.cloud (n^2*d) 0 (fun _ => A)).mass := by
    refine hS.full.law.interval (n^2*d,0) _ hab ?_ (fun x => hy _) z ?_ _ ?_
    · change S.deg A ≠ ⊥
      rw [deg,ae,← EReal.coe_mul]
      exact EReal.coe_ne_bot _
    · intro x hx
      obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hx
      dsimp only [τ]; rw [grid_red_zsmul]; exact hyt i
    · intro Z hlo hhi
      have card : (z.card:ℤ) = (Fintype.card I:ℤ)*n^2 := by
        unfold z
        rw [Finset.card_image_of_injective _ (show Function.Injective τ from grid_family_injective ht),Finset.card_univ,
          Fintype.card_prod,Nat.cast_mul,grid_card]
      change S.deg Z ≤ S.deg A +
        ↑(_ + (↑z.card-↑(n^2*d)-1)*(rk Z - rk A):ℝ)
      rw [deg,deg,ae,← Int.cast_natCast (R:=ℝ),card]
      simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast]
      rw [mul_comm _ ((n:ℝ)^2), ← mul_sub]
      have bl := bound Z hlo hhi; rw [ae] at bl
      exact resize bl ((sub_le_self _ (rk_nonneg A)).trans (rk_mono hhi))
  rw [hs.cover_mass hc h.toAir hS hd u hyp,
      hs.cover_mass hc h.toAir hS hd u (Y:=fun _=>A) (fun _=>hp)] at le
  rw [div_lt_iff₀ (sub_pos.mpr lt)] at hm
  have ml : (m:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast (show m ≤ n^2 by
    obtain ⟨_,_⟩ := max_lt_iff.mp hn; nlinarith)
  linarith [mul_le_mul_of_nonneg_right ml (sub_pos.mpr lt).le]

lemma OpenSky.capacity (h : R.OpenSky) (hs : R.Stable p) (hd : 0 < d) {u}
    {A B : Sb X} (hab : A ≤ B) (ha : R.deg A ≠ ⊥) (pa : p A) (pb : p B)
    {I : Type} [Fintype I] {t : I → P} (ht : Function.Injective (red ∘ t))
    {T : Tape P X} (le : T ≤ R.tape d u)
    (hi : ∀ f ∈ T, ∀ s, f s ∈ B)
    (lo : ∀ f ∈ T, ∀ i, f (t i) ∈ A)
    {r : ℝ}
    (bound : ∀ Z, A ≤ Z → Z ≤ B →
      R.deg Z ≤ R.deg A + ↑(r+((Fintype.card I:ℝ)-d)*(rk Z-rk A) : ℝ)) :
    T.mass ≤ r + (R.cloud d u (fun _ => A)).mass := by
  classical
  let Y x := if x ∈ Set.range (red ∘ t) then A else B
  have sub : T ≤ R.cloud d u Y := by
    refine le_cloud.mpr fun f hf => ⟨le hf, fun s => ?_⟩
    unfold Y
    split
    · next hm =>
        obtain ⟨i,he⟩ := hm
        exact h.toLaw.here (le hf) he (lo f hf i)
    · exact hi f hf s
  refine (Tape.mass_le sub).trans (h.interval hs hd u hab ha pa ht ?_ ?_ ?_ bound)
  · intro x; unfold Y; split; exact hab; exact le_rfl
  · intro x; unfold Y; split; exact pa; exact pb
  · intro i; rw [show Y (red (t i)) = A from ite_eq_left ⟨i,rfl⟩]


end Ribbon

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
