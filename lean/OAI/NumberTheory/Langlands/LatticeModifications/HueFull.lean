module

public import OAI.NumberTheory.Langlands.LatticeModifications.TipData.Mode.Hue
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Paint
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Twirl

/-!
# Painting the comparisons
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {n : ℕ} {E : Type}

open Step

namespace Exchange

variable {A B : Type} [CommRing A] [CommRing B]
  {d : Square n E A} {x y : Step n E} {γ α : A}

lemma Square.Valid.det_pair (h : d.Valid x y γ α) (g : IsRegular γ) (k : IsRegular α)
    (f : A →+* B) (hf : f α = 0) (e : E) (hi : Bool) :
    f (y.block e hi (d.K x γ)).det * f (y.block e hi (d.K' x γ)).det =
      f γ ^ Fintype.card (y.BlockIdx e hi) := by
  rw [← (h.across k).map_det_block_mul (h.across' g k) hf,d.K_mul_K',block_smul,block_one,
    Matrix.det_smul,Matrix.det_one,mul_one,map_pow]

end Exchange

namespace TipData.Mode

open Exchange AG

variable {p : ℕ} {R : Type} [Fact p.Prime] [CommRing R] [ZeroCast R p] [PerfectRing R p]
  {a : TipData n E} {T : Tile p R} {d : Square n E (WittVector p R)}
  {u v : R}

local notation "τ" => WittVector.teichmuller p

private lemma size_one (x : Step n E) (hx : x.rank = 1) :
    Fintype.card (x.BlockIdx x.factor x.down) = 1 := by
  let : Unique (x.BlockIdx x.factor x.down) :=
    ⟨⟨⟨x.zeroIdx, (blockPred_one hx _).mpr rfl⟩⟩,
      fun i => Subtype.ext ((blockPred_one hx _).mp i.property)⟩
  exact Fintype.card_unique

set_option backward.isDefEq.respectTransparency.types false in
private lemma dab_val (good : T.Good) (h : d.Valid a.x a.y T.γ T.α)
    (chart : Chart a.x a.y T d.g u v) :
    Associated (T.stain u) (T.rinse ((dab : a.Mode).bead d T.γ T.α)) := by
  have k := wet_single a.ry good h chart a.y.factor
  have pair := h.det_pair good.reg_γ good.reg_α _ T.rinse_α a.y.factor a.y.down
  rw [size_one a.y a.ry,pow_one] at pair
  simp only [bead,step,e,high,acrylic,pick,back]
  split
  · rw [Exchange.dye] at k
    simp only [↓reduceIte,ite_eq_left ‹a.y.down = true›] at k
    have w : T.stain T.t = T.stain v * T.stain u := by
      rw [chart.mul,mul_comm u,map_mul]
    exact assoc_complement (w ▸ pair.symm ▸ gamma_assoc good)
      (left_reg (w ▸ good.stain_t)) k
  · rw [Exchange.dye] at k
    simpa only [↓reduceIte,ite_eq_right ‹¬ a.y.down = true›] using! k

set_option backward.isDefEq.respectTransparency.types false in
lemma exists_hue (m : a.Mode) (good : T.Good) (h : d.Valid a.x a.y T.γ T.α)
    (chart : Chart a.x a.y T d.g u v) :
    ∃ z, m.Hue d T.γ T.α (τ (m.dye T.t u v)) z := by
  cases m with
  | right e hi =>
    obtain ⟨z,p⟩ := existsPaint a.ry good h chart e hi
    exact ⟨z,⟨_,h.across good.reg_α⟩,p.factor,p.unit⟩
  | left e hi =>
    obtain ⟨z,p⟩ := existsPaint (show a.x.rev.rank = 1 from a.rx) good.twirl
      (h.twirl good.reg_γ good.reg_α) (chart.twirl a.rx a.ry) e (!hi)
    have ac := h.swap.across' good.reg_α good.reg_γ
    refine ⟨z,⟨_,ac⟩,?_,p.unit⟩
    have f := p.factor
    rw [d.twirl_K,det_block_rev,show T.twirl.γ = T.α from rfl,← ac.block_eq] at f
    exact f
  | dab =>
    obtain ⟨b,hb⟩ := dab_val good h chart
    obtain ⟨z,hz⟩ : ∃ z, T.rinse z = b.val := Ideal.Quotient.mk_surjective _
    obtain ⟨w,hw⟩ : ∃ w, T.rinse w = b⁻¹.val := Ideal.Quotient.mk_surjective _
    refine ⟨z, ?_, ?_, w, ?_⟩

    · simp only [step,acrylic,pick,back]
      split
      · exact ⟨_,h.across' good.reg_γ good.reg_α⟩
      · exact ⟨_,h.across good.reg_α⟩
    · rw [pick,← T.rinse_eq,map_mul,hz]
      exact hb.symm
    · rw [pick,← T.rinse_eq,map_mul,hz,hw,map_one,Units.mul_inv]
end TipData.Mode

end OAI.NumberTheory.Langlands.LatticeModifications
