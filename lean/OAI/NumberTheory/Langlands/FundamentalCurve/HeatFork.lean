module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveHeat.HeatAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.PoleKit
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.SplitRank
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Height bounds under forks

The costs here are up to additive constants. No need for clear corners.
-/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Mor Shadow
open scoped Ac

section
variable {C D : Ac} [Abel D] {X Y : C} (F : AF C D)

lemma mapped_retract {i : Mor X Y} {p : Mor Y X} (h : i ≫ₐ p = aid _) :
    (F.map i).Monic ∧ (F.map p).Epic := by
  have e x : F.map p (F.map i x) = x := by
    rw [← Mor.seq_apply, ← F.map_seq,h]; simp
  exact ⟨Function.LeftInverse.injective e, fun x => ⟨_,e x⟩⟩

lemma Fork.mapped_exact (b : Fork X) :
    (F.map b.ker.i).range = (F.map b.quot.p).ker := by
  apply ExactA.range
  intro x
  constructor
  · intro hx
    use F.map b.ker.p x
    simpa [Corner.e, hx] using congrArg (fun g => F.map g x) b.total
  · rintro ⟨y,rfl⟩
    rw [← Mor.seq_apply,← F.map_seq,b.i_p]
    simp

lemma Fork.IsKernel.mapped_monic {b : Fork X} {f : Mor X X} (hf : b.IsKernel f) :
    (F.map (b.quot.i ≫ₐ f)).Monic := by
  obtain ⟨g,hg⟩ := hf.split
  have e : (b.quot.i ≫ₐ f) ≫ₐ (g ≫ₐ b.quot.p) = aid _ := by
    rw [seq_assoc,← seq_assoc f,hg]; simp
  exact (mapped_retract F e).1
end

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
    {R : Arith} {e : W.Engine R} {X Y : W.C}

namespace Wires.Engine.Valid

lemma paid (h : e.Valid) {f : Mor X Y} (hf : W.score.rat f) :
    (e.form X).PaidArrow (e.form Y) (e.gen.map f) := by
  unfold Form.PaidArrow; rw [h.pole hf]; exact ENNReal.ofReal_lt_top

variable [W.Laws]

lemma bill (h : e.Valid) {f : Mor X Y} (hf : W.score.rat f) :
    (e.form X).bill (e.form Y) (e.gen.map f) = W.score.height f := by
  rw [Form.bill,h.pole hf,ENNReal.toReal_ofReal (W.score.height_nonneg hf)]

lemma read_rat (c : Corner X Y) (hc : c.Valid (fun _ _ => W.score.Strict))
    {g : Mor X X} (hg : W.score.rat g) : W.score.rat (c.read g) :=
  W.seq.rat hc.i.rat (W.seq.rat hg hc.p.rat)

lemma fork (h : e.Valid) (b : Fork X) (v : b.Valid (fun _ _ => W.score.Strict))
    (f : Mor X X) (hf : W.score.rat f) (hk : b.IsKernel f) :
    ∃ c d : ℝ, ∀ (g : Mor X X), W.score.rat g → g ≫ₐ f = f ≫ₐ g →
      W.score.height (b.ker.read g) + W.score.height (b.quot.read g) ≤ W.score.height g + c ∧
      W.score.height (b.quot.read g) ≤ W.score.height (g ≫ₐ f) + d := by
  obtain ⟨c,hc⟩ := (h.paid v.ker.i.rat).triangle (h.paid v.quot.p.rat)
    (mapped_retract e.gen b.ker.ip).1 (mapped_retract e.gen b.quot.ip).2 (b.mapped_exact e.gen)
  have hp := h.paid (W.seq.rat v.quot.i.rat hf)
  obtain ⟨d,hd⟩ := hp.monic (A := e.form b.Q) (hk.mapped_monic e.gen)
  refine ⟨c,W.score.height b.quot.i + d, fun g hg he => ?_⟩
  have hg' := read_rat _ v.quot hg
  have hs := hk.isSub he
  have hq := b.ker_isSub_iff_quot_isQuot.mp hs
  constructor
  · rw [← h.bill hg,← h.bill hg',← h.bill (read_rat _ v.ker hg)]
    exact hc _ _ _ (by rw [← e.gen.map_seq,← hs.eq,e.gen.map_seq])
      (by rw [← e.gen.map_seq,← hq.eq,e.gen.map_seq]) (h.paid hg)
  · have m := hd _ ((h.paid hg').seq hp)
    have z : b.quot.read g ≫ₐ b.quot.i ≫ₐ f = b.quot.i ≫ₐ g ≫ₐ f := by
      change (b.quot.i ≫ₐ g ≫ₐ b.quot.p) ≫ₐ _ = _
      rw [seq_assoc,seq_assoc,← seq_assoc b.quot.p]
      exact congrArg (fun z => b.quot.i ≫ₐ g ≫ₐ z) hk.quot
    rw [h.bill hg',← e.gen.map_seq,z,e.gen.map_seq] at m
    have n := (h.paid v.quot.i.rat).bill_seq (h.paid (W.seq.rat hg hf))
    rw [h.bill v.quot.i.rat,h.bill (W.seq.rat hg hf)] at n
    linarith

end Wires.Engine.Valid

namespace Wires.Frame

variable {P : Pool W.Live} {d : Model k P}
    {s : Scores A d.R} {F : W.Frame d} [W.Laws] [s.Play d]
    {S : Type} [CommRing S] [Algebra k S] {ρ σ τ : S →ₐ[k] d.R} {b : S}

lemma Forks.height (h : F.Forks s ρ b σ τ) (hF : F.Good s) (hv : e.Valid)
    (hr : ∀ x, s.rat (ρ x)) (I : Finset P.I) :
    ∃ D E : ℝ, ∀ x, ρ x ∈ d.onWord I →
      (1 - s.rank (ρ b)) * s.height (σ x) + s.rank (ρ b) * s.height (τ x)
        ≤ s.height (ρ x) + D ∧
      s.rank (ρ b) * s.height (τ x) ≤ s.height (ρ (b*x)) + E := by
  rcases h with h|⟨h,rfl,rfl⟩
  · obtain ⟨B,f,_,ef,hf,v,k⟩ := h.joint I
    have rf := (hF.pres B.u).rat_iff.mp (ef ▸ hr b)
    obtain ⟨D,E,j⟩ := hv.fork B.fork v f rf hf
    let w := (W.size B.u.obj)⁻¹
    refine ⟨D*w,E*w,fun x hx => ?_⟩
    obtain ⟨g,eg,el,er⟩ := k x hx
    have rg := (hF.pres B.u).rat_iff.mp (eg ▸ hr x)
    have eq : g ≫ₐ f = f ≫ₐ g := hF.inj B.u <| by
      rw [hF.seq,hF.seq,← ef,← eg,← map_mul,← map_mul,mul_comm]
    obtain ⟨hj,hj'⟩ := j _ rg eq
    have rl := Engine.Valid.read_rat B.ker v.ker rg
    have rr := Engine.Valid.read_rat B.quot v.quot rg
    rw [el,er,map_mul,ef,eg,← hF.seq,(hF.pres B.v).height rl,(hF.pres B.w).height rr]
    constructor
    · rw [B.mix hF hf,(hF.pres B.u).height rg]
      exact (mul_le_mul_of_nonneg_right hj (hF.pres B.u).pos.le).trans_eq (add_mul ..)
    · have m := B.mix hF hf 0 (W.score.height (B.quot.read g))
      simp only [zero_mul,mul_zero,zero_add] at m
      rw [m,(hF.pres B.u).height (W.seq.rat rg rf)]
      exact (mul_le_mul_of_nonneg_right hj' (hF.pres B.u).pos.le).trans_eq (add_mul ..)
  · rcases h with h|h
    · exact ⟨0,0,fun x _ => by simp [h,-map_mul, s.height_nonneg (hr _)]⟩
    · obtain ⟨J,hj⟩ := d.cover (τ b)
      obtain ⟨y,_,l,r⟩ := s.inv_word hj h
      have ry := (s.inverse l r).rat (hr b)
      refine ⟨0,s.height y,fun x _ => ⟨by simp [h],?_⟩⟩
      rw [h,one_mul,add_comm]
      refine le_trans ?_ (s.mul.height ry (hr (b*x)))
      rw [map_mul,← mul_assoc,r,one_mul]
