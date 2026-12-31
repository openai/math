module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Flue.Oxide
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Frost
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth

/-! The absolute price length is computed on any principal ordinary part. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac Topology
open Filter Supply ArithmeticShtukas.Sparks

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M} {m : I → Marker}

open ArithmeticShtukas Insert
namespace Flue

variable {A Z Y : I → Tokens} {z : Qty}


lemma pale (P : Plate p) (a : OrdMark s z A m) :
    Brand s P (fun i => P.cut i (A i)) := by
  refine ⟨fun i => Slip.penny M i (A i), a.plain.mono fun _ e => Slip.penny_valid e, ?_⟩
  funext i
  erw [Plate.signed, Slip.penny_map,Bench.Eye.map_aid,Mor.aid_push]
  rfl

variable {P : Plate p}

lemma Stove.brand (t : Stove s z P) (a : Beacon s z m A) : ∃ H : Bowls p A, Brand s P H :=
  ⟨_,_,t.wealth.file (a.width.le.mono fun _ h => a.white.nonneg.trans h),rfl⟩

private lemma petal_loss {C : Ac} [Abel C] [Measured C] {X Y : C} (f : Mor X Y) (u : Sb X) :
    rk u - rk (f.push u) ≤ rk f.ker ∧ rk (f.push u) - rk u ≤ 0 := by
  have bot : gap (f.push u) ⊥ = rk (f.push u) := by
    rw [gap,inf_bot_eq]
    exact sub_eq_self.mpr (Length.sb_bot _ _)
  rw [← bot, Mor.gap_gc, Mor.pull_bot, gap]
  exact ⟨by rw [sub_sub_cancel]; exact rk_mono inf_le_right,
    sub_nonpos.mpr (sub_le_self _ ((len C).nonneg _))⟩

lemma Stove.petal [OpenWater] (t : Stove s z P) (g : Glacial s p)
    (a : Beacon s z m A) {H : Bowls p A} (h : Brand s P H)
    (k : ∀ᶠ i in s.U.f, Principal (A i) (Y i)) :
    (tariff s p m).Match (fun i => rk (H i)) (fun i => rk (P.cut i (Y i))) := by
  have r : ∀ᶠ i in s.U.f, ∃ b : Slip M i, b.Valid (A i) ∧ b.root = Y i :=
    k.mono fun i e =>
      let ⟨b,v,eq,_⟩ := slip_bill (t.wealth i) (M.bench i).S.bank_top e
      ⟨b,v,eq⟩
  obtain ⟨b,r⟩ := s.U.eventually_exists.mp r
  have auth : Auth s A b := r.mono fun _ h => h.1
  refine (t.same a h ⟨b,auth,rfl⟩).score.trans ?_
  constructor
  · exact (tariff s p m).zero.mono (r.mono fun i h => by
      rw [← h.2]; exact (petal_loss _ _).2)
  · apply ((tariff s p m).cheap (g a.subzero auth).1).mono
    exact r.mono fun i h => by rw [← h.2]; exact (petal_loss _ _).1

end Flue
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
