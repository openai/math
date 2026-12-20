module
public import OAI.NumberTheory.RankCircuits.Crystal.Effect

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC


namespace Sheet
variable {s : Sheet} [Clean s] [Full s]
open Series

lemma recenter_center (a b : s.Pole) (d : ℕ) :
    (center a).Pull d id (center b) (d+2) := by
  obtain ⟨k,u,h⟩ := shift_basket (Multiset.replicate d a)
    (Multiset.replicate (d+2) b) (by simp)
  exact ⟨k,fun hf => ⟨u,mul_one k ▸ h mild_one,h hf⟩⟩

lemma bead_fr (a b : s.Pole) : (crystal b).Fr 4 (s.bead a) := by
  have h : (crystal b).Fr 4 (s.η a - s.η b) :=
    ((mild_zeta a b).center (d:=4) (by simp)).pull center_pull_crystal
  have k : (crystal b).Fr 0 (s.bead b) := bead_at.fr
  simpa [bead,smul_sub] using
    (h.smul (s.p.ts.down.mono (by decide))).add k

lemma recenter (a b : s.Pole) (d n : ℕ) :
    ((crystal a).soft n).Pull d id ((crystal b).soft n) ((d+2)+n*4) :=
  crystal_pull ((recenter_center a b d).trans center_pull_crystal.soft_out)
    (bead_fr a b).soft

lemma Effect.current {x} {a : s.Pole} {n D C : ℕ}
    (h : Effect a x n D C) {d} (hd : (d+2)+n*4 < s.M^2) :
    ((crystal a).soft n).Pull d x ((crystal a).soft n)
      (((d+2)+n*4)*D+C) :=
  let ⟨b,hb⟩ := h
  (recenter a b d n).trans (hb _ hd).soft_in

end Sheet
end OAI.NumberTheory.RankCircuits.Crystal
