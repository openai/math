module

import OAI.NumberTheory.Langlands.Length.LengthPrecomp
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Append
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Project
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Soundproof
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Receiver.Broadcast
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Price.Hrank
import OAI.NumberTheory.Langlands.AbelBipro

/-! # Filling by incoming terms -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

open _root_.CategoryTheory Recording

variable {R : Route} {h : Colors (R.X 0)} {P : Partner (R.X 0) R.f}
variable {E : R.LastEdge} {F : Film E P h}
variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]


section near

variable [Flex D]

lemma nearly {X Y Z : D} (f : Mor X Y) {δ : ℝ}
    (h : len D Y ≤ (len D).rk f + δ) (x : Mor Z Y) :
    ∃ y : Mor Z X, (len D).rk ((y ≫ₐ f) - x) ≤ δ := by
  obtain ⟨y,hy⟩ := Soundproof.fix (show f ≫ₐ (0 : Mor Y Y) = 0 by simp)
    (δ := δ) (by simpa) (-x)
  exact ⟨y,by simpa [sub_eq_add_neg,add_comm] using hy⟩

end near

variable {U V : (R.X 1).Act} {K : Type} [Fintype K]

def notes (cold : Cooled R.G (R.X 1) U) (m : Mask E) : Note E U :=
  ⟨⟨_,cold⟩,𝟙 _,m⟩

lemma Incoming.unmute {M : Finset (Mask E)} {η : ℝ}
    (inc : Incoming E R.f U M η)
    (cold : Cooled R.G (R.X 1) U) (good : band R (E.S.obj U))
    (pc : band R (E.L.obj (R.γ.obj U))) {W : R.D}
    (c : Mor (R.H (E.S.obj U)) W)
    (hz : ∀ m ∈ M, (R.Q 0).Hmap R.f (notes cold m).span ≫ₐ c = 0) :
    (lengthR R).rk c ≤ η := by
  let S : R.D := ⟨_,good⟩
  let L : R.D := ⟨_,pc⟩
  let j := (R.Q 0).Hiso R.f S
  rw [←(lengthR R).rk_epic_seq j.hom_epic c, lengthR, Price.sine_rk]
  apply inc _ _
  intro m hm
  let f : Mor L S := Mor.heart (notes cold m).span
  have eq : f ≫ₐ j.hom ≫ₐ c = 0 := by
    erw [←Mor.seq_assoc,Cuts.Hiso_nat,Mor.seq_assoc,hz m hm,Mor.seq_zero]
  have e : f.unheart = E.β.app U ≫ m.app U := by
    change (notes cold m).span = _
    dsimp only [notes,Note.span]
    simp
  rw [←Category.assoc,← e]
  exact congrArg Mor.unheart eq

namespace Receiver

variable [Flex D] (r : Receiver F D)

lemma full_of_inc {M : Finset (Mask E)} {η : ℝ}
    (inc : Incoming E R.f U M η)
    (cold : Cooled R.G (R.X 1) U) (good : band R (E.S.obj U)) :
    r.Full (fun m : M => notes cold m) η := by
  let a (m : M) : Note E U := notes cold m
  let v m := (R.Q 0).Hmap R.f (a m).span
  let e := bipro.desc v
  have h := inc.unmute cold good (r.pos ⟨_,cold⟩) e.range.proj (by
    intro m hm
    change v ⟨m,hm⟩ ≫ₐ _ = 0
    rw [←bipro.incl_desc v ⟨m,hm⟩,Mor.seq_assoc]
    rw [show e ≫ₐ e.range.proj = 0 by rw [←Mor.range_le_ker_iff,Sb.ker_proj],Mor.seq_zero])
  have b : len D (r.hit (E.S.obj U)) ≤ (len D).rk (r.G.map e) + η := by
    have he : (len D).rk (r.G.map e) = (lengthR R).rk e :=
      ((len D).precomp_rk r.g_exact _).symm.trans (r.volume _)
    rw [he,hit,volume,(lengthR R).add e.range.short]
    rw [(lengthR R).rk_proj] at h
    exact add_le_add le_rfl h
  intro W f
  obtain ⟨y,hy⟩ := nearly _ b f
  let x (m : M) := y ≫ₐ r.G.map (bipro.proj _ m) ≫ₐ (r.seat (a m).A).hom
  have eq : r.sound a x = y ≫ₐ r.G.map e := by
    rw [show e = _ from bipro.desc_eq_sum v,AF.map_sum,Mor.seq_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    dsimp only [x,echo]
    rw [AF.map_seq,Mor.seq_assoc,Mor.seq_assoc]
    rw [← Mor.seq_assoc (r.seat _).hom,IsoA.hom_inv,Mor.aid_seq]
    rfl
  exact ⟨x,(show (len D).rk (r.sound a x - f) ≤ η by rw [eq]; exact hy)⟩

lemma full_pass {a : K → Note E V} {η δ : ℝ} (d : V ⟶ U)
    (h : r.Full a η)
    (big : (R.Q 0).r R.f (E.S.obj U) ≤ (R.Q 0).rk R.f (E.S.map d) + δ) :
    r.Full (fun i => (a i).pass (R.γ.map d)) (η+δ) := by
  intro W f
  obtain ⟨y,hy⟩ := nearly (r.play (E.S.map d))
    (by rw [volume_hit,loudness]; exact big) f
  obtain ⟨x,hx⟩ := h W y
  refine ⟨x,?_⟩
  rw [r.sound_push d a x]
  conv_lhs =>
    arg 2
    rw [← sub_add_sub_cancel _ (y ≫ₐ r.play (E.S.map d)), ← Mor.sub_seq]
  exact ((len D).rk_add_le ..).trans (add_le_add (((len D).rk_seq_le_left ..).trans hx) hy)

end Receiver
end OAI.NumberTheory.Langlands.LatticeModifications.Replay
