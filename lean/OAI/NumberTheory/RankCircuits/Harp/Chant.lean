/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Gentle
public import OAI.NumberTheory.RankCircuits.Harp.Noise
import OAI.NumberTheory.RankCircuits.NSA.IPredSum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous
set_option synthInstance.maxSize 4096
variable {I J : NSA.Obj.{0}}

namespace Harp

open Classical NSA.IPred
variable {E : EC.Env}

/-- Sum. -/
@[internal] def chant (d : Book E I) : Line E :=
  ★(fun p => ∑ᶠ i, d i p)

/-- Partial sum. -/
@[internal] def chantAt (d : Book E I) (s : IPred I) : Line E :=
  ★(fun p => ∑ᶠ i, if s i then d i p else 0)

theorem chant_empty (d : Book E I) : chantAt d emptyP = 0 := by
  standardize; funext p; simp

theorem chant_full (d : Book E I) : chantAt d fullP = chant d := by
  standardize; funext p; simp

theorem chant_plus [f : HFinite I] (d : Book E I) {s : IPred I} {i} (e : i ∉ s) :
    chantAt d (plus i s) = chantAt d s + d i := by
  standardize with f e
  let := Fintype.ofFinite I
  funext p
  simp only [finsum_eq_sum_of_fintype,Pi.add_apply]
  rw [show d i p = ∑ j, if j=i then d j p else 0 by simp,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = i <;> simp [h,e]

theorem written_chantAt (d : Book E I) (s) : Written d (chantAt d s) := by
  let c : I ⟶ᵢ (field E).K := ★(fun i => if s i then 1 else 0)
  refine ⟨c,fun i => ?_,?_⟩
  · have : c i = 1 ∨ c i = 0 := by unfold c; standardize; dsimp only; split <;> simp
    rcases this with h | h
    · rw [h,NF.weil_one]; trop
    · rw [h,NF.weil_zero]; trop
  · unfold c; standardize; funext p; simp [ite_mul]

theorem Portable.chant {d : Book E I} (h : Portable d) : Soft (chant d) := by
  rw [← chant_full]; exact (written_chantAt d _).soft h

theorem Dyed.pair {c : ToneSpace E ⟶ᵢ I} {u} (h : Dyed c u) (a : Soft u) :
    ∃ v w, Vivid v ∧ Vivid w ∧ Dyed c v ∧ Dyed c w ∧ v+w=u := by
  let v : Line E := ★(fun p => if u p = 1 then -1 else 1)
  have b : Soft v := by
    intro p
    have : v p = -1 ∨ v p = 1 := by unfold v; standardize; dsimp only; split <;> simp
    rcases this with g | g <;> simp only [g,NF.weil_neg,NF.weil_one] <;> trop
  refine ⟨v,u-v,⟨b,?_⟩,⟨a.sub b,?_⟩,?_,?_,?_⟩
  · unfold v; standardize; intro p; dsimp only; split <;> simp
  · unfold v; standardize; intro p
    rw [Pi.sub_apply,sub_eq_zero]
    by_cases h : u p = 1
    · rw [h,ite_eq_left rfl]; norm_num
    · simp [h]
  · unfold v; standardize with h; intro p q e; simp only [h p q e]
  · unfold v; standardize with h; intro p q e; simp only [Pi.sub_apply,h p q e]
  · standardize; abel

end Harp

namespace Archive

open Harp Arena Tally
variable (z : Archive) [z.Ukulele]

theorem noise_chant [n : topS.Small I] {d : Book z.E I} (a : CheapBook d) (X Y) :
    z.noise (chant d) X Y ≤ Scale.sum (fun i => z.noise (d i) X Y) := by
  have p : Portable d := ⟨n.mono (by trop),a⟩
  have := p.small.finite
  have s (t) : Soft (chantAt d t) := (written_chantAt d t).soft p
  have h := ipred_le_sum (fun t => z.noise (chantAt d t) X Y)
    (fun i => z.noise (d i) X Y) (fun t i e => by
      rw [chant_plus d e]
      exact z.noise_add (s t) (a i) X Y)
  rwa [chant_empty,noise_zero,zero_add,chant_full] at h

variable {z} {X Y : z.Z.Pt} {c : ToneSpace z.E ⟶ᵢ I}

theorem Transmits.chant [n : topS.Small I] {d : Book z.E I}
    (h : ∀ i, z.Transmits (d i) X Y) : z.Transmits (chant d) X Y := by
  have a : Portable d := ⟨n.mono (by trop), fun i => (h i).soft⟩
  refine ⟨a.chant,le_antisymm ((z.noise_chant a.cheap X Y).trans ?_) (z.noise_nonneg ..)⟩
  focus_sum; exact fun i => (h i).noise.le

theorem Mellow.transmits (h : z.Mellow c X) {u} (k : Dyed c u) (a : Soft u) :
    z.Transmits u X X := by
  obtain ⟨v,w,b,d,l,m,rfl⟩ := k.pair a
  exact ((z.transmits_sound b X X).mpr (h v b l).le).add
    ((z.transmits_sound d X X).mpr (h w d m).le)

theorem Mellow.patch (h : z.Mellow c X) (t) : z.Transmits (patchBook c t) X X :=
  h.transmits (dyed_patch _ _) (cheap_patchBook c t)

theorem Mellow.written (h : z.Mellow c X) {d : Book z.E J}
    (n : topS.Small J) (t : ∀ j, z.Transmits (d j) X Y)
    {u} (w : Written d u) : z.Transmits u X Y := by
  obtain ⟨b,f,rfl⟩ := w
  let e : Book z.E J := opack fun j => iconst _ (b j) * d j
  have r : blend d b = chant e := by unfold e; standardize; rfl
  rw [r]
  apply Transmits.chant
  intro j
  rw [show e j = iconst _ (b j) * d j by unfold e; standardize; rfl]
  exact (h.transmits (dyed_const _ _) (soft_const (f j))).mul (t j)

theorem Mellow.buys (h : z.Mellow c X) {A B : NSA.Obj.{0}}
    {a : Book z.E A} {d : Book z.E J} {n : Book z.E B}
    (p : Portable a) (q : topS.Small J) (r : topS.Small B) (buy : Buys a d n)
    {W} (td : ∀ j, z.Transmits (d j) X Y) (tn : ∀ j, z.Transmits (n j) X W) :
    ∃ k, Vivid k ∧ z.sound k X ≤ Y ∧ ∀ i, z.Transmits (k*a i) X W := by
  obtain ⟨k,u,m,g⟩ := buy.fund p ⟨q.mono (by trop),fun j => (td j).soft⟩ ⟨r.mono (by trop),fun j => (tn j).soft⟩
  have t := h.written q td m
  have b : Vivid k := ⟨t.soft,u⟩
  exact ⟨k,b,(z.transmits_sound b X Y).mp t,fun i => h.written r tn (g i)⟩

end Archive
end OAI.NumberTheory.RankCircuits
