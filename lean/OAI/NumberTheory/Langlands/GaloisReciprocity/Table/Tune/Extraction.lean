module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Tune.Quota
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Stereo
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Twin
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Catch

/-!
# Table extraction in the amplified zoom
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Tune

variable {t : Terrain} {R : Type} [CommRing R] [Finite R] [Nontrivial R] {Q : Quest t R}
  (a : Tune Q)

/-- Main amplifier output on a supporting band. -/
structure Harvest where
  B : Set Q.Row
  table : B → B → R
  symm (x y) : table x y = table y x
  small : size R (Set.range table) ≤ Nat.card R ^ Q.r
  cut : a.hall.S
  live : cut ≠ ⊥
  horiz : a.scene.Horiz (a.hall.lift cut).val
  split : a.audience.Splits cut
  here (x) : cut ⊓ a.audience.atom x ≠ ⊥ → x ∈ B
  read (x y : B) (p : ℕ → t.good) (j : ℤ) (u : R)
      (h : ∀ᶠ i in late, Q.c (p i) j = u)
      (n : a.hall.read p 0 (cut ⊓ a.audience.atom x) ⊓
        a.hall.read p j (cut ⊓ a.audience.atom y) ≠ ⊥) :
    table x y = u

lemma extract (m : a.scene.Matches) (h : m.Best) : Nonempty a.Harvest := by
  let : Nontrivial a.hall.F := ⟨⊤,⊥,fun e => a.hall.full_ne (congrArg Subtype.val e)⟩
  let k := a.hall.optimal h
  have d : (a.hall.pair m).Diagonal a.crowd :=
    Apex.diagonal m (r:=a.audience) (fun p => a.dial_comm p _ _)
  have sp B (f : (a.hall.pair m).Feasible a.crowd B) : ∃ t, Spare R B t :=
    exists_spare_pi B (by rw [Nat.card_fin]; exact Nat.lt_succ_of_le (a.quota h d f))
  obtain ⟨B,l,w,bounds,v,tab,sym,sm,rule⟩ := Pair.extraction k d sp
    (a.hall.hub m Q.one) (fun _ => a.hall.hub_split m _ _)
    (fun _ => a.hall.hub_split m _ _) a.K
    (a.high_turn m) (a.low_turn m)
  have hor := (a.hall.flat_iff h).mp w.flat
  obtain ⟨cut,rfl⟩ := a.hall.horiz_strong hor
  refine ⟨⟨B,tab,sym,sm.trans (a.quota h d ⟨_,w⟩),cut,?_,hor,?_,?_,?_⟩⟩
  · exact fun e => w.live (by rw [e,map_bot])
  · exact Label.splits_of_push a.hall.lift.inj w.split
  · intro x hx
    refine bounds x (fun e => hx ?_)
    apply a.hall.lift.inj
    rw [map_inf,map_bot]
    exact e
  · intro x y p j u hc n
    rw [sym]
    apply rule
    change a.hall.lift cut ⊓ a.hall.lift _ ⊓ _ ≠ _
    rw [← map_inf]
    refine a.pitch_hit p j y v u hc _ ?_
      ((a.hall.flat_iff h).mp (k.hull_flat _)) (k.le_hull _)
    refine ne_bot_of_le_ne_bot n (inf_le_inf le_rfl ?_)
    rw [map_inf]
    exact inf_le_right

lemma harvest : Nonempty a.Harvest :=
  a.extract ⟨a.primePair⟩ a.optimal

end Tune

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
