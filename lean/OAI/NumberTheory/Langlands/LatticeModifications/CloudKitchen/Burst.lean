module

public import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.TokensMS.Polished

/-!
# Freshness pushbutton for authentication

The (arity plus one) lines arise from a **joint** fresh multiplier,
on the ingredient battery, by carrying a ribbon.
This is also true after casting onto an actor (split quotient).

`joint_spins` instantiates TokensMS's full homogeneous test criterion
with this interpretation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen

open scoped Ac
open Supply Strings PIT SpinFresh

set_option autoImplicit false

section

variable {B : Bench} {r : ℕ+} {Y : B.N} (p : Packet r Y)

/-- The homogeneous variable has this target; tuple projections read lines. -/
def burst : Spigot (bipro (fun _ : Option (Fin r) => Y)) :=
  p.spout.post (bipro.lift p.read)

lemma burst_line (k : Option (Fin r)) :
    RotorSet.pad ((burst p).val ≫ₐ bipro.proj _ k ▷ₐ _) p.ribbon = p.line k := by
  unfold burst Spigot.post Packet.line
  dsimp only
  rw [Mor.seq_assoc,← wr_seq,bipro.lift_proj]

lemma burst_open (f : p.Fresh) (s : p.Small B.rank) :
    Fire.Open B.rank (burst p) := by
  obtain ⟨a,h⟩ := f.split
  refine ⟨_,p.spout,bipro.lift p.read,⟨bipro.desc a,?_⟩,⟨f.hot,s⟩,rfl⟩
  refine bipro.ext_out (fun i => bipro.ext_in (fun j => ?_))
  by_cases e : i = j
  · cases e; simp [h]
  · simp [h,e,bipro.incl_proj_ne _ e]

end

open Filter Costume Dust Needle Soot

variable {K : Ac.{0}} [Tensor K] {E : Costumer K}
  {I : Type} {U : UFrame I} {T : Theme I}
  {x : Yearly E T} {v : ∀ i, (x i).View}
  {A : T.Patch} {m n : T.Records} {d D : Deck U}
  {ar : Arity} {old : Bands} {L : Ribbon K} {R : Roll x n}

/-- Apply to any issued `s` of `c.year`. Works for every
eye power (which exists by the equipped lamps).
Read with `burst_line` and `TokensMS.battery`. -/
theorem joint_spins (c : Receipt d D A m n x v ar old L R) (i : I)
    {s : Stave (R i).issue ar}
    (h : Heard ((x i).eye (v i)) E.rank (D.tray i).badges ar
      (vintage old (D.tray i).badges) L (R i) s)
    {j} (hj : j ∈ (D.tray i).badges.powerset)
    (a : ((x i).eye (v i)).Power) :
    Spins a.T.semi (x i).B.rank (len _)
      (burst ((s.cast ((R i).serve ((x i).chart (n i)))).packet j)) :=
  TokensMS.spins (c.equipped.lamp i).toFull a (burst_open _ (h.cast.fresh hj) (h.cast.small hj))

end OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen
