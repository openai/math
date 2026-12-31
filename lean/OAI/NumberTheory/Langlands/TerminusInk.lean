module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Letter
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Climb
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TellerRetake

import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Unary letter on rise

At either station a proof of `Salad` is supplied.
We pass from ordinary plate comparison to comparison of unary salads
through recipe rise spots.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open scoped Ac

variable [Serre.Available.{0}]

omit [Serre.Available] in
private theorem push_jump {A : Ac} [Abel A] {X Y : A}
    (e : X = Y) {S : Sb X} {T : Sb Y} (h : HEq S T) : (jump X Y).push S = T := by
  subst e
  rw [jump_self, Mor.aid_push, eq_of_heq h]

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}}
variable [∀ i, Abel (C i)] [∀ i, Measured (C i)]
variable {X Y : ∀ i, C i}

theorem rankedJump_push (e : ∀ᶠ i in U.f, X i = Y i)
    (x : (U.ranked C).ok X)
    {S : ∀ i, Sb (X i)} {T : ∀ i, Sb (Y i)}
    (h : ∀ᶠ i in U.f, HEq (S i) (T i)) :
    (rankedJump e).hom.push ((U.ranked C).totalSub X S) = (U.ranked C).totalSub Y T := by
  have y := ranked_ok_congr e x
  refine ((U.ranked C).totalSub_push _ _ x y (fun _ => jump _ _) _).symm.trans ?_
  rw [totalSub_eq _ _ y, totalSub_eq _ _ y]
  congr 1
  exact (U.ranked C).sub_congr_ae _ ((e.and h).mono fun _ p => push_jump p.1 p.2)

end OAI.NumberTheory.Langlands.ULPlan

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

open PIT Supply Emission Tide Filter
open scoped Ac

variable [Serre.Available.{0}] {I : Type}

section

variable {M : Machine I} {R : M.Revision} {p : Lamps M}
variable {P : Plate p} {Q : Plate (M := M.revise R) p}
variable {s : Station I} {F : Face}


variable {vol : Qty → ℝ} {q : Qty} {m : Batch M.N}
local notation "glow'" => glow (M := M.revise R) p

theorem salad_revise
    (al : P.Alike (R := R) Q s q) (sa : Salad s p vol)
    (hm : Swarm s q m) (room : HasRoom s.U p m)
    (w : Wealth M)
    (repr : ∀ᶠ i in s.U.f, ∃ B, PIT.Reprint M R i B ∧ (m i).Housed B)
    (alt : ∀ r : Receipts (M.revise R) m, r.Valid s.U →
      morsel (M := M.revise R) s.U p (Q.claim r) = Q.salad s.U q m)
    (e : ∀ᶠ i in s.U.f, glow p m i = glow' m i) :
    (ULPlan.rankedJump e).hom.push (P.salad s.U q m) = Q.salad s.U q m := by
  obtain ⟨v,h⟩ := (hm.forms w).revise R repr
  have eq := le_antisymm (sa.order hm al.1) (sa.order hm al.2)
  rw [eq, ← alt _ v]
  exact ULPlan.rankedJump_push e room (h.mono fun _ a => a p Q)

end


variable {K : Ac.{0}} [Tensor K] {θ : Theme I}
variable {z : Years K θ} {U : UFrame I}
variable {F H : Face} {r t : θ.Records}
variable {S T : Finset ℕ} {pose : Qty → ℚ → Prop}
variable {vol vol' : Qty → ℝ}
local notation "x" => z.harbor U F r
local notation "y" => z.harbor U H t

omit [Serre.Available] in
theorem Solo.sharp {q m} (hm : Solo x S q m) :
    Swarm (r.station U (F.onSlots S)) q m := by
  obtain ⟨_,n,e⟩ := hm.width
  exact ⟨⟨⟨_,{n with},e⟩,hm.allowed,hm.spare⟩, hm.white,hm.markers⟩

/-- In this comparison use unary plate hypotheses at the
station on the smaller face. This differs from the slot restriction
of the larger station also through `starts`. -/
theorem monochrome_rise {a : Letter x} {d : Letter y}
    (c : Collars z U r t)
    (w : Wealth (x).M) (sx : Split x S T)
    (sa : Salad (r.station U (F.onSlots S)) (x).v.lamp vol)
    (sy : Salad (t.station U (H.onSlots S)) (y).v.lamp vol')
    (tight : ∀ q b, pose q b →
      Tight (t.station U (H.onSlots S)) (q.onSlots S) (q.onSlots S) (d.plate b) (d.plate b))
    (al : ∀ q b, pose q b →
      (a.plate b).Alike (M := (x).M) (p := (x).v.lamp) (R := (y).M.R)
        (d.plate b) (r.station U (F.onSlots S)) (q.onSlots S)) :
    Monochrome (Bight.rise z U F r H t) S pose a.axis d.axis := by
  intro q b p m n i hm hn spot
  cases spot with
  | climb e =>
    refine (Bight.paints_id _ _ _).mpr ?_
    have ok := hm.sound sx
    exact salad_revise (al q b p) sa hm.sharp ok.1 w
      ((c.and ok.2).mono fun _ h => ⟨_,⟨h.1⟩,h.2⟩)
      (fun _ v => sy.alt hn.sharp (tight q b p) v) e

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus
