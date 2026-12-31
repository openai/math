module

public import OAI.NumberTheory.Langlands.Recording.Console.Snug
public import OAI.NumberTheory.Langlands.Recording.Console.Socket

/-! Two-sided workspace. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

variable {I : Type} {C : Ac.{0}} [Tensor C]
    {X Y A X' Y' A' W : Room I C}

namespace Loom

open CategoryTheory.Langlands

def box (I : Type) (C : Ac.{0}) [Tensor C] (J : Type) [Finite J] : Room I C :=
  ⟨fun _ => (pins C J).obj,fun _ => (pins C J).obj⟩

variable (A) (J : Type) [Fintype J]

abbrev space := join A (box I C J)

abbrev place : Plug A (box I C J) (space A J) := Plug.cast ..

variable {J}

def spool (k : J × J) : Harness A (space A J) where
  row i := (socket J (A.left i)).incl k.1
  col i := (socket J (A.right i)).incl k.2
  back i := (socket J (A.left i)).proj k.1
  down i := (socket J (A.right i)).proj k.2
  sq_row _ := (socket ..).diag _
  sq_col _ := (socket ..).diag _

variable {A}

set_option backward.isDefEq.respectTransparency.types false in
theorem total : ∑ k : J × J, (spool A k).out ≫ₛ (spool A k).inc = (space A J).id := by
  funext i j
  let l := socket J (A.left i)
  let r := socket J (A.right j)
  simp only [Harness.out,Harness.inc,knot_chain,Fintype.sum_prod_type,Finset.sum_apply]
  change (∑ a, ∑ b, (l.proj a ≫ₐ l.incl a) ⊗ₐ (r.proj b ≫ₐ r.incl b)) = aid _
  simp_rw [← tMap_sum, ← sum_tMap,l.total,r.total,tMap_aid]

private theorem sends (u : Cue X Y A) {V D E F}
    (x : Plug X W X') (y : Plug Y W Y') (a : Plug A W A')
    (x' : Plug X V D) (y' : Plug Y V E) (a' : Plug A V F) (r : W.Arr V) :
    (u.patch x y a).Sends (u.patch x' y' a') (a.send a' A.id r) :=
  ⟨x.send x' X.id r,y.send y' Y.id r, by simp [Cue.patch,Plug.patch,Plug.send_chain]⟩

private theorem dry (u : Cue X Y A) :
    u.patch (Plug.dry _) (Plug.dry _) (Plug.dry _) = u := by
  simp [Cue.patch,Plug.dry_patch]

theorem wind (u : Cue X Y A) (k : J × J) :
    u.Sends (u.patch (place _ J) (place _ J) (place _ J)) (spool A k).inc := by
  let r := knot (blank I C) (box I C J)
    (fun _ => (pins C J).incl k.1) (fun _ => (pins C J).incl k.2)
  have s := sends u (Plug.dry _) (Plug.dry _) (Plug.dry _)
    (place _ J) (place _ J) (place _ J) r
  rw [dry] at s
  have e : (spool A k).inc = (Plug.dry _).send (place A J) A.id r := by
    erw [← knot_id,Plug.send_knot]
    have l (M : C) (j : J) :
        (socket J M).incl j =
          fuse (tRUnit M).symm (.refl _) (aid M) ((pins C J).incl j) := by
      rw [fuse,(show (IsoA.refl _).inv = aid _ from rfl),Mor.seq_aid]
      rfl
    exact congrArg₂ (knot _ _) (funext fun _ => l ..) (funext fun _ => l ..)
  exact e.symm ▸ s

theorem reel (u : Cue X Y A) (k : J × J) :
    (u.patch (place _ J) (place _ J) (place _ J)).Sends u (spool A k).out := by
  let r := knot (box I C J) (blank I C)
    (fun _ => (pins C J).proj k.1) (fun _ => (pins C J).proj k.2)
  have s := sends u (place _ J) (place _ J) (place _ J)
    (Plug.dry _) (Plug.dry _) (Plug.dry _) r
  rw [dry] at s
  have e : (spool A k).out = (place A J).send (Plug.dry _) A.id r := by
    erw [← knot_id,Plug.send_knot]
    have l (M : C) (j : J) :
        (socket J M).proj j =
          fuse (.refl _) (tRUnit M).symm (aid M) ((pins C J).proj j) := by
      rw [fuse,(show (IsoA.refl _).hom = aid _ from rfl),Mor.aid_seq]
      rfl
    exact congrArg₂ (knot _ _) (funext fun _ => l ..) (funext fun _ => l ..)
  exact e.symm ▸ s

theorem box_pos [Abel C] [Measured C] [TensorMeasured C] [Nonempty J] :
    (box I C J).Pos := ⟨fun _ => pins_pos, fun _ => pins_pos⟩

end Loom

end OAI.NumberTheory.Langlands.Recording.Console
