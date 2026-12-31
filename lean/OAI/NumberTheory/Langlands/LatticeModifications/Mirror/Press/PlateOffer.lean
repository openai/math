module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Press
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Offer
public import OAI.NumberTheory.Langlands.SemiRotor
import OAI.NumberTheory.Langlands.LatticeModifications.Views
import OAI.NumberTheory.Langlands.LatticeModifications.CubeIssue
import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Star
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Same

/-!
# Mirror bound for offers
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Press

open Filter Topology
open scoped Ac

variable {K N C : Ac.{0}} [Tensor K] [Tensor N] [Abel C] [Measured C]
variable {G : Palet N C} {X Y Z : K}

private noncomputable def lone (R : N) : BiproData (fun _ : Unit => R) where
  obj := R
  incl _ := aid _
  proj _ := aid _
  diag _ := Mor.aid_seq _
  off h := (h (Subsingleton.elim ..)).elim
  ext_out h := by simpa using h ()

private lemma lone_piled {R : N} (a : G.Cut R) :
    G.Piled (lone R) (fun _ => a) a :=
  ⟨fun _ => Palet.leads_aid, fun _ => Palet.leads_aid⟩

private lemma lone_charge {R S : N} (a : G.Cut R) (f : Mor R S) (b : G.Cut S) :
    G.charge (fun _ : Unit => a) (fun _ _ => f) (fun _ : Unit => b) =
      G.cost a f b := by
  simpa [lone] using ((lone_piled a).cost (lone_piled b) f).symm

private noncomputable def single (f : Mor (X ⊗ₒ Y) Z) :
    Board (fun _ : Unit => Y) (fun _ : Unit => X) (fun _ : Unit => Z) :=
  ⟨fun _ _ => .step () f⟩

private lemma single_valid (f : Mor (X ⊗ₒ Y) Z) : (single f).Valid := by
  rintro ⟨⟩
  refine ⟨fun _ => false, fun _ => true, fun _ _ => ?_⟩
  simp [single, BTrace.Fits]

private lemma single_pay [BoardKit] (f : Mor (X ⊗ₒ Y) Z) (F : TFun K N)
    (a : G.Cut (F X)) (b : G.Cut (F Z))
    (x : Spigot (F Y)) (h : G.rank x.carrier = 1) :
    ((single f).map F).pay G (fun _ => a) (fun _ => b) (fun _ => x) =
      G.fee x a ((F.mul ..).hom ≫ₐ F.map f) b := by
  have runs := BoardKit.make_runs G.isRank G.unit_rank (x := fun _ : Unit => x) (fun _ => h)
  simp only [single, Board.map, Board.pay, Board.test, BTrace.map, BTrace.eval]
  rw [lone_charge]
  exact ((G.same_mixer runs () _).cost a b).symm

variable {I : Type} {U : UFrame I} {A : I → Gear} {J : ∀ i, TFun K (A i).N}
  {D : Depot G} {F : TFun K N} {M : Press D F U A J}
  {E : N} {V : ∀ i, (A i).N} {T : M.Plate E V}

lemma Plate.View.offer [MirrorKit] [SemiRotorKit.{0,0}]
    {S : G.Cut (F Y ⊗ₒ E)} {B : G.Cut (F Z)}
    {S' : ∀ i, (A i).c.Cut (J i Y ⊗ₒ V i)}
    {B' : ∀ i, (A i).c.Cut (J i Z)}
    (vs : T.View Y S S') (vb : M.View Z B B')
    (hs : D.sal S) (hb : D.sal B)
    (he : G.rank E = 1) (hv : ∀ i, (A i).c.rank (V i) = 1)
    (hd : D.Ready) (ha : ∀ i, (A i).On)
    (f : Mor (X ⊗ₒ Y) Z) :
    ∃ r ≤ G.offer E S ((F.mul ..).hom ≫ₐ F.map f) B / G.W,
      Tendsto (fun i => (A i).c.offer (V i) (S' i) (((J i).mul ..).hom ≫ₐ (J i).map f)
        (B' i) / (A i).c.W) U.f (𝓝 r) := by
  obtain ⟨x,hx⟩ := Depot.issue hd he hs
  choose x' hx' using fun i => (ha i).toReady.exists_star ((ha i).floats (hv i)) (S' i)
  obtain ⟨r,le,tp⟩ := MirrorKit.quote hd ha M
    (x := fun _ => x) (V := fun _ => V) (S' := fun _ => S') (x' := fun i _ => x' i)
    (fun _ => hx) (fun _ => ⟨T,vs⟩) (fun i _ => (hx' i).toDives)
    (s' := fun _ _ => ⊤) (t' := fun i _ => B' i)
    (fun _ => D.top _) (fun _ => hb) (fun _ => M.view_top X) (fun _ => vb)
    (single f) (single_valid f)
  rw [single_pay _ _ _ _ _ hx.dives.rank] at le
  refine ⟨r, le.trans (div_le_div_of_nonneg_right (hx.dives.fee_le _ _) G.pos.le), ?_⟩
  apply tp.congr
  intro i
  rw [single_pay _ _ _ _ _ (hx' i).rank, (hx' i).offer]

end OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Press
