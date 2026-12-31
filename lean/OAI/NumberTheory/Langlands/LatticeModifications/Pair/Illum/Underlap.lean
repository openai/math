module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Camera
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Doorway
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Bracket

/-!
# Color comparison at a tighter scope

Useful in connecting the XR score. For Lit paymasters, play
in both bays. Kernels unchanged; booked scopes may shrink.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}

variable [Serre.Available.{0}] [Db.Law]
  {F G : Face}
  {O : Objective (f.years I) U F m} {P : Objective (f.years I) U G m}
  {a a' : O.Scope} {b b' : P.Scope}
  {g : Focus O} {h : Focus P}
  {Z : Type} {e : Spool f U}
  (x : Mount e g) (l : Lens g) (y : Mount e h) (n : Lens h)

abbrev Mount.watch {u : a.Open} {v : a'.Open} (p : a' ≤ a) (i : (x.hall l v).ix) :
    (x.hall l u).ix :=
  Objective.Scope.widen p i

private lemma under_firm (u : a.Open) (v : a'.Open) (p : a' ≤ a) :
    ∃ arch : Arch (x.hall l u).toHouse (x.hall l v).toHouse, arch.send = AF.id _ ∧
      ∃ c, (⟨arch,x.watch l p,fun _ => .refl _,c⟩ : Bond (x.hall l u) (x.hall l v)).Good := by
  refine Album.SetUp.firm (x.setup l u) (x.setup l v) (a := .over (.refl _))
    (fun _ _ => ⟨.refl _⟩) _ _ (fun j => ?_)
  let b := l.album a'
  refine ⟨AI.refl (b.view j), ?_⟩
  change aid _ ≫ₐ (b.view j).map (aid _) =
    (b.read j).inv ≫ₐ (f.see U).map (aid _) ≫ₐ (b.read j).hom
  rw [Mor.aid_seq,AF.map_aid,AF.map_aid,Mor.aid_seq,(b.read j).inv_hom]

variable [GeneralizedBooleanAlgebra Z] [ValueAPI.{1,1}] [PlotAPI.{1,1,1}]
variable {x l y n}
variable {u : a.Open} {v : a'.Open} {s : b.Open} {t : b'.Open}
variable {bank : Bank (f.A U)}

lemma underlap {d : Deal (x.hall l u) (y.hall n s) Z} {d' : Deal (x.hall l v) (y.hall n t) Z}
    {χ ψ}
    (p : a' ≤ a) (q : b' ≤ b)
    (hd : d.Plays bank) (hd' : d'.Plays bank)
    (lx : Deal.Lit bank (x.hall l u) χ)
    (ly : Deal.Lit bank (y.hall n s) ψ)
    (lx' : Deal.Lit bank (x.hall l v) χ)
    (ly' : Deal.Lit bank (y.hall n t) ψ)
    (ker : ∀ i j ω, d'.ker i j ω = d.ker (x.watch l p i) (y.watch n q j) ω) (Ω) :
    d.color bank Ω χ ψ = d'.color bank Ω χ ψ := by
  obtain ⟨A,ha,_,hx⟩ := under_firm x l u v p
  obtain ⟨B,hb,_,hy⟩ := under_firm y n s t q
  refine Deal.along hd hd' lx ly lx' ly' hx hy (fun i j ω => ?_) ?_ ?_ Ω
  · rw [ker]
    change _ = ((tLeft _).map (aid _)).pull _
    rw [AF.map_aid,Mor.aid_pull]
  · change χ = χ ∘ A.obj
    unfold Arch.obj
    rw [ha]
    rfl
  · change ψ = ψ ∘ B.obj
    unfold Arch.obj
    rw [hb]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
