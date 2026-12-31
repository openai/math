module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ShadeView
public import OAI.NumberTheory.Langlands.UFrame.Moves

/-! # Literal reindex match for viewer rolls -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.UFrame.Reindex
open scoped Ac

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  (r : V.Reindex U) (C : I → Ac.{0}) [∀ i, Abel (C i)] [∀ i, Measured (C i)]

theorem ranked_ok {x} (h : (U.ranked C).ok x) :
    (V.ranked (fun j => C (r j))).ok (fun j => x (r j)) :=
  let ⟨a,p⟩ := h
  ⟨a,r.tendsto.eventually p⟩

variable [Serre.Available.{0}]

def replayIso {x} (h : (U.ranked C).ok x) :
    IsoA ((V.ranked (fun j => C (r j))).totalObj (fun j => x (r j))) (r.ranked C ((U.ranked C).totalObj x)) :=
  ((V.ranked (fun j => C (r j))).totalIso _ (r.ranked_ok C h)).trans
    ((r.ranked C).iso ((U.ranked C).totalIso _ h)).symm

omit [Serre.Available] in
private theorem brick {A : Ac.{0}} {X X' Y Y' Z Z' : A}
    {i : IsoA X Y} {i' : IsoA X' Y'} {k : IsoA Z Y} {k' : IsoA Z' Y'}
    {f : Mor X X'} {g : Mor Y Y'} {h : Mor Z Z'}
    (a : f ≫ₐ i'.hom = i.hom ≫ₐ g)
    (b : h ≫ₐ k'.hom = k.hom ≫ₐ g) :
    f ≫ₐ (i'.trans k'.symm).hom = (i.trans k.symm).hom ≫ₐ h := by
  have l : g = k.inv ≫ₐ h ≫ₐ k'.hom := by rw [b, k.inv_hom_seq]
  change f ≫ₐ i'.hom ≫ₐ k'.inv = (i.hom ≫ₐ k.inv) ≫ₐ h
  rw [← Mor.seq_assoc,a,l]
  simp

theorem replayIso_totalMap {x y} (h : (U.ranked C).ok x) (k : (U.ranked C).ok y)
    (f : ∀ i, Mor (x i) (y i)) :
    (V.ranked (fun j => C (r j))).totalMap (fun j => x (r j)) (fun j => y (r j)) (fun j => f (r j)) ≫ₐ
        (r.replayIso C k).hom =
      (r.replayIso C h).hom ≫ₐ (r.ranked C).map ((U.ranked C).totalMap x y f) := by
  have a := congrArg (r.ranked C).map ((U.ranked C).totalMap_hom x y h k f)
  rw [AF.map_seq, AF.map_seq, r.ranked_map] at a
  exact brick ((V.ranked (fun j => C (r j))).totalMap_hom _ _
    (r.ranked_ok C h) (r.ranked_ok C k) (fun j => f (r j))) a

end OAI.NumberTheory.Langlands.UFrame.Reindex

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open _root_.CategoryTheory DG
open scoped Ac

variable [Serre.Available.{0}]
  {I J D ι : Type} {M : Machine I} {U : UFrame I} {V : UFrame J}

namespace Viewer

variable (v : Viewer M) (r : V.Reindex U)

abbrev echoAF :=
  r.ranked (fun i => (v.colors i).C)

/-- Identification upon literal reindex, for packets bounded on source. -/
def echoIso {x} (h : v.glowOk U x) :
    (v.retake r).seen V (x.retake r) ≅ v.echoAF r (v.seen U x) :=
  let a := r.replayIso (fun i => (v.colors i).C) h
  ⟨a.hom,a.inv,a.hom_inv,a.inv_hom⟩

theorem echo_map {x y} (h : v.glowOk U x) (k : v.glowOk U y) (f : MX M x y) :
    (v.retake r).sight V (f.retake r) ≫ₐ (v.echoIso r k).hom =
    (v.echoIso r h).hom ≫ₐ (v.echoAF r).map (v.sight U f) :=
  r.replayIso_totalMap _ h k (v.map f)

end Viewer

namespace Abacus

variable [AddCommGroup D] (r : V.Reindex U)
    {H : Hedge M} {K : Hedge (M.retake r)} (e : H.Reprise r K)
    (h : Heading D ι) {T : Type} [SmallCategory T]
    (a : Abacus M D T) (v : Viewer M)
    (B : Playbill M D ι) (C : Playbill (M.retake r) D ι)

/-- Exact roll match against literal reindex. -/
def encoreView
    (g : ∀ x t, (a.roll (B.seat H h)).live x t →
      v.glowOk U (a.plate (B.seat H h) x t).box) :
    (((a.retake r).roll ((C.seat K h).asRead (v.retake r) V)).pre
      (e.seeds h.eff)).Match
      ((a.roll ((B.seat H h).asRead v U)).post (v.echoAF r).inRoll) where
  live l := l
  iso x t l := v.echoIso r (g x t l)
  test x {_ _} f u z :=
    v.echo_map r (g _ _ u) (g _ _ z) (a.nav (B.seat H h) x f)
  edge f t u z := by
    have a := v.echo_map r (g _ _ u) (g _ _ z) (a.stroke (B.seat H h) f t)
    cases f <;> exact a

end Abacus
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
