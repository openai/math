module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Elevator
public import OAI.NumberTheory.Langlands.LatticeModifications.HallKit
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee

/-!
# Dense horizontal boost
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG

namespace Scene

variable {ι : Type} {L : Lab ι} {A B : Scene L} {m : Seal.Mode}

lemma Dense.isIso [SealLaw] {e : A.seed.Map B.seed} {r : ℝ}
    {F : (A.sec m).C ⟶ (B.sec m).C}
    (d : B.Dense m e) (a : A.Ready) (b : B.Ready)
    (h : A.At m (B.sec m).P.price ((B.gen m).pre e) r F) : IsIso F := by
  have v := b.crop m e
  obtain ⟨w,j⟩ := a.lift (A := A) (g := (B.pre e).gen m) (r := r)
    (fun _ z => (b.pre e).complete m z) (fun _ z => b.complete m z)
    v.shows (F := F) (by rw [mul_one]; exact h.of_iso v.gen.some.symm)
  rw [← j]
  have := d.iso
  have := a.iso_of_split (b.pre e) (.id _) w (A.gen m) w.gen.some (.refl _)
  infer_instance

end Scene

namespace PIT.Playbill

variable {I ι D : Type} [AddCommGroup D] {M : Machine I}
    (B : Playbill M D ι) (L : Lab ι) (m : Seal.Mode)
    {G : Graph} (e : G.Map B.grove.graph)

def Resolved :=
  ∃ q, (((B.scene L).gen m).curry q).Resolves e

variable {B L m e}

lemma Resolved.dense [CanvasLaw] [CastLaw] [Test.RFLaw] {n}
    (r : B.Resolved L m e) (p : B.Production L n) :
    (B.scene L).Dense m (e.box (.id _)) :=
  let ⟨q,r⟩ := r
  p.valid.dense m (((B.scene L).gen m).resolves_box q r)

lemma Resolved.span (r : B.Resolved L m e) (i) :
    ∃ j, ∀ k, Nonempty
      (((B.scene L).gen m).obj (i,k) ≅ ((B.scene L).gen m).obj (e.obj j,k)) := by
  obtain ⟨_,r⟩ := r
  obtain ⟨j,u,-⟩ := r.cover i
  exact ⟨j,fun k => ⟨Graph.Rep.isoAt u.symm k⟩⟩

end PIT.Playbill

namespace XP

open Supply PIT Emission

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I}
    {S : Theme I} {x : Years K S} {t : Narrow x}
    {p : x.Buttons} {s : ℕ → ℕ} {F : Face} {a : ℚ} {m n : S.Records} {r : ℝ}
    [DayLaw]

lemma Boost.back [Service] [Forge.DialLaw] [CanvasLaw] [CastLaw] [Test.RFLaw]
    [HarborCore] [OpenWater] [SwitchgearAPI] [LoginLaw] [Lab.BookLaw] [SealLaw]
    (g : Boost U p s F a t m n r) (c z) [IsIso ((bareDepot K c).incl U x F m n)]
    (res : (t.bill U F a n).Resolved (wedge F a).cone z g.includes.graph) :
    BP.Fly c (railPath F) (t.gadget U F a n z) (t.gadget U F a m z)
      (inv ((bareDepot K c).incl U x F m n)) r⁻¹ := by
  obtain ⟨_,h⟩ := Torches.lift g.left g.right g.aug g.aligns g.includes z
  have l := g.left.life.polished
  have r := g.right.life.polished
  have d : (t.scene U F a n).Dense z (g.includes.seeds _) := res.dense r.toProduction
  have := d.isIso (A := t.scene U F a m) l.valid.ready r.valid.ready h
  exact g.back_step h res.span

end XP
end OAI.NumberTheory.Langlands.LatticeModifications
