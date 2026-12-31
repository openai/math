module
public import OAI.NumberTheory.Langlands.Reservoir.River.Ping
public import OAI.NumberTheory.Langlands.Paint
public import OAI.NumberTheory.Langlands.DG.Hull
import OAI.NumberTheory.Langlands.DG.MagnetLaw
import OAI.NumberTheory.Langlands.Reservoir.ReservoirFF

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir.River
open scoped Ac
open LatticeModifications Bench Thread Filter
open ArithmeticShtukas.Sleeve _root_.CategoryTheory DG
variable {I : Type} {R : River I} {U : UFrame I}

variable {κ : Type} {L : Lab κ} {z : κ → ℂ} {V : L.Venue}
variable {s : Performance V.C (R.thread U)}
variable [U.CI] [Serre.Available.{0}] [Db.Law] [BUP.Law] {w : Width}
local notation "D'" => D U R.P w
local notation "Q" => dPrice U R.P w
local notation "C" => Eff U R.P w
local notation "j" => cmp U R.P w

variable [Brew]
variable {G : V.C.Obj ⥤ (D U R.P w).Obj}
variable (p : Ping V w s G) (h : Bay V s) (hz : z ∈ L.tube)
  {c : ℝ} (hc : 0 ≤ c)
  (bd : ∀ X, (dPrice U R.P w).mass (G.obj X) ≤ c * (V.P.price z).mass X)

variable [MoritaLaw]

lemma cmp_mono : Mono j := by
  have f := (cmp_ff U R.P w).1
  have g := (cmp_ff U R.P w).2
  exact (j).magnet.1

include p hz hc bd

lemma Ping.measure (g : V.C ⟶ D') (ig : g.h ≅ G) :
    ∃ a : Gauge h w G, a.probe ≫ j = h.skin.ι ≫ g := by
  let F := h.skin.ι ≫ g
  let i : F.h ≅ h.skin.inc ⋙ G :=
    DMap.hComp _ _ ≪≫ Functor.isoWhiskerRight h.skin.incIso _ ≪≫ Functor.isoWhiskerLeft _ ig
  have every (X : h.veneer.C.Obj) : (j).h.essImage (F.obj X) := by
    obtain ⟨k, r⟩ := X.property hz
    exact effective (p.cool _ hc bd _ _ k r (i.symm.app X))
  have f := (cmp_ff U R.P w).1
  have e := (cmp_ff U R.P w).2
  obtain ⟨a, l⟩ := (j).magnet.2 _ F every
  exact ⟨⟨a, (DMap.hComp a _).symm ≪≫ eqToIso (congrArg DMap.h l) ≪≫ i⟩, l⟩

lemma Ping.gauge : Nonempty (Gauge h w G) := by
  obtain ⟨g, ⟨ig⟩⟩ := p.enhanced
  obtain ⟨a, _⟩ := p.measure h hz hc bd g ig
  exact ⟨a⟩

end OAI.NumberTheory.Langlands.Reservoir.River
end
end
