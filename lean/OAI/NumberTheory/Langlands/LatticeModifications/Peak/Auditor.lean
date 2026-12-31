module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Audit
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Invoice.Eligible.InvoiceCap
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Coeff
public import OAI.NumberTheory.Langlands.LatticeModifications.Till.LeagueMerge
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.BackVia

/-!
# Auditing unary bills
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open DG _root_.CategoryTheory Lab Collapse Test _root_.Filter Topology


namespace Auditor

variable {σ : Type} {P : Desk}
  (L : Lab σ) (o : Route σ P.ι) (S : Test P.ι)
  (m : ∀ (C : DGCat.{0}), P.E → Mark (S.Rep C))

@[instance_reducible]
def dir : Direction L := ⟨P,S.cone,o⟩

@[instance_reducible]
def till (M : Metal) (f : S.Feasible M.C) : Till (dir L o S) where
  home := S.venue M.price f
  mark := m M.C

@[instance_reducible]
def line (p : Invoice (dir L o S)) : Branch S L where
  route := o
  pay M f X := p.read (fun s => (till L o S m M f).register.pay s X)

/-- With respect to marks natural in the coefficients, who are
otherwise abstract. -/
structure Checks (D : ℕ) : Prop where
  finite : Finite σ
  rich : S.Rich D
  route : (dir L o S).Valid
  valid {M : Metal} : M.price.Complete → ∀ f, (till L o S m M f).Valid D
  back {C E : DGCat.{0}} (F : C ⟶ E) (e : P.E) :
    (m C e).BacksMap (m E e) (F.diag S.T.bar)

variable {L o S m} {D : ℕ}
    {p : Invoice (dir L o S)} (h : Checks L o S m D)
include h

lemma cap (i : p.Eligible) {y} (hy : L.Pos y) :
    ∃ k, (line L o S m p).Cap (ic y) k := by
  obtain ⟨k,g,a⟩ := i.cap h.route hy (tariff D)
  refine ⟨k,?_,g,fun M c f => a _ (h.valid c f).register⟩
  rw [mem_tube,im_ic]
  exact hy

omit h in
private theorem read_lim {I} {u : Filter I} (p : Invoice (dir L o S)) {x : I → P.Script → ℂ} {y : P.Script → ℂ}
    (g : ∀ j ∈ p.s, Tendsto (fun i => x i (p.script j)) u (𝓝 (y (p.script j)))) :
    Tendsto (fun i => p.read (x i)) u (𝓝 (p.read y)) := by
  unfold Invoice.read
  exact tendsto_finsetSum _ (fun j hj => (g j hj).const_mul _)

variable [BookLaw] [Price.InitialAPI] [BUP.Law] [CoeffLaw] [TariffLaw]

theorem audit (i : p.Eligible) : (line L o S m p).Audit D where
  safe := h.route.safe
  source := h.rich.finite
  face := h.finite
  feasible _ c := (h.rich.priced c).feasible
  bench _ c _ := (h.rich.priced c).bench
  cap := cap h i L.unit_pos
  charge _ c f := i.charge (h.valid c f).register
  gather {I U} _ M cm K a f g := by
    obtain ⟨F,leg,via,x⟩ := CoeffLaw.mixes h.rich M cm K a f g
    refine ⟨F,leg,?_,x⟩
    let N : Metal := { C := K.cat, price := K.nowPrice (fun i => (M i).price) a.priced }
    have t := h.valid (M := N) (BUP.Matches.complete a) g
    have l : Till.League U (fun j => till L o S m (M j) (f j)) D :=
      ⟨h.finite,inferInstance,Eventually.of_forall (fun j => h.valid (cm j) _)⟩
    intro X
    dsimp only [line]
    refine read_lim p ?_
    intro j hj
    refine l.merge t (F := F) leg ?_ (i j hj) X
    intro v e _ b
    exact b.viaD (D := fun j => (M j).C) (L := K) v
      (fun j => h.back (K.small j) e)
      (h.back K.promote e) (f := fun _ => 𝟙 _) (fun _ => .refl _) via
  display M N cm cn F r s f g := by
    have leg := CoeffLaw.showLeg h.rich M N (DMap.mk F) f g cm cn s
    let G := (DMap.mk F).diag S.T.bar
    refine ⟨G,leg,?_,?_⟩
    · intro X
      let read M f x s := (till L o S m M f).register.pay s x
      have t (j) (hj : j ∈ p.s) :
          read N g (G.obj X) (p.script j) = r • read M f X (p.script j) :=
        (h.valid cm f).pay_leg (h.valid cn g) (F := G)
          leg (h.back (DMap.mk F)) (i j hj).sound X
      change p.read (read N g (G.obj X)) = (r:ℂ) * p.read (read M f X)
      rw [Invoice.read,Invoice.read,Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [t j hj,Complex.real_smul,mul_left_comm]
    · intro X
      change Nonempty (G.obj X ≅ F.comp X)
      unfold G
      rw [DMap.diag_mk]
      exact ⟨DMap.objMk _ _ ≪≫ eqToIso (F.post_ob X)⟩

end Auditor
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
