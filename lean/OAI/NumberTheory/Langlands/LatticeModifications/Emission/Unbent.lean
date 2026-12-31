module

import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareEcho
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.IdScan

/-!
# Straightening trivial shifts
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory DG PIT Filter
open scoped Ac


namespace Signal

variable {G H : Graph} {C : Type*} [Category* C]
    {S : Signal G H} {X : G.Rep C} {Y : H.Rep C}

def Carry.straighten (h : S.Carry X Y)
    (m : ∀ {i j}, G.edge i j → H.edge (S.v i) (S.v j))
    (ok : ∀ {i j} (e : G.edge i j), ∃ p, S.peg Y e p = 𝟙 _ ∧ S.num e p = m e) :
    X ≅ Y.pre ⟨S.v,m⟩ :=
  Graph.Rep.isoMk h.iso (by
    intro i j e
    obtain ⟨p,u,r⟩ := ok e
    have w := h.commute e p
    rw [u,r,Category.id_comp] at w
    change _ = _ ≫ Y.map (m e)
    rw [← w,Iso.hom_inv_id_assoc])

end Signal

set_option backward.isDefEq.lazyProjDelta false
open Supply Lab

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {F G : Face} {m : S.Records} {n : T.Records} {r : ℝ}

theorem Years.id_legal (a) :
    (x.lot U F m).hedge.Legal ((x.lot U F m).pure (c := a) (fun _ => aid _)) where
  width := Eventually.of_forall fun _ => le_rfl
  supports := Eventually.of_forall fun i =>
    (((x.lot U F m).rod i).supports_pure _ _ _).mpr
      ((x i).bench.s.supports_aid ..)
  accepts := Eventually.of_forall fun _ => trivial

variable [DayLaw] [CastLaw] [CanvasLaw]

theorem Years.Grown.key_id (h : x.Grown U p s F m)
    (c : Seal.Mode) (i : (x.lot U F m).core.V) (g) :
    ((x.screen U F m).key c).map
      (.horizontal (G := (x.lot U F m).core.graph)
        (x := i) (y := i) ⟨_,Years.id_legal i.val⟩ g) = 𝟙 _ := by
  apply id_scan h.choose_spec.prod c
  exact mx_id _

variable {k : Shift x b (x.pull b.base)} {c : Seal.Mode}

theorem Drift.trivial (l : Drift K c) (t : k.Trivial)
    (h : k.Air p (p.pull b.base) s F m (m.pull b.base) r) :
    (bareDepot K c).emit k F m (m.pull b.base) = (bareDepot K c).echo x b.reindex F m := by
  have z : x.Again b.reindex p s F m := ⟨h.src,h.tgt⟩
  let e := l.emits h
  apply Screen.Detects.cross (l.detects h.src h.ignited.wide) (h.tgt.ready.seated c)
    (h.src.bench c) (h.tgt.bench c)
    (Lab.Chart.admits _ (Route.enters_id _))
    (e.passport (h.src.bench c) (h.tgt.bench c)) (l.echo z).toPassport
  refine Signal.Carry.straighten e.carries.some
    ((x.encoreCore b.reindex F m).box (Graph.Map.id _)).map ?_ ≪≫ (l.key z).symm
  intro i j w
  cases w with
  | @horizontal i j w g =>
    refine ⟨⟨fun _ => aid _,Years.id_legal _,(x.encoreCore b.reindex F m).map w,
      t.sail m _ _ _⟩, h.tgt.key_id c (e.admits.image i) g,rfl⟩
  | vertical => exact ⟨(),rfl,rfl⟩

variable [BookLaw]

theorem Drift.echo_admission (l : Drift K c) {f : V.Reindex U} {m' r'}
    (u : (x.stage U).Admission c F m G m' r)
    (v : ((x.pull f).stage V).Admission c F (m.pull f) G (m'.pull f) r')
    (h : x.Again f p s F m) (j : x.Again f p s G m') :
    CommSq (x.next U c F m G m') ((bareDepot K c).echo x f F m)
      ((bareDepot K c).echo x f G m')
      ((x.pull f).next V c F (m.pull f) G (m'.pull f)) :=
  l.loan_echo (R := .same x) h j (ownLoan u) (ownLoan v) v.admits

theorem Drift.echoLaw (l : Drift K c) : (bareDepot K c).EchoLaw where
  chain := l.chain
  replay := {
    passport h := (l.echo h).toPassport
    incl h j := l.echo_admission (h.admission c) (j.admission c)
      ⟨h.src,j.src⟩ ⟨h.tgt,j.tgt⟩
    enter h j := l.echo_admission h.admission j.admission ⟨h.src,j.src⟩ ⟨h.tgt,j.tgt⟩
    id := l.id_echo
    comp := l.comp_echo
    trivial := l.trivial }

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
